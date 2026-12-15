"""Independent finite tape replay; no claim about infinite execution."""
import argparse
import json


def replay(table, steps, terminal):
    ones, head, state = set(), 0, 0
    for tick in range(steps):
        if state == terminal:
            raise ValueError(f"Halted after {tick} transitions")
        write, direction, state = table[state, int(head in ones)]
        if write:
            ones.add(head)
        else:
            ones.discard(head)
        head += 1 if direction == "R" else -1
    return state, head, ones


def record(table, steps, terminal):
    state, head, ones = replay(table, steps, terminal)
    left = sum(1 << (head - i - 1) for i in ones if i < head)
    right = sum(1 << (i - head) for i in ones if i >= head)
    return dict(steps=steps, state=state, head=head, left=left, right=right,
                ones=sorted(ones))


def lean_source(machine, data):
    steps = data["steps"]
    return f'''module

public import {machine.name}.Packed
public meta import {machine.name}.Packed
public import OpenTuring.Verification.PackedReplay

/-! A finite startup certificate, replayed from the literal table.
Only seven register blocks have been initialized at this checkpoint.
The missing eighth block requires a separate initialization proof. -/

@[expose] public section
namespace {machine.name}
open OpenTuring OpenTuring.Machine

def boot : Packed.Configuration := ⟨{data["state"]},
  {data["left"]},
  {data["right"]}⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Each replay chunk is checked by kernel reduction, including both tape halves. -/
theorem packed_boot : PartialRun.advance (Packed.step packed) Packed.blank {steps} = some boot := by
  replay_segment 128 balanced

/-- Native terminal execution agrees with the certified packed endpoint. -/
theorem native_boot : (machine.zsteps {steps} Binary.Terminal.ZConfig.init).pack = boot :=
  packed_agrees.replay packed_boot

/-- A finite lower bound; no infinite-run conclusion is claimed here. -/
theorem no_halt_through_boot {{k : Nat}} (bound : k ≤ {steps}) :
    ¬ machine.HaltsIn k Binary.Terminal.Config.init :=
  packed_agrees.prefix_not_halted packed_boot (by decide) bound

end {machine.name}
'''


def main(machine, steps):
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    table = machine.read_table()
    data = record(table, steps, machine.states)
    outputs = {
        machine.root / "data/boot.json": json.dumps(data, indent=2) + "\n",
        machine.formal / "Boot.lean": lean_source(machine, data),
    }
    for path, text in outputs.items():
        if args.write:
            path.write_text(text)
        elif not path.is_file() or path.read_text() != text:
            raise SystemExit(f"Checkpoint mismatch: {path.relative_to(machine.root)}")
    changed = dict(table)
    write, direction, state = table[0, 0]
    changed[0, 0] = (1 - write, direction, state)
    if record(changed, steps, machine.states) == data:
        raise ValueError("The finite replay failed its changed-start negative control")
    print(f"replay: {steps} steps; state {data['state']}, head {data['head']}")
    print(f"tape: {len(data['ones'])} ones; exact support and packed halves checked")
    print("negative control: changing the first written bit changes the result")
