module
import OpenTuring.Machine.Tape.PackedHeader

open OpenTuring.Machine.Packed OpenTuring.Machine.Tape.PackedHeader

-- A match at the entry has no progress requirement, even at zero fuel.
example (m : Machine f) (s : State) : fastSeek m (fun _ => true) 0 s = some s := rfl

example (m : Machine f) (s : State) : scan m (fun _ => true) 0 s = .exhausted s := rfl

-- The stop occurs at the first literal step inside an otherwise valid eight-cell skip.
private def rightZero : StandardMachine := Machine.ofLiteral RowFormat.standard 1 2049
private def start : State := ⟨0, true, 1, 512⟩
private def matchFirst (s : State) := s.front == 256
example : skip rightZero start = some ⟨0, true, 256, 2⟩ := by decide
example : skipIfSafe rightZero matchFirst start = none := by decide
example : scan rightZero matchFirst 3 start = .found ⟨0, true, 2, 256⟩ := by decide
example : fastSeek rightZero matchFirst 3 ⟨0, true, 1, 1024⟩ = some ⟨0, true, 4, 256⟩ := by decide
example : scan rightZero (fun _ => false) 0 start = .exhausted start := rfl
example : scan rightZero (fun _ => false) 1 ⟨0, true, 1, 1⟩ =
    .blocked ⟨0, true, 1, 1⟩ := by decide
