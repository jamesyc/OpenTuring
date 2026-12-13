# Verification record

## The claims that were checked

The four-root Solution states and proves `ZF171.halts_iff_refutation`, `ZF171.nonhalting`, `ZF171.unprovable_halting_sentence`, and `ZF171.two_sided_independence`. Its witness for both unprovability directions is the explicit closed first-order set-theory formula `ZF171.Logic.H171`. The default build checks the first-order PA equivalence and the proof compiler as well. [Solution](../formalization/Solution.lean) · [Final fixed-sentence theorem](../formalization/ZF171/Calibration/Independence.lean)

## Native OpenTuring migration

Lean 4.36.0 completed `bash scripts/check.sh --full`. The default build
completed 3,762 jobs, the packed conversion check passed, and all 29 axiom
records matched the reference. The native Lean printer reproduced the
independent graph digest for all 2,626 decoder sites. In a separate fresh
export, the statement adapter and register tree also compiled and reproduced
the decoder digest.

On Linux, Lean 4.36.0 Comparator matched all four statements and accepted the
Solution with the default Lean kernel inside Bubblewrap. Comparator consumed
the bundled exporter output from the locally built Challenge and Solution.
The Solution export SHA-256 was
`7861bc728337a0cbddd5eb8401d543beeb5c4996fbef011ede79f61a5fb9d376`.

## Previous revision

Lean checked Challenge, Solution, and Audit on the previous revision. All 29 axiom
records matched the checked-in reference. The native Lean printer completed
before its output for all 2,626 decoder sites was hashed and matched the
recorded digest. Comparator stopped during Bubblewrap setup before proof
checking.

### Earlier standalone export

The previous machine guide reported that Lean 4.36.0 Comparator matched all
four statements and replayed a standalone Solution export with SHA-256
`047a400ef508b46d959ae5a48a366d1352b3c9029c292859037c5b3d90a67f82`. The guide
did not identify the corresponding source snapshot.

## Original-layout verification

The following results describe the original ZF171 package before the move to `formalization/`.

| Check | Observed result |
| --- | --- |
| Lean and pinned dependencies | Lean 4.36.0. The root-level ZF171 default build completed successfully with 3,550 jobs. Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` is pinned in the Lake manifest. |
| Public surface | The statement generator reproduces Challenge byte for byte. The 790-line, 38,100-byte Challenge imports two Mathlib modules. Four deliberate statement-only holes correspond to four proved Solution roots. |
| Palomar source scanner | The official template scanner accepted all 530 project Lean files. The longest local file has 6,235 physical lines. The Challenge is within the 1,000-line and 100-KiB hard limits and exceeds the preferred 300-line and 32-KiB sizes. |
| Proof audit | The 29 selected declarations, including the main theorem, were audited with Lean. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. [Complete audit](axioms.txt) |
| Formalization metadata | The v0.4 schema validator accepted the YAML. The schema is pinned for the audit at revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` of mathlib-initiative/formalization.yaml. |
| Raw table | All 342 input entries agree with the literal Lean table and the generated appendix. All 171 state rows were also checked against the rendered PDF. [Table check](../scripts/check_table.py) · [Paper](../paper/zf171.pdf) |
| Decoder | All 2,626 sites were decoded. The graph digest is `96224e55f1efbdd3d573ab12b9042b5ad5423ed256726906188047c45099bac9`. The graph extracted from the Lean program has the same digest. [Decoder audit](../scripts/audit_decoder.py) |
| Dependence on consistency | The negative theorem uses its explicit consistency input in the proof for the Craig theory. The positive theorem uses the standard cumulative hierarchy. Arithmetic Σ₁-soundness implies consistency in the standalone syntax. [Proof](../formalization/ZF171/Calibration/Independence.lean) · [Soundness lemma](../../OpenTuring/Logic/Membership/SigmaReading.lean) |

### Kernel comparison

The original-layout verification record reports a successful Lean 4.36.0 Comparator replay in Bubblewrap. That record did not identify the source commit or export digest.

## The machine-specific evidence

The first certified register frame is reached after 7,358 physical transitions at state 106, head −8, with 64 marks. Register initialization then takes 205 register instructions. At step 72,604 the physical replay reaches the enumerator, with 197 marked cells, trial counter 2, and all other registers zero. The replay checks the entire tape at both checkpoints. [Lean boot](../formalization/ZF171/Verification/Boot.lean) · [Physical replay](../scripts/audit_decoder.py)

The decoder audit replays all 2,626 sites directly from the literal ZF171 table. Its ordered instruction and successor graph agrees with the graph printed by the compiled Lean definitions. The formal machine simulation proves both directions of the calibration for arbitrary finite runs. [Register and decoder audit](../scripts/audit_decoder.py) · [Arithmetic calibration](../formalization/ZF171/Internal/PAEquivalence.lean)

## Proof-code translation

The calibrated seven-head proof system and O’Rear's Hilbert checker use different syntax codes. In each model of PA the new proof translates the old calculus's heads and unpointed hull gate into natural deductions over O’Rear’s well-founded stage interpretation. The induction bound is taken from the coded source trace. The comparison therefore includes internally finite proofs of nonstandard length. `checker_comparison` applies arithmetic completeness to give an object-language PA derivation. `negative_of_consistent` uses this result in the formal second-incompleteness argument. [Hull](../../OpenTuring/Theory/ZF/ORear/SevenHead/Hull.lean) · [Accepted heads](../../OpenTuring/Theory/ZF/ORear/SevenHead/Axioms.lean) · [Trace iteration](../../OpenTuring/Theory/ZF/ORear/SevenHead/TraceInduction.lean) · [Gödel argument](../formalization/ZF171/Logic/CraigCalibration.lean)
