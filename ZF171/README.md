# ZF171

Let $H$ be the sentence of first-order Zermelo–Fraenkel set theory asserting that the exact 171-state binary machine halts from a blank tape. It describes the run on the natural numbers internal to each ZF model.

- The standard run halts exactly when O’Rear’s calculus has a refutation.
- Lean proves that the standard run is infinite and that ZF cannot prove $H$.
- If ZF is consistent, it cannot prove $\neg H$.
- If ZF is arithmetically Σ₁-sound, it can prove neither $H$ nor $\neg H$.

Arithmetic Σ₁-soundness means that each arithmetic Σ₁ sentence whose interpretation on the internal naturals is provable in ZF is true in the standard naturals.

ZF171 reduces ZF173 by two states. The new trial launch executes an extra Shift. It either finds a refutation or leaves every formula in the store derivable. Each pending command that returns decreases the pending word. The counter advances when the word runs out, so the search reaches a compiled proof unless it halts earlier. The proof starts with a reset that works from any valid store.

ZF171 translates seven-head refutations to O’Rear’s calculus for internally finite proof traces in any model of Peano arithmetic. It reuses ZF180’s Craig-padded theory and second-incompleteness argument through the shared ordinary-ZF theory modules. A ZF proof of $\neg H$ would give the calibrated arithmetic theory a proof of its own consistency. The broader proof architecture comes from ZF192. [Pinned contribution account](https://github.com/jamesyc/BusyBeaver/blob/20f40a6263e7aa7d11ed9144e12e4852865ca238/ZF171/docs/provenance.md)

## Reproduction

From `ZF171`, run `bash scripts/check.sh` to check the machine table, decoder graph, and generated source. The reproduction guide gives the Lean build, axiom audit, and Comparator commands. For Palomar, use project path `ZF171/formalization` and configuration `ZF171/formalization/comparator.json`. [Reproduction guide](docs/reproduction.md) · [Verification record](docs/verification.md)

| Path | Contents |
| --- | --- |
| `formalization/ZF171/` | Machine, simulation, arithmetic calibration, [standalone Challenge](formalization/Challenge.lean), and [matching Solution](formalization/Solution.lean) |
| `../OpenTuring/` | Register simulation, CGB2, O’Rear translations and independence proofs |
| `../Vendor/` | Foundation sources and provenance |
| `data/`, `scripts/` | [Literal transition table](data/zf171.tm), source generators, and verification commands |
| `docs/`, `paper/` | [Paper (PDF)](paper/zf171.pdf), [LaTeX source](paper/zf171.tex), [appendix source](paper/transition-table.tex), and [sources and licenses](docs/provenance.md) |
| `formalization/` | [Axiom audit](formalization/Audit.lean), [Comparator configuration](formalization/comparator.json), and [formalization metadata](formalization/formalization.yaml) |
