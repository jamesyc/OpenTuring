# NFCS149 provenance

R. Gutin published [*NF + Cantorian Sets: 149-state blank-tape machine*](https://github.com/wlad-svennik/notes/tree/20aa5950fc7b6d01b722f1284019f2c3eae1e1a8/nf-cs-bb149)
on December 13, 2026. Both inputs below match that release byte for byte.

| Local file | Source | SHA-256 |
| --- | --- | --- |
| [Transition table](../data/nfcs149.tm) | [NFCS149.tm](https://github.com/wlad-svennik/notes/blob/20aa5950fc7b6d01b722f1284019f2c3eae1e1a8/nf-cs-bb149/NFCS149.tm) | `7afa089bd07341cd3d8506fe00093bca898ceb6babf85b9065188a81e079a3d9` |
| [Seven postfix rows](../data/rows.txt) | `NFCS149/proof/word.txt` in Gutin’s release | `7eb98008de3f0a69b8e68d40fe311fb2639fe2fe0f05abe364d90307ff2443a9` |

The construction builds on [NF132 and its predecessor dynamics](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210).
The [OpenTuring proof](../README.md#proof-structure) formalizes the NF+CS
result for this table. It preserves the final write and left move from
state 44 on zero. See the [verification report](verification.md) for the
assumptions of each theorem.
