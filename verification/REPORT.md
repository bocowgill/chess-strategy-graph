# Preparation and verification report

The local package contains the clock-free generalized Gardner strip
result, encompassing nine existing theorem signatures. The original
proof source hashes and module-mode transformations are recorded in
[source-provenance.json](../source-provenance.json).

## Results

| Gate | Result |
| --- | --- |
| Original source and exact statement fidelity | [PASS](fidelity.txt) |
| Clean warning-strict Solution build | [PASS](clean-build.txt) |
| Independent Challenge build | [PASS](challenge-build.txt), nine deliberate proof holes |
| Direction port-equivalence example | [PASS](port-fidelity.txt) |
| Transitive axiom audit | [PASS](axioms.txt) |
| Comparator exact statement/definition comparison and kernel checks | [PASS](comparator-final.txt), local-export mode |
| Metadata v0.4 schema and declaration records | [PASS](metadata-schema.txt) |
| Supplemental diagram provenance | [PASS](gardner-source-replay.txt), archived PGN |
| Scoped proof-assembly and quantifier self-assessment | [Report](semantic-audit.md) |
| Primary-source novelty assessment | [Report](../novelty-audit.md) |

The clean local build used Lean 4.35.0 and the pin
`56a005855ea17e0b0958f73ec801ae140b0a1679` of Mathlib. The copied
dependency cache has all nine manifest revisions and clean tracked
sources. The local project build directory was absent at the start
of the final warning-strict build. All 28 verified Lean and configuration
paths match the package byte-for-byte. [Environment and tool hashes](environment.txt).

The standalone package includes 20 proof modules. The independent
Challenge contains 61 shared declaration definitions and nine theorem
holes and imports only Mathlib. It is 298 lines and 10,647 bytes,
within the current mandatory and preferred size limits stated in the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
The source scan verifies module headers, size limits and the absence of
unresolved proof placeholders in the solution tree. All nine target
theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Comparator and exact port

The first module-mode attempt encountered deprecated tactic lemma names
in five proof files and an elaboration timeout in `StripGrowth.visit`.
The port updates those aliases and adjusts the heartbeat budget of that
single lemma. The first Comparator run
([diagnostic](comparator-before-direction.txt)) then detected a
difference in the generated match for `Chess.Strip.direction` despite
the source definition being the same. Both sides now use the explicit
`Color.casesOn` recursor with motive Prop. The separate Lean check
`scripts/PortFidelity.lean` proves equality with the original match by
cases. The public signatures are identical to the original nine.

The final local-export run compared all nine theorem declarations and
their definition surface. The con-ron independent kernel accepted
7,855 declarations of the solution export. NanoDa and the Lean default
kernel also accepted it. `lake comparator` returned exit code 0 in
18.04 wall seconds for the local export and comparison run including
cached build replay. It used trusted-source macOS local-export mode
with Linux sandboxing disabled. The final run records the hashes of
both exact exports. Hosted verification must independently use its
own workflow, resources and confinement.

## Scientific scope

The universal Black graph lower bound counts full board placements
with turn and all opponent branches, including transposition sharing.
Existence of qualifying graphs follows from the upper bounds.
The one-query rule is a concrete move selector under board access.
The exact White minimum is proved by local four-site inequalities
and a tiling of the odd upper rectangle. The primary prior-art check
identified established succinct-strategy theory, generalized-chess
decision hardness and the Gardner diagram/shuttle antecedents.
No equivalent result for this family and exact representation was
located in the scoped search. Priority remains open.

The formalization treats the stated generalized diagrams and the
clock-free movement and outcome profile. Alternative early-draw
rules, natural-opening reachability, proof-calculus length and
standard-machine complexity are outside the verified scope.

## Remaining publication gates

The responsible author and maintainer, Bo Cowgill, has confirmed reviewing
this specific result. This supplements the local formal checking and
same-context self-assessment recorded above. The next gates are the
author's approval of the public presentation, the exact-commit full
Palomar preflight, intake and hosted verification. Registration requires
the review-specific decision from the responsible author.
