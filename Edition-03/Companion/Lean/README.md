# Lean 4 reading guide

James Ward • Mathematical Notes • Edition 03, 24 December 2026 UTC

The excerpts below identify the statements to inspect first. Source markers are line numbers in the retained files. Historical checks are scoped to their original inputs. The eight source files are retained from Edition 02. This edition adds no new kernel replay. The separate moving-reference receipts concern different sources.

## 01 • PrimePeak

Partial. The corrected prime score tends to zero. A peak must be prime. The later-rise premise remains open.

jump (line 226), voltage_limit (line 451), peak_prime (line 497).

Archived local check for the original. The first attempt failed and the repaired run exited successfully. The release removes one word in a comment.

## 01 • PrimeSeparator013

Direct sequence lemmas. At late peaks the inequality is an input. No formal proof here establishes the analytic implication for zeta.

separator_forces_rise (line 85), eventual_separator (line 99), late_failure (line 108).

Archived original matched all seven requested statements. Its local kernel log reports 25 declarations including support.

## 01 • FactorHarmonics015

Control on page 5. Counts integer pairs at odd frequency indices. It does not establish the measured amplitudes or a prime law.

onset (line 8), pair_count (line 33), requested_counts (line 41).

Earlier author-side check matched seven statements, with an unused-hypothesis warning. The comparison had source access.

## 02 • FactorNS056

Comparison only. Its loss uses 4 c² inside the half-sum and its transfer is -abc/4. The paper uses 2 c² inside the half-sum and +abc/4. Use Review/checks.py for the two fields in the manuscript.

rate_mean (line 258), rate_difference (line 253), paired_rates (line 289).

Retained as a different scalar model. No claim of an exact Lean match to this paper.

## 03 • FactorPNP325

Case 030 and a cost tie at 14/47. The study across 100 formulas is a separate computation and cannot decide P versus NP.

no_pointwise_order (line 1269), premium_tie (line 1298), boundary_retains (line 1310).

Corrected web-editor version. The first file had four reported errors. Editor diagnostics are not independent kernel replay.

## 04 • Hodge150b

Related rational plane algebra. Neither the geometry of the fourfold nor the construction of its cycles is formalized by this module.

orbit_area (line 754), orbit_frame (line 758), orbit_scalar (line 764).

Source for comparison only. No certification of the manuscript.

## 05 • YangMills001

Related algebra of observations and gaps. The two-state example, finite SU(2) estimates and continuum question require separate scrutiny.

same_diagonal_opposite_gap (line 456), pass_visibility (line 1271).

Source for comparison only. No certification of the manuscript.

## 06 • FactorBSD001

Partial. Finite sets of primes above three, congruence and abundant rational x-coordinates. The analytic order and BSD equality remain outside the result.

base_finite (line 330), cubic_panel (line 497), no_count_decoder (line 515).

Archived draft. No fresh elaboration or replay. One word has been removed from the introductory comment.

## 07 • Poincaré

The rotation example is exposition. There is no Lean proof of the topological result in this collection. The numerical check concerns only the signs after whole turns.

## Reproduction in a separate workspace

The included toolchain and Lake file identify the author’s local baseline, Lean 4.37.0-rc2 and Mathlib commit af23947b0a3c07748b3eb00e6bd76d4069b14a6e. This is a suggested independent test environment. Earlier checks may have used other environments. We have not validated a clean installation of this Lake project. Review sources and dependencies first. Lake setup downloads dependencies and can execute build scripts. In a fresh extracted copy with Elan and Lake available, run the following from the folder containing lakefile.toml.

~~~sh
lake update
lake exe cache get
lake env lean Lean/PrimePeak.lean
lake env lean Lean/PrimeSeparator013.lean
lake env lean Lean/FactorHarmonics015.lean
lake env lean Lean/FactorNS056.lean
lake env lean Lean/FactorPNP325.lean
lake env lean Lean/Hodge150b.lean
lake env lean Lean/YangMills001.lean
lake env lean Lean/FactorBSD001.lean
~~~

Each file is a separate input. Keep warnings, errors and tool versions. Compare the statements and assumptions with the paper before relying on any result. For the central example, inspect PrimeSeparator013.eventual_separator near line 99. The premise sep supplies the inequality. Check the transitive axioms separately and arrange independent replay before reporting any new verification.
