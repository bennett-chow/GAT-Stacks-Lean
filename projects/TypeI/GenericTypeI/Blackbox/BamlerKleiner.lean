/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.Stability.Witness
public import GenericTypeI.Defs.Blackbox3Witness

/-!
# Approved Black Box 3: Bamler–Kleiner (Acta Math. 228, Theorem 1.5)

Verbatim Lean translation of the author-approved Black Box 3 (`the project notes`, item 3;
the project brief, approved 2026-11-22; Q3 inverse-HMHF decision 2026-11-22).

## Source citation
* R. H. Bamler and B. Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
  Acta Math. 228 (2022), 1–215, **Theorem 1.5** (Strong Stability, p. 13; sketch p. 14;
  Defs. 5.3, 5.5, 5.6, 6.1, 6.13, 7.2(7); proof p. 179; orientability convention §4.1);
* arXiv:1709.04122v2, **Theorem 1.7** (`sources/BK/src-1709.04122v2/uniqueness.tex`,
  lines 575–592; Defs. 5.4, 5.6, 5.7, 6.1, 6.19 `def_RF_spacetime_harm_map_hf`, 7.2(7)).

## Non-vacuity and pre-check
* Q3 reading (decided 2026-11-22): `EvolvesByHarmonicMapHeatFlow` is stated for the inverse
  `φ̂⁻¹ : Û′ → 𝓜` in the sense of BK Definition 6.13 (arXiv v2 Def. 6.19), preserving BK §4.1
  orientability (`IsOrientableSpacetime`).
* Refuter & reviewer repairs: frame-mixing repair in `chartTension` (`Comparison.lean`), path
  smoothness in `IsComplete` (`Spacetime.lean:493`), closed-slab relatively-open domains
  `Uhat ⊆ S.Slab T`, `Uhat' ⊆ S'.Slab T` with low-curvature coverage through the terminal slice
  `timeOn ≤ T` on both sides (`Witness.lean`, review of `d56add0` item 3), order-zero spatial
  pullback norm `metricDerivNorm 0` in `MetricCloseOnCE` matching BK Theorem 1.5 p. 13 and
  `InitialMetricClose` (review of `46b8b40` item 1), and single certified curvature constant
  `BKCurvatureConstant.oneTenth` (`c₀ = 1/10`, `BKCurvatureBound_one_tenth`) shared across both
  spacetimes and all canonical-neighborhood models (`Spacetime.lean`, review of `4c24bb3` item 2).
* Non-vacuity witnesses: `bkCurvatureConstant_oneTenth_certified`, `flatTorusSpacetime`,
  `flatTorusSpacetime_orientable`, `flatTorusSpacetime_complete`,
  `flatTorusSpacetime_canonicalNeighborhood`, `flatTorusSpacetime_initialClose`,
  `flatTorusSpacetime_terminal_slice_witness`, `flatTorusSpacetime_slice_nonzero_error_concrete`,
  `flatTorusSpacetime_slice_large_error_concrete`, `bkStrongStability_nonvacuity_flatTorus`, and
  `bkStrongStability_flatTorus_instantiation` (`GenericTypeI/Defs/Blackbox3Witness.lean`, from
  `x-fix3-bb3-fixed-c0`).
* Reviewer sign-off: awaiting reviewer sign-off (`the project notes`).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

/-- Approved Black Box 3 (verbatim):
R. H. Bamler and B. Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
Acta Math. 228 (2022), 1–215, Theorem 1.5 (p. 13) = arXiv:1709.04122v2, Theorem 1.7 (p. 11).

Strong stability of orientable 3-dimensional Ricci flow spacetimes satisfying canonical
neighborhood and completeness assumptions, producing a time-preserving comparison diffeomorphism
`φ̂ : Û → Û′` whose inverse `φ̂⁻¹ : Û′ → 𝓜` evolves by the harmonic map heat flow in the sense of
BK Definition 6.13 (arXiv v2 Def. 6.19, `the project notes` Q3). -/
axiom bk_strong_stability :
    DifferentialGeometry.RicciFlow.Stability.BKStrongStabilityFullStatement

end GenericTypeI.Blackbox
