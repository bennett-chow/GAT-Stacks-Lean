/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.HodgeOneForm

/-!
# Compatibility of the Hodge operators across Sobolev orders

The operators at different regularity levels extend the same geometric
operator on smooth tensors. Density of that core proves they commute with
the canonical Sobolev inclusions on their entire domains.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The geometric principal operators commute with the canonical inclusions
between integer Sobolev orders. -/
theorem tensorHsInclusion_covariantPrincipalPartHs
    (g0 g1 : SmoothRiemannianMetric I M) (p : ℕ) {n m : ℕ} (hnm : n ≤ m)
    (u : TensorHs g0 0 p ((m : ℝ) + 2)) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (covariantPrincipalPartHs g0 g1 p m u) =
      covariantPrincipalPartHs g0 g1 p n
        (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right hnm 2 :
          (n : ℝ) + 2 ≤ (m : ℝ) + 2) u) :=
  tensorHsInclusion_covariantJetOperatorHs g0 p p 2 hnm _ u

/-- The full first-order connection correction is independent of the
Sobolev order under the canonical inclusions. -/
theorem tensorHsInclusion_covariantLowerOrderHs
    (g0 g1 : SmoothRiemannianMetric I M) (p : ℕ) {n m : ℕ} (hnm : n ≤ m)
    (u : TensorHs g0 0 p ((m : ℝ) + 1)) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (covariantLowerOrderHs g0 g1 p m u) =
      covariantLowerOrderHs g0 g1 p n
        (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right hnm 1 :
          (n : ℝ) + 1 ≤ (m : ℝ) + 1) u) := by
  let Jout := tensorHsInclusion (g := g0) (r := 0) (s := p)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let Jin := tensorHsInclusion (g := g0) (r := 0) (s := p)
    (by exact_mod_cast Nat.add_le_add_right hnm 1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1)
  refine (ccToHsLin_dense g0 p (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).induction_on u ?_ ?_
  · exact isClosed_eq (Jout.continuous.comp (covariantLowerOrderHs g0 g1 p m).continuous)
      ((covariantLowerOrderHs g0 g1 p n).continuous.comp Jin.continuous)
  intro W
  simp only [ccToHsLin_apply, covariantLowerOrderHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs]

/-- The actual Hodge lower-order operator is the same operator at all
integer Sobolev orders, after applying the natural inclusions. -/
theorem tensorHsInclusion_hodgeOneFormLowerOrderHs
    (g0 g1 : SmoothRiemannianMetric I M) {n m : ℕ} (hnm : n ≤ m)
    (u : TensorHs g0 0 1 ((m : ℝ) + 1)) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (hodgeOneFormLowerOrderHs g0 g1 m u) =
      hodgeOneFormLowerOrderHs g0 g1 n
        (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right hnm 1 :
          (n : ℝ) + 1 ≤ (m : ℝ) + 1) u) := by
  let Jout := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let Jin := tensorHsInclusion (g := g0) (r := 0) (s := 1)
    (by exact_mod_cast Nat.add_le_add_right hnm 1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1)
  refine (ccToHsLin_dense g0 1 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).induction_on u ?_ ?_
  · exact isClosed_eq (Jout.continuous.comp (hodgeOneFormLowerOrderHs g0 g1 m).continuous)
      ((hodgeOneFormLowerOrderHs g0 g1 n).continuous.comp Jin.continuous)
  intro W
  simp only [ccToHsLin_apply, hodgeOneFormLowerOrderHs, sub_apply,
    ContinuousLinearMap.comp_apply, covariantLowerOrderHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, appHs_apply_ccTensorToHs, map_sub]

end RicciFlow.Analysis.Sobolev
