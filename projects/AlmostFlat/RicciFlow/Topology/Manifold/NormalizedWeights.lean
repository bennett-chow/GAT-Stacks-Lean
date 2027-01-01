/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.NormalizedWeights
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Normalized weights and actual manifold differentials

The normalization estimate is preserved after any linear parametrization of
the tangent space. In particular, an actual orthonormal frame measures the
Riemannian gradient norm without using the ambient chart norm.
-/

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The vector-valued manifold differential depends only on the germ of the
function, with the canonical target tangent identification made explicit. -/
theorem Filter.EventuallyEq.mvfderiv_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} {x : M} (h : f =ᶠ[𝓝 x] g) : mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  rfl

namespace Real
variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- The actual manifold differential of a scalar normalized finite weight. -/
theorem mvfderiv_normalizedWeight {a : ι → M → ℝ} {x : M}
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (a i) x)
    (hs : (∑ i, a i x) ≠ 0) (i : ι) :
    mvfderiv I (fun y => a i y / ∑ j, a j y) x =
      (∑ j, a j x)⁻¹ • mvfderiv I (a i) x -
        (a i x / (∑ j, a j x)^2) • ∑ j, mvfderiv I (a j) x := by
  have hsum := HasMFDerivAt.sum (t := Finset.univ) (fun j _ => (ha j).hasMFDerivAt)
  have h := ((ha i).hasMFDerivAt.div hsum (by simpa only [Finset.sum_apply] using hs)).mfderiv
  simp only [one_div] at h
  unfold mvfderiv
  rw [show (fun y => a i y / ∑ j, a j y) = a i / ∑ j, a j by ext y; simp, h]
  simp only [Finset.sum_apply]
  ext v
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, sum_apply,
    map_sub, map_smul, map_sum]
  rfl

/-- Total normalized derivative norm after any fixed parametrization of the
tangent space. An orthonormal parametrization gives the actual gradient norm. -/
theorem sum_norm_mvfderiv_normalizedWeight_comp_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ι → M → ℝ} {x : M} (L : F →L[ℝ] TangentSpace I x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (a i) x)
    (ha0 : ∀ i, 0 ≤ a i x) (hs : 0 < ∑ i, a i x) :
    (∑ i, ‖(mvfderiv I (fun y => a i y / ∑ j, a j y) x).comp L‖) ≤
      (2 / ∑ i, a i x) * ∑ i, ‖(mvfderiv I (a i) x).comp L‖ := by
  have he (i : ι) :
      (mvfderiv I (fun y => a i y / ∑ j, a j y) x).comp L =
        (∑ j, a j x)⁻¹ • (mvfderiv I (a i) x).comp L -
          (a i x / (∑ j, a j x)^2) • ∑ j, (mvfderiv I (a j) x).comp L := by
    rw [mvfderiv_normalizedWeight ha hs.ne']
    ext v
    simp
  simp_rw [he]
  exact sum_norm_normalizedVariation_le (fun i => a i x) _ ha0 hs

/-- Total full finite-direction L2 norm of the actual normalized manifold
differentials. The testing directions can be any tangent vectors. -/
theorem sum_sqrt_sum_sq_mvfderiv_normalizedWeight_le
    {a : ι → M → ℝ} {x : M}
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (a i) x)
    (ha0 : ∀ i, 0 ≤ a i x) (hs : 0 < ∑ i, a i x)
    {α : Type*} [Fintype α] (v : α → TangentSpace I x) :
    (∑ i, Real.sqrt
      (∑ j, (mvfderiv I (fun y => a i y / ∑ k, a k y) x (v j)) ^ 2)) ≤
      (2 / ∑ i, a i x) *
        ∑ i, Real.sqrt (∑ j, (mvfderiv I (a i) x (v j)) ^ 2) := by
  let B (i : ι) : EuclideanSpace ℝ α :=
    WithLp.toLp 2 (fun j => mvfderiv I (a i) x (v j))
  let C (i : ι) : EuclideanSpace ℝ α := WithLp.toLp 2
    (fun j => mvfderiv I (fun y => a i y / ∑ k, a k y) x (v j))
  have he (i : ι) : C i = (∑ j, a j x)⁻¹ • B i -
      (a i x / (∑ j, a j x)^2) • ∑ j, B j := by
    ext j
    simp [C, B, mvfderiv_normalizedWeight ha hs.ne', PiLp.sub_apply, PiLp.smul_apply]
  have h := sum_norm_normalizedVariation_le (fun i => a i x) B ha0 hs
  simp_rw [← he] at h
  simpa only [C, B, EuclideanSpace.norm_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h

end Real
