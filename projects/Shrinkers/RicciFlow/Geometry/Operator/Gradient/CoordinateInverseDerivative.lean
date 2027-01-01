/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.CoordinateLocalDiffeomorph
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Intrinsic derivative bounds for an actual coordinate inverse

Small total gradient Gram error controls the actual inverse differential and
scalar derivatives along that inverse. This supplies the local derivative step
for the weighted fiber sum after `eq_nab_w_bound` in Bamler III,
arXiv:2009.03243v2. The model E need not carry the Riemannian metric norm.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual inverse differential has intrinsic metric norm at most sqrt(2)
times the Euclidean input norm wherever the original gradient Gram error is small. -/
theorem sqrt_inner_coordinateLocalInverse_mfderiv_le
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) {p : M}
    (h : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) p)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ h.localInverse.source)
    (hgram : (∑ i, ∑ j, |g.inner (h.localInverse z)
      (gradientFun g (y i) (h.localInverse z)) (gradientFun g (y j) (h.localInverse z)) -
        (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    let A := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I h.localInverse z
    Real.sqrt (g.inner (h.localInverse z) (A v) (A v)) ≤ Real.sqrt 2 * ‖v‖ := by
  let Ψ := h.localInverse
  let A := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I Ψ z
  have hΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I Ψ z :=
    (h.contMDiffOn_localInverse.contMDiffAt
      (h.localInverse.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hpair (i : Fin (Module.finrank ℝ E)) :
      g.inner (Ψ z) (A v) (gradientFun g (y i) (Ψ z)) = v i := by
    let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)
    let P : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
    have heq : (fun a => y i (Ψ a)) =ᶠ[𝓝 z] P := by
      filter_upwards [h.localInverse.open_source.mem_nhds hz] with a ha
      exact congrArg (fun b : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => b i)
        (h.localInverse_right_inv ha)
    have hc := mvfderiv_comp_apply z ((hy i).mdifferentiable (by simp) (Ψ z)) hΨ v
    rw [mvfderiv_eq_fderiv] at hc
    change fderiv ℝ (fun a => y i (Ψ a)) z v = _ at hc
    rw [heq.fderiv_eq, P.fderiv] at hc
    rw [g.symm (Ψ z), inner_gradientFun]
    exact hc.symm
  have hb := LinearMap.BilinForm.apply_self_le_two_mul_sum_sq_of_gram_error_le_half
    (g.inner (Ψ z)).toBilinForm (fun i => gradientFun g (y i) (Ψ z))
    (by simp only [Fintype.card_fin]; rfl) hgram (A v)
  simp only [ContinuousLinearMap.toBilinForm_apply, hpair,
    ← EuclideanSpace.real_norm_sq_eq] at hb
  change Real.sqrt (g.inner (Ψ z) (A v) (A v)) ≤ _
  exact (Real.sqrt_le_sqrt hb).trans_eq (by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg v)])

/-- Pulling an actual smooth scalar through the coordinate inverse controls its
Euclidean differential by its intrinsic gradient, with no model-norm comparison. -/
theorem norm_fderiv_comp_coordinateLocalInverse_le
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) {p : M}
    (h : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) p)
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ h.localInverse.source)
    (hgram : (∑ i, ∑ j, |g.inner (h.localInverse z)
      (gradientFun g (y i) (h.localInverse z)) (gradientFun g (y j) (h.localInverse z)) -
        (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ)) :
    ‖fderiv ℝ (fun a => w (h.localInverse a)) z‖ ≤
      Real.sqrt 2 * Real.sqrt (normGradSqFun g w (h.localInverse z)) := by
  let Ψ := h.localInverse
  have hΨ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I Ψ z :=
    (h.contMDiffOn_localInverse.contMDiffAt
      (h.localInverse.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let A := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I Ψ z
  have hc := mvfderiv_comp_apply z (hw.mdifferentiable (by simp) (Ψ z)) hΨ v
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (fun a => w (Ψ a)) z v = _ at hc
  change ‖fderiv ℝ (fun a => w (Ψ a)) z v‖ ≤ _
  rw [hc, Real.norm_eq_abs, ← inner_gradientFun g]
  have hb := sqrt_inner_coordinateLocalInverse_mfderiv_le g y hy h hz hgram v
  calc
    _ ≤ Real.sqrt (g.inner (Ψ z) (gradientFun g w (Ψ z)) (gradientFun g w (Ψ z))) *
        Real.sqrt (g.inner (Ψ z) (A v) (A v)) :=
      g.abs_metric_inner_le_sqrt_metric_quadratic (Ψ z) (gradientFun g w (Ψ z)) (A v)
    _ ≤ Real.sqrt (g.inner (Ψ z) (gradientFun g w (Ψ z)) (gradientFun g w (Ψ z))) *
        (Real.sqrt 2 * ‖v‖) := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = _ := by
      change Real.sqrt (normGradSqFun g w (Ψ z)) * (Real.sqrt 2 * ‖v‖) = _
      ring

end DifferentialGeometry.Geometry.Operator
