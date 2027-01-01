/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! Derivatives of actual gradient Gram entries.
Sources: Chow, Lectures on Differential Geometry, GSM245, chow-lecture04.tex,
`eq:metric compatibility LC`; chow-lecture07.tex,
`eq: covar deriv of metric g is zero`; chow-lecture08.tex, `eq: Hess of fcn u`.
Application: CN15 published Section 3.2, (3.57). -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Set Filter Finset
open Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [T2Space M] in
private theorem gradFun_germ (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) : gradFun g f x = gradFun g h x := by
  rw [gradFun_def, gradFun_def, heq.mfderiv_eq]
  rfl

private theorem mfderiv_inner_gradFun_global (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x v =
      hessFun g f x v (gradFun g h x) + hessFun g h x v (gradFun g f x) := by
  have hfg := (gradFun_contMDiff_total_section g hf x).mdifferentiableAt (by simp)
  have hhg := (gradFun_contMDiff_total_section g hh x).mdifferentiableAt (by simp)
  rw [(LeviCivita_isMetricCompatible g).apply hfg hhg v]
  rw [hessFun_eq_cov_grad g hf, hessFun_eq_cov_grad g hh]
  congr 1
  exact g.symm x _ _

/-- Pairings of actual gradients are smooth wherever the two functions are smooth. -/
theorem contMDiffOn_inner_gradFun (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (gradFun g f y) (gradFun g h y)) U := by
  intro x hx
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHh⟩ := exists_smooth_germ hU hx hh
  have hglobal := contMDiff_g_inner_of_smooth_sections g
    (gradG g (show C^∞⟮I, M; ℝ⟯ from ⟨F, hF⟩))
    (gradG g (show C^∞⟮I, M; ℝ⟯ from ⟨H, hH⟩))
  apply ContMDiffAt.contMDiffWithinAt
  apply hglobal.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds, hHh.eventuallyEq_nhds] with y hyF hyH
  exact congrArg₂ (fun v w => g.inner y v w) (gradFun_germ g hyF.symm) (gradFun_germ g hyH.symm)

/-- The derivative of a gradient pairing is the sum of the two actual Hessian
contractions, under smoothness only on the specified open neighborhood. -/
theorem mfderiv_inner_gradFun_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x v =
      hessFun g f x v (gradFun g h x) + hessFun g h x v (gradFun g f x) := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHh⟩ := exists_smooth_germ hU hx hh
  have hpair : (fun y => g.inner y (gradFun g F y) (gradFun g H y)) =ᶠ[𝓝 x]
      fun y => g.inner y (gradFun g f y) (gradFun g h y) := by
    filter_upwards [hFf.eventuallyEq_nhds, hHh.eventuallyEq_nhds] with y hyF hyH
    rw [gradFun_germ g hyF, gradFun_germ g hyH]
  have hformula := mfderiv_inner_gradFun_global g hF hH x v
  rw [hpair.mfderiv_eq] at hformula
  rw [hessFun_congr g hFf, hessFun_congr g hHh, gradFun_germ g hFf,
    gradFun_germ g hHh] at hformula
  exact hformula

omit [I.Boundaryless] [T2Space M] in
private theorem abs_hessFun_le (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    |hessFun g f x v w| ≤ Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
      (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have h := abs_apply_le_sqrt_normSq0S g x 2 basis hON (hessTensorAt g f x)
    (Geometry.Curvature.vec2 (I := I) v w)
  simpa [hessTensorAt_apply, Fin.prod_univ_two, Geometry.Curvature.vec2] using h

/-- The norm of the gradient of an actual Gram entry is bounded by invariant
Hessian norms times the two gradient norms. -/
theorem sqrt_inner_gradFun_pairing_le_of_contMDiffOn (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
    Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤
      Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
        Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) +
      Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) *
        Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) := by
  let φ := fun y => g.inner y (gradFun g f y) (gradFun g h y)
  let V := gradFun g φ x
  have hV : 0 ≤ g.inner x V V := metric_inner_self_nonneg g x V
  have hdiff := mfderiv_inner_gradFun_of_contMDiffOn g hU hx hf hh V
  have hpair : g.inner x V V =
      hessFun g f x V (gradFun g h x) + hessFun g h x V (gradFun g f x) :=
    (inner_gradFun g φ x V).trans hdiff
  have hb : g.inner x V V ≤
      (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
        Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) +
      Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) *
        Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) * Real.sqrt (g.inner x V V) := by
    calc
      _ = |g.inner x V V| := (abs_of_nonneg hV).symm
      _ = |hessFun g f x V (gradFun g h x) + hessFun g h x V (gradFun g f x)| := by
        rw [hpair]
      _ ≤ |hessFun g f x V (gradFun g h x)| + |hessFun g h x V (gradFun g f x)| :=
        abs_add_le _ _
      _ ≤ _ := (add_le_add (abs_hessFun_le g f x V _) (abs_hessFun_le g h x V _)).trans_eq
        (by ring)
  change Real.sqrt (g.inner x V V) ≤ _
  generalize hB : Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
      Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) +
    Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) *
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = B at hb ⊢
  have hB0 : 0 ≤ B := by rw [← hB]; positivity
  nlinarith [Real.sqrt_nonneg (g.inner x V V), Real.sq_sqrt hV]
end DifferentialGeometry
