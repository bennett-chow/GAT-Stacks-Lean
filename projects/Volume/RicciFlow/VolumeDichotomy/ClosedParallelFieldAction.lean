/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Connection.GlobalParallelLineSplitting
import RicciFlow.VolumeDichotomy.ClosedSignedChartLocalTranslations

/-! # Intrinsic metric preservation by a complete parallel field

An arbitrary complete integral family agrees with the canonical native flow
by uniqueness. The native parallel-flow variation formula then preserves the
full metric. Intrinsic extended distances are treated separately from any
ambient metric on a larger slice.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
  DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- Every complete integral family of a parallel field preserves all tangent
pairings. Neither spatial completeness nor an ambient isometry is assumed. -/
theorem complete_integral_family_preserves_metric_of_parallel
    (g : SmoothRiemannianMetric I M) (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (φ : ℝ → M → M) (hzero : ∀ x, φ 0 x = x)
    (hcurve : ∀ x, IsMIntegralCurve (fun t => φ t x) X)
    (hparallel : ∀ x, ∀ q : TangentSpace I x, (LeviCivita g) X x q = 0)
    (t : ℝ) (x : M) (v w : TangentSpace I x) :
    g.inner (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x w) =
      g.inner x v w := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let hc : ∀ y : M, ∃ γ : ℝ → M, γ 0 = y ∧ IsMIntegralCurve γ X :=
    fun y => ⟨fun s => φ s y, hzero y, hcurve y⟩
  have hv : CMDiff 1 (fun y => (⟨y, X y⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le (by norm_num)
  have heq : φ t = fun y => DifferentialGeometry.Analysis.ODE.curveAt X hc y t := by
    funext y
    have eqc := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
      (hcurve y) (DifferentialGeometry.Analysis.ODE.curveAt_integralCurve X hc y)
      ((hzero y).trans (DifferentialGeometry.Analysis.ODE.curveAt_zero X hc y).symm)
    exact congrFun eqc t
  rw [heq]
  exact globalIntegralCurve_inner_eq_of_parallel_section g X hc hparallel t x v w

/-- Vanishing of the genuine covariant Hessian makes a complete gradient
family preserve the full Riemannian metric. A unit-gradient assumption is unnecessary. -/
theorem complete_gradient_family_preserves_metric_of_hessian_zero
    (g : SmoothRiemannianMetric I M) (b : M → ℝ)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (φ : ℝ → M → M) (hzero : ∀ x, φ 0 x = x)
    (hcurve : ∀ x, IsMIntegralCurve (fun t => φ t x) (gradientFun g b))
    (hH : ∀ x, hessTensorAt g b x = 0) (t : ℝ) (x : M) (v w : TangentSpace I x) :
    g.inner (φ t x) (mfderiv I I (φ t) x v) (mfderiv I I (φ t) x w) =
      g.inner x v w := by
  exact complete_integral_family_preserves_metric_of_parallel g (gradG g ⟨b, hb⟩)
    φ hzero hcurve (closedLine_chart_gradient_parallel g hb hH) t x v w

/-- A smooth real action whose generator is parallel preserves the intrinsic
Riemannian extended distance, including between different components. -/
theorem smooth_real_action_preserves_intrinsic_edist_of_parallel
    (g : SmoothRiemannianMetric I M) (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (φ : ℝ → M → M)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry φ))
    (hzero : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ s (φ t x) = φ (s + t) x)
    (hcurve : ∀ x, IsMIntegralCurve (fun t => φ t x) X)
    (hparallel : ∀ x, ∀ q : TangentSpace I x, (LeviCivita g) X x q = 0)
    (t : ℝ) (x y : M) :
    riemannianEDistOf g (φ t x) (φ t y) = riemannianEDistOf g x y := by
  have hslice (s : ℝ) : ContMDiff I I ∞ (φ s) :=
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  let F : M ≃ₘ⟮I, I⟯ M :=
    { toEquiv :=
        { toFun := φ t
          invFun := φ (-t)
          left_inv := fun z => by rw [hadd, neg_add_cancel, hzero]
          right_inv := fun z => by rw [hadd, add_neg_cancel, hzero] }
      contMDiff_toFun := hslice t
      contMDiff_invFun := hslice (-t) }
  have hpull : Diffeomorph.pullbackMetricCross g F = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    exact complete_integral_family_preserves_metric_of_parallel g X φ hzero hcurve
      hparallel t z v w
  have hd := riemannianEDistOf_pullbackMetricCross g F x y
  rw [hpull] at hd
  exact hd.symm

/-- The actual affine-gradient action is intrinsically distance preserving.
The Hessian is the tensor delivered by the native selected-slice theorem. -/
theorem smooth_gradient_action_preserves_intrinsic_edist_of_hessian_zero
    (g : SmoothRiemannianMetric I M) (b : M → ℝ)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) (φ : ℝ → M → M)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry φ))
    (hzero : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ s (φ t x) = φ (s + t) x)
    (hcurve : ∀ x, IsMIntegralCurve (fun t => φ t x) (gradientFun g b))
    (hH : ∀ x, hessTensorAt g b x = 0) (t : ℝ) (x y : M) :
    riemannianEDistOf g (φ t x) (φ t y) = riemannianEDistOf g x y := by
  exact smooth_real_action_preserves_intrinsic_edist_of_parallel g (gradG g ⟨b, hb⟩)
    φ hsmooth hzero hadd hcurve (closedLine_chart_gradient_parallel g hb hH) t x y

end RicciFlow.VolumeDichotomy
