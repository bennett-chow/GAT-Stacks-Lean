/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Integral
import RicciFlow.MeasureTheory.Information.ManifoldFisherForm
import DifferentialGeometry.Geometry.Operator.HessianComposition
/-!
# Mean intrinsic log-density Hessians

For a jointly smooth positive normalized density, differentiation of its actual
mass-one integral gives the mean intrinsic log-Hessian as minus its Fisher form.
The metric on the pole manifold is arbitrary and fixed. The sample measure is
also fixed; it is weighted by the same density. No heat equation or curvature
condition is used, and no kernel existence is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
namespace MeasureTheory
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private theorem hess_log_identity (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ z, 0 < f z)
    (x : M) (v w : TangentSpace I x) :
    hessFun g f x v w = f x *
      (hessFun g (fun z => Real.log (f z)) x v w +
        mvfderiv I (fun z => Real.log (f z)) x v *
        mvfderiv I (fun z => Real.log (f z)) x w) := by
  have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => Real.log (f z)) := by
    intro z
    exact (Real.contDiffAt_log.mpr (hpos z).ne').comp_contMDiffAt hf.contMDiffAt
  have he : (fun z => Real.exp (Real.log (f z))) = f := by
    funext z
    exact Real.exp_log (hpos z)
  have h := hessFun_comp g Real.contDiff_exp hl x v w
  simp only [Real.deriv_exp, he, Real.exp_log (hpos x)] at h
  rw [h]
  ring

private theorem hess_const (g : SmoothRiemannianMetric I M)
    (c : ℝ) (x : M) (v w : TangentSpace I x) :
    hessFun g (fun _ : M => c) x v w = 0 := by
  have hz : hessFun g (fun _ : M => (0 : ℝ)) x = 0 := by
    have hh := congrFun (hessFun_smul g 0 (fun _ : M => (1 : ℝ))) x
    change hessFun g (0 : M → ℝ) x = 0
    simpa using hh
  have hh := DifferentialGeometry.Geometry.Connection.hessFun_add_const g c
    (U := univ) (f := fun _ : M => (0 : ℝ)) isOpen_univ contMDiffOn_const (mem_univ x)
  have he : hessFun g (fun _ : M => c) x = 0 := by simpa [hz] using hh
  rw [he]
  rfl


variable [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]

omit [T2Space M] in
/-- The actual log-density Hessian is integrable under the density-weighted
measure. Positivity and joint smoothness suffice; no normalization is required. -/
theorem integrable_manifoldDensity_log_hessian
    (g : SmoothRiemannianMetric I M) (μ : Measure N) [IsFiniteMeasure μ]
    (ρ : M → N → ℝ)
    (hρ : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ρ))
    (hpos : ∀ z y, 0 < ρ z y) (x : M) (v w : TangentSpace I x) :
    Integrable (fun y => hessFun g (fun z => Real.log (ρ z y)) x v w)
      (μ.withDensity (fun y => ENNReal.ofReal (ρ x y))) := by
  have hlog : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞
      (fun z : M × N => Real.log (ρ z.1 z.2)) := by
    intro z
    exact (Real.contDiffAt_log.mpr (hpos z.1 z.2).ne').comp_contMDiffAt
      (f := Function.uncurry ρ) (x := z) hρ.contMDiffAt
  have hc : Continuous (ρ x) :=
    hρ.continuous.comp (continuous_const.prodMk continuous_id)
  have hiρ : Integrable (ρ x) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ν := μ.withDensity (fun y => ENNReal.ofReal (ρ x y))
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hiρ.2
  have hl := hessFun_integral_mul g ν isOpen_univ
    (fun z : M × N => Real.log (ρ z.1 z.2))
    (by simpa only [univ_prod_univ] using hlog.contMDiffOn)
    (fun _ => 1) continuous_const (mem_univ x) v w
  simpa only [one_mul] using hl.1

/-- Twice differentiating the actual mass-one law identifies the mean intrinsic
log-density Hessian with minus the actual Fisher form, in all tangent directions. -/
theorem integral_manifoldDensity_log_hessian
    (g : SmoothRiemannianMetric I M) (μ : Measure N) [IsFiniteMeasure μ]
    (ρ : M → N → ℝ)
    (hρ : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ρ))
    (hpos : ∀ z y, 0 < ρ z y) (hnorm : ∀ z, (∫ y, ρ z y ∂μ) = 1)
    (x : M) (v w : TangentSpace I x) :
    (∫ y, hessFun g (fun z => Real.log (ρ z y)) x v w
      ∂μ.withDensity (fun y => ENNReal.ofReal (ρ x y))) =
      -manifoldDensityFisherForm μ ρ (hρ.of_le (by simp)) hpos x v w := by
  have hc : Continuous (ρ x) :=
    hρ.continuous.comp (continuous_const.prodMk continuous_id)
  have hiρ : Integrable (ρ x) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ν := μ.withDensity (fun y => ENNReal.ofReal (ρ x y))
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hiρ.2
  have hli := integrable_manifoldDensity_log_hessian g μ ρ hρ hpos x v w
  have hqv := continuous_manifoldDensityScore ρ (hρ.of_le (by simp)) hpos x v
  have hqw := continuous_manifoldDensityScore ρ (hρ.of_le (by simp)) hpos x w
  have hqi : Integrable (fun y => manifoldDensityScore I ρ x v y *
      manifoldDensityScore I ρ x w y) ν :=
    (hqv.mul hqw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := (hessFun_integral_mul g μ isOpen_univ (Function.uncurry ρ)
    (by simpa only [univ_prod_univ] using hρ.contMDiffOn)
    (fun _ => 1) continuous_const (mem_univ x) v w).2
  simp only [one_mul, Function.uncurry_apply_pair] at hm
  have he : (fun z => ∫ y, ρ z y ∂μ) = fun _ => 1 := funext hnorm
  rw [he, hess_const] at hm
  have hchain (y : N) : hessFun g (fun z => ρ z y) x v w =
      ρ x y * (hessFun g (fun z => Real.log (ρ z y)) x v w +
        manifoldDensityScore I ρ x v y * manifoldDensityScore I ρ x w y) := by
    exact hess_log_identity g
      (hρ.comp (contMDiff_id.prodMk contMDiff_const)) (fun z => hpos z y) x v w
  simp_rw [hchain] at hm
  have hcvt : (∫ y, hessFun g (fun z => Real.log (ρ z y)) x v w +
      manifoldDensityScore I ρ x v y * manifoldDensityScore I ρ x w y ∂ν) =
      ∫ y, ρ x y * (hessFun g (fun z => Real.log (ρ z y)) x v w +
      manifoldDensityScore I ρ x v y * manifoldDensityScore I ρ x w y) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hpos x _).le, smul_eq_mul]
  rw [← hcvt, integral_add hli hqi] at hm
  change (∫ y, hessFun g (fun z => Real.log (ρ z y)) x v w ∂ν) = -_
  change (∫ y, hessFun g (fun z => Real.log (ρ z y)) x v w ∂ν) =
    -(∫ y, manifoldDensityScore I ρ x v y * manifoldDensityScore I ρ x w y ∂ν)
  linarith
end MeasureTheory
