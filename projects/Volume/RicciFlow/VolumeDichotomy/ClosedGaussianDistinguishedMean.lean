/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianMass
import RicciFlow.Analysis.Integration.GaussianMoment

/-! # The moment of the normalized distinguished density on a Gaussian unit slice -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- On a Gaussian shrinking realization, the probability normalization of the actual
density fixes the additive constant in its potential and its mean equals half the dimension. -/
theorem gaussian_distinguished_potential_mean_of_probability
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (gaussian : isGaussianGradientRicciSoliton (E := E) g f 1)
    (k : M → ℝ) (density : ∀ x, k x =
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)) :
    let V := riemannianVolumeMeasure I M g
    let μ := V.withDensity (fun x => ENNReal.ofReal (k x))
    IsProbabilityMeasure μ → (∫ x, f x ∂μ) = (Module.finrank ℝ E : ℝ) / 2 := by
  intro V μ prob
  let : IsProbabilityMeasure μ := prob
  obtain ⟨_,ψ,b,metric,pot⟩ := gaussian
  let c := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  let F (v : E) := ‖v‖ ^ 2 / 4
  have val (v : E) : f (ψ.symm v) + b = F v := by
    have h := congrArg (fun a : C^∞⟮I, M; ℝ⟯ => a (ψ.symm v)) pot
    change f (ψ.symm v) + b = gaussianPotential (ψ (ψ.symm v)) at h
    simpa only [ψ.apply_symm_apply,gaussianPotential_apply,F] using h
  have m : Diffeomorph.pullbackMetricCross euclideanMetric ψ = g := by
    rw [metric]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner,one_mul]
  have volumeMap : V = (volume : Measure E).map ψ.symm := by
    change riemannianVolumeMeasure I M g = _
    rw [← m,riemannianVolumeMeasure_pullback_cross,riemannianVolumeMeasure_euclideanMetric]
  have ck : Continuous k := by
    rw [show k = _ from funext density]
    exact continuous_const.mul (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  have pos (x : M) : 0 < k x := by
    rw [density]; positivity
  have mass : (∫ x, k x ∂V) = 1 := by
    have h : (∫ x : M, (1 : ℝ) ∂μ) = 1 := by simp
    rw [show μ = V.withDensity _ from rfl,integral_withDensity_eq_integral_toReal_smul
      ck.measurable.ennreal_ofReal (by simp)] at h
    simpa only [smul_eq_mul,mul_one,ENNReal.toReal_ofReal (pos _).le] using h
  have formula (v : E) : k (ψ.symm v) = Real.exp b * (c * Real.exp (-F v)) := by
    rw [density,show -f (ψ.symm v) = b + -F v by linarith [val v],Real.exp_add]
    ring
  have intOne : (∫ v : E, c * Real.exp (-F v)) = 1 := by
    have arg (v : E) : -F v = -(1/4 : ℝ) * ‖v‖ ^ 2 := by dsimp [F]; ring
    simp_rw [arg]
    rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
    dsimp [c]
    rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,← Real.rpow_add (by positivity),
      show -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [volumeMap,integral_map ψ.symm.contMDiff.continuous.measurable.aemeasurable
    ck.aestronglyMeasurable] at mass
  simp_rw [formula] at mass
  rw [integral_const_mul,intOne,mul_one] at mass
  have zero : b = 0 := Real.exp_injective (mass.trans Real.exp_zero.symm)
  rw [show μ = V.withDensity _ from rfl,integral_withDensity_eq_integral_toReal_smul
    ck.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (pos _).le,smul_eq_mul]
  have mf : AEStronglyMeasurable (fun x : M => k x * f x) ((volume : Measure E).map ψ.symm) :=
    (ck.mul f.contMDiff.continuous).aestronglyMeasurable
  rw [volumeMap,integral_map ψ.symm.contMDiff.continuous.measurable.aemeasurable mf]
  convert (normalized_gaussian_entropy_integral (E := E)).2 using 1
  apply integral_congr_ae
  filter_upwards with v
  rw [formula,mass,one_mul,show f (ψ.symm v) = F v by linarith [val v]]
  dsimp only [c,F]
  simp only [neg_div]
  ring

end RicciFlow.VolumeDichotomy
