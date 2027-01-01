/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.HarmonicRemotePoles
import RicciFlow.CheegerNaber2015.Slicing.RadialImage

/-!
# Exact scalar levels near an original splitting point

The two-sided harmonic gradient curve is selected by local volume averaging.
Its scalar values bracket the specified level. Thus the level belongs to
the actual source image and lies at approximately its coordinate distance.
-/

noncomputable section

open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A harmonic coordinate with small unit-gradient defect on a buffered ball
attains a specified value on the actual manifold. The loss in distance
comes from the transport error and the radius of the starting ball. -/
theorem exists_scalar_level_of_harmonic_gradient_defect
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (x : M)
    (f : M → ℝ) (b : ℝ) {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hΔ : ∀ z ∈ U, laplacian (LeviCivita g) g f z = 0) {ρ C ε : ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hgrad : ∀ z ∈ U, Real.sqrt (normGradSqFun g f z) ≤ C)
    (hroom : riemannianClosedBallOf g x (ρ + C * (|b - f x| + ρ * C + ε)) ⊆ U)
    (herror : ((riemannianVolumeMeasure I M g) (riemannianBallOf g x ρ))⁻¹ *
      ENNReal.ofReal (2 * (|b - f x| + ρ * C + ε)) *
      (∫⁻ z in U, ‖normGradSqFun g f z - 1‖ₑ ∂riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal ε) :
    ∃ z ∈ U, f z = b ∧ (riemannianEDistOf g x z).toReal ≤ ρ + C * (|b - f x| + ρ * C + ε) := by
  let L := |b - f x| + ρ * C + ε
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let r := ρ + C * L
  have hr : 0 < r := add_pos_of_pos_of_nonneg hρ (mul_nonneg hC hL)
  have hρr : ρ ≤ r := le_add_of_nonneg_right (mul_nonneg hC hL)
  have hK : riemannianClosedBallOf g x r ⊆ U := hroom
  obtain ⟨γ, hγ0, hγ, hstay, hvel, _, hcost⟩ :=
    exists_harmonic_gradient_curve_with_small_unit_defect g x (hg.closedEBall_isCompact x r) hU hK
      hf hΔ hC hgrad hρ hL (le_refl r)
  have hbudget := hcost.trans herror
  have hρU : riemannianBallOf g x ρ ⊆ U := by
    intro y hy
    exact hK (hy.le.trans (ENNReal.ofReal_le_ofReal hρr))
  have hbase := abs_sub_le_radius_mul_of_gradient_bound g hg x hρ hC
    ((hf.mono hρU).of_le (by simp)) (fun z hz => hgrad z (hρU hz)) hγ0
  have hincrement (s t : ℝ) (hst : s ≤ t) (hsub : Icc s t ⊆ Icc (-L) L) :
      |f (γ t) - f (γ s) - (t - s)| ≤ ε := by
    have hh := enorm_scalar_increment_sub_time_le_gradient_defect g hU hf
      (hγ.of_le (by simp)) hst (fun _ ht => hK (hstay (hsub ht))) (fun a ha => hvel a (hsub ha))
    have he := hh.trans ((lintegral_mono_set hsub).trans hbudget)
    rw [Real.enorm_eq_ofReal_abs] at he
    exact (ENNReal.ofReal_le_ofReal_iff hε).mp he
  have hlo := hincrement (-L) 0 (neg_nonpos.mpr hL) (Icc_subset_Icc le_rfl hL)
  have hhi := hincrement 0 L hL (Icc_subset_Icc (neg_nonpos.mpr hL) le_rfl)
  simp only [zero_sub, neg_neg, sub_zero] at hlo hhi
  have hboth : b ∈ Icc (f (γ (-L))) (f (γ L)) := by
    have hab := abs_le.mp hbase
    have hneg := (abs_le.mp hlo).1
    have hpos := (abs_le.mp hhi).1
    dsimp [L] at hneg hpos
    exact ⟨by linarith [neg_le_abs (b - f x)], by linarith [le_abs_self (b - f x)]⟩
  have hcomp : ContinuousOn (f ∘ γ) (Icc (-L) L) :=
    hf.continuousOn.comp hγ.continuous.continuousOn (fun _ ht => hK (hstay ht))
  obtain ⟨t, ht, hlevel⟩ := intermediate_value_Icc (by linarith : -L ≤ L) hcomp hboth
  exact ⟨γ t, hK (hstay ht), hlevel, (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hstay ht)).trans_eq (ENNReal.toReal_ofReal hr.le)⟩

end DifferentialGeometry
