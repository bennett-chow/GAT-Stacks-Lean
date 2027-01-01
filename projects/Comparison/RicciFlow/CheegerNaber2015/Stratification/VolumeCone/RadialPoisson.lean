/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonTest
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonCorrection

/-! Smooth interior radial Poisson replacement with explicit energy and height control. -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Integral.Measure Integral.L2 Analysis
  Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- The original unit lower Ricci bound implies the local bound for the Poisson barrier
on every ball of radius at most one quarter. -/
theorem small_ball_poisson_ricci_of_global (g : SmoothRiemannianMetric I M)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (o : M) {R : ℝ} (hR : 0 < R) (hsmall : R ≤ 1 / 4) :
    ricciBoundedBelowOn g (riemannianBallOf g o (30 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (16 * R ^ 2)) := by
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hbound : -m / (16 * R ^ 2) ≤ -m := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * R ^ 2)).mpr
    have hr : 16 * R ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ R + 1 / 4 by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hr)]
  exact fun x _ v => (mul_le_mul_of_nonneg_right hbound (metric_inner_self_nonneg g x v)).trans
    (hRic x v)

/-- On an original small ball, a smooth replacement of minus the doubled quadratic cutoff
has constant Laplacian and its H¹₀ correction energy is bounded by the doubled radial defect. -/
theorem exists_radial_poisson_replacement (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (o p : M) {R : ℝ} (hR : 0 < R) (hsmall : R ≤ 1 / 4)
    (hfar : 6 * R ≤ (riemannianEDistOf g o p).toReal) :
    let n := Module.finrank ℝ E
    let S := 2 * R
    let c := 2 * (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) * S
    let K := 4 + 2 * c * (1 + 16 / annularCutoffForcing n)
    let U := riemannianBallOf g o R
    let V := riemannianBallOf g o S
    let μ := riemannianVolumeMeasure I M g
    let χ := quadraticBallCutoff g o S
    let D := tensorCovGradL2Compl g 0 0
    let J := tensorH1ScalarLpNoncompact g
    ∀ z ∈ scalarH10 g V, (J z : M → ℝ) =ᵐ[μ] χ →
      ∃ (w : TensorH1Compl g 0 0) (b : M → ℝ), w ∈ scalarH10 g U ∧
        (J (w - z) : M → ℝ) =ᵐ[μ] b ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U ∧
        (∀ x ∈ U, laplacian (LeviCivita g) g b x = c ∧ |b x| ≤ K * R ^ 2) ∧
        ‖D w‖ ^ 2 ≤ K * (c * (∫ x, χ x ∂μ) - ‖D z‖ ^ 2) := by
  intro n S c K U V μ χ D J z hz hrep
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let A := c * (1 + 16 / annularCutoffForcing n) * R ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF := (annular_cutoff_forcing_gap_properties n).1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hUV : U ⊆ V := riemannianBallOf_mono g o (by dsimp [S]; linarith)
  have hUm : MeasurableSet U :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hRic' := small_ball_poisson_ricci_of_global g hRic o hR hsmall
  obtain ⟨P, hbP, hΔP⟩ := exists_compact_poisson_datum_on_ball g hg hn o p hR hc hfar hRic'
  obtain ⟨hχ, _, hχc, L, hL⟩ := quadraticBallCutoff_properties g hg o hS
  have hχb (x : M) : |χ x| ≤ S ^ 2 := by
    rw [abs_of_nonneg (hχ x)]
    exact sub_le_self _ (sq_nonneg _)
  have hRic9 : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R)) (m * (-(1 ^ 2))) := by
    simpa only [one_pow, mul_neg, mul_one] using
      (ricciBoundedBelowOn_of_global (s := riemannianBallOf g o (9 * R)) hRic)
  obtain ⟨w, b, hw, hwb, hb, hΔ, hpair⟩ := exists_compact_datum_poisson_correction g hg hn o p
    hR (q := 1) (by norm_num) (by linarith) hRic9 (sq_nonneg S) hA hL hχc hχb z hrep P
    (fun x => (abs_of_nonneg (hbP x).1).trans_le (hbP x).2) hΔP
  have hbound : S ^ 2 + 2 * A = K * R ^ 2 := by dsimp [A, K, S]; ring
  refine ⟨w, b, hw, hwb, hb, fun x hx => ⟨(hΔ x hx).1, (hΔ x hx).2.trans_eq hbound⟩, ?_⟩
  obtain ⟨_, _, _, hout, _⟩ := scalarH10_exists_weak_gradient_zero_off g hUm w hw
  have hheight : ∀ᵐ x ∂μ, -K * χ x ≤ J w x := by
    change (J (w - z) : M → ℝ) =ᵐ[μ] b at hwb
    rw [map_sub] at hwb
    filter_upwards [hout, hwb, Lp.coeFn_sub (J w) (J z), hrep] with x h0 hbx hsub hzx
    by_cases hx : x ∈ U
    · have hd : (riemannianEDistOf g o x).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hx
      have hlow : R ^ 2 ≤ χ x := by
        change R ^ 2 ≤ S ^ 2 - min S (riemannianEDistOf g o x).toReal ^ 2
        rw [min_eq_right (by dsimp [S]; linarith)]
        dsimp [S]
        have hd' := pow_le_pow_left₀ (ENNReal.toReal_nonneg (a := riemannianEDistOf g o x)) hd.le 2
        nlinarith only [hd', sq_nonneg R]
      have hbnd := (abs_le.mp ((hΔ x hx).2.trans_eq hbound)).1
      have hid : J w x - J z x = b x := hsub.symm.trans hbx
      rw [hzx] at hid
      nlinarith only [hid, hbnd, mul_le_mul_of_nonneg_left hlow hK, hχ x]
    · rw [show J w x = 0 from (h0 hx).1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) (hχ x)
  have hint (T : Set M) (hUT : U ⊆ T) : (∫ x in T, J w x ∂μ) = ∫ x, J w x ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hout] with x hx h
    exact (hx (fun hu => h (hUT hu))).1
  have hglobal : RicciBoundedBelow g (-(m * 1 ^ 2)) := by simpa using hRic
  have HH := poisson_correction_energy_le_radial_defect g hg o (q := 1) zero_le_one hS hglobal
    z w hz hrep (scalarH10_mono g hUV hw) K hheight
  simp only [mul_one] at HH
  apply HH
  change ⟪D (w - z), D w⟫_ℝ = -c * ∫ x in V, J w x ∂μ
  have hp := hpair w hw
  change ⟪D (w - z), D w⟫_ℝ = -c * ∫ x in U, J w x ∂μ at hp
  simpa only [hint U (Subset.rfl), hint V hUV] using hp

end DifferentialGeometry
