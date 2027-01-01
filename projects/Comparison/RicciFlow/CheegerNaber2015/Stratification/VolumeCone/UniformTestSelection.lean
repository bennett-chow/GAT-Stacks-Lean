/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TestPointVariation

/-! A single endpoint good for every test point in a prescribed interior ball. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace DifferentialGeometry

/-- Positive volume in each test ball upgrades a product-mean quadratic estimate to
simultaneous control for every interior test point with one endpoint in a specified set. -/
theorem exists_uniform_quadratic_tests_in_set {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ] (o : X)
    {a R ρ ε : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hρR : ρ ≤ R)
    (P : X → X) (hP : AEMeasurable P μ) (hPr : ∀ x, dist o (P x) = a * dist o x)
    {A : Set X} (hA : NullMeasurableSet A μ) (hAB : A ⊆ ball o (2 * R)) {k : ℝ≥0∞}
    (hmass : ∀ y ∈ ball o R, k ≤ μ (ball y ρ))
    (hsmall : (∫⁻ p in ball o (2 * R) ×ˢ ball o (2 * R),
      ‖quadraticContractionError dist o a P p.1 p.2‖ₑ ∂μ.prod μ) < ENNReal.ofReal ε * k * μ A) :
    ∃ x ∈ A, ∀ y ∈ ball o R, |quadraticContractionError dist o a P y x| ≤ ε + 20 * R * ρ := by
  let S := ball o (2 * R)
  let err := fun p : X × X => ‖quadraticContractionError dist o a P p.1 p.2‖ₑ
  have hE : AEMeasurable err (μ.prod μ) := by
    have hP' : AEMeasurable (fun p : X × X => P p.2) (μ.prod μ) := hP.comp_snd
    dsimp only [err, quadraticContractionError]
    fun_prop
  by_contra! hn
  have hrow {x : X} (hx : x ∈ A) : ENNReal.ofReal ε * k ≤ ∫⁻ y in S, err (y,x) ∂μ := by
    obtain ⟨y, hy, hbad⟩ := hn x hx
    have hxS := hAB hx
    have hR : 0 < R := dist_nonneg.trans_lt (show dist y o < R from hy)
    have hyS : y ∈ S := ball_subset_ball (by linarith : R ≤ 2 * R) hy
    have hPx : P x ∈ closedBall o (2 * R) := by
      rw [mem_closedBall, dist_comm, hPr]
      have hxo : dist o x < 2 * R := (dist_comm x o) ▸ hxS
      exact (mul_le_of_le_one_left dist_nonneg ha.2).trans hxo.le
    have hsub : ball y ρ ⊆ S := by
      intro z hz
      have hzy : dist z y < ρ := hz
      have hyo : dist y o < R := hy
      change dist z o < 2 * R
      linarith [dist_triangle z y o]
    have hsmallball {z : X} (hz : z ∈ ball y ρ) : ENNReal.ofReal ε ≤ err (z,x) := by
      have H := abs_quadraticContractionError_sub_le o (P := P) ha (ball_subset_closedBall hxS)
        hPx (ball_subset_closedBall hyS) (ball_subset_closedBall (hsub hz))
      have hzy : dist y z < ρ := (dist_comm z y) ▸ hz
      have H' := abs_add_le (quadraticContractionError dist o a P y x -
        quadraticContractionError dist o a P z x) (quadraticContractionError dist o a P z x)
      rw [sub_add_cancel] at H'
      change ENNReal.ofReal ε ≤ ‖quadraticContractionError dist o a P z x‖ₑ
      rw [← ofReal_norm, Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      have hmul := mul_le_mul_of_nonneg_left hzy.le (by positivity : 0 ≤ 10*(2 * R))
      linarith
    calc
      _ ≤ ENNReal.ofReal ε * μ (ball y ρ) := mul_le_mul' le_rfl (hmass y hy)
      _ = ∫⁻ _z in ball y ρ, ENNReal.ofReal ε ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in ball y ρ, err (z,x) ∂μ :=
        setLIntegral_mono' measurableSet_ball fun _ hz => hsmallball hz
      _ ≤ _ := lintegral_mono_set hsub
  apply (not_le_of_gt hsmall)
  rw [setLIntegral_prod_symm err hE.restrict, ← setLIntegral_const]
  apply le_trans _ (lintegral_mono_set hAB)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem₀ hA] with x hx
  exact hrow hx

end DifferentialGeometry
