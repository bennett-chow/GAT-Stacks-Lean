/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.UniformTestSelection
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ContractionMass

/-! Forward and reverse radius witnesses with simultaneous interior test-point control. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace DifferentialGeometry

/-- Near equality of the contraction-volume comparison and small mean distance
error give both forward and reverse radial witnesses near any specified point. -/
theorem exists_forward_reverse_radial_pairs {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
    (o : X) {a R ρ ε κ C : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hR : 0 < R) (hρ : ρ ≤ a * R)
    (hε : 0 ≤ ε) (hκ : 0 ≤ κ) (hC : 1 ≤ C) (P : X → X) (hP : AEMeasurable P μ)
    (hPr : ∀ x, dist o (P x) = a * dist o x) :
    let S := ball o (2 * R)
    let T := ball o (a * (2 * R))
    let V := μ.real S
    0 < V →
    (∀ z ∈ ball o R, κ * V ≤ μ.real (ball z ρ)) →
    (∀ e : X → ℝ≥0∞, Measurable e →
      (∫⁻ x in S, e (P x) ∂μ) ≤ ENNReal.ofReal C * ∫⁻ z in T, e z ∂μ) →
    C * μ.real T ≤ (1 + κ / 2) * V →
    (∫⁻ p in S ×ˢ S, ‖quadraticContractionError dist o a P p.1 p.2‖ₑ ∂μ.prod μ) <
      ENNReal.ofReal (ε * (κ * V) * (κ / 2 * V)) →
    ∀ z ∈ ball o (a * R),
      let good := fun x : X => x ∈ S ∧
        ∀ y ∈ ball o R, |quadraticContractionError dist o a P y x| ≤ ε + 20 * R*ρ
      (∃ x, dist x z < ρ ∧ good x) ∧ (∃ x, dist (P x) z < ρ ∧ good x) := by
  intro S T V hV hmass hpush hnear hsmall z hz good
  have haR : a * R ≤ R := mul_le_of_le_one_left hR.le ha.2
  have hSR : T ⊆ S := ball_subset_ball (mul_le_of_le_one_left (by positivity) ha.2)
  have hSf : μ S ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hV).2.ne
  have hTf : μ T ≠ ⊤ := measure_ne_top_of_subset hSR hSf
  have hzt : ball z ρ ⊆ T := by
    intro u hu
    have h₁ : dist u z < ρ := hu
    have h₂ : dist z o < a * R := hz
    change dist u o < a * (2 * R)
    linarith [dist_triangle u z o]
  have hmass' (y : X) (hy : y ∈ ball o R) :
      ENNReal.ofReal (κ * V) ≤ μ (ball y ρ) :=
    (ENNReal.ofReal_le_ofReal (hmass y hy)).trans ENNReal.ofReal_toReal_le
  have hlow := hmass z (ball_subset_ball haR hz)
  have choose_good (A : Set X) (hA : NullMeasurableSet A μ) (hAS : A ⊆ S)
      (hlo : κ / 2 * V ≤ μ.real A) : ∃ x ∈ A, good x := by
    have hm := (ENNReal.ofReal_le_ofReal hlo).trans ENNReal.ofReal_toReal_le
    have hbudget := hsmall.trans_le (show ENNReal.ofReal (ε * (κ * V) * (κ / 2 * V)) ≤
        ENNReal.ofReal ε * ENNReal.ofReal (κ * V) * μ A by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hε]
      exact mul_le_mul' le_rfl hm)
    obtain ⟨x, hx, ht⟩ := exists_uniform_quadratic_tests_in_set μ o
      ⟨ha.1.le, ha.2⟩ (hρ.trans haR) P hP hPr hA hAS hmass' hbudget
    exact ⟨x, hx, hAS hx, ht⟩
  constructor
  · obtain ⟨x, hx, hg⟩ := choose_good (ball z ρ) measurableSet_ball.nullMeasurableSet
      (hzt.trans hSR) (by linarith [mul_nonneg hκ hV.le])
    exact ⟨x, hx, hg⟩
  · have hpre := measureReal_preimage_ge_of_contraction μ (S := S) (T := T) (P := P)
      measurableSet_ball measurableSet_ball hzt hSf hTf hP (zero_le_one.trans hC) hpush
    have hcl := (le_mul_of_one_le_left (show 0 ≤ μ.real (ball z ρ) from ENNReal.toReal_nonneg) hC)
    have hb : κ / 2 * V ≤ μ.real (S ∩ P ⁻¹' ball z ρ) := by
      change V - C * (μ.real T - μ.real (ball z ρ)) ≤ _ at hpre
      linarith
    obtain ⟨x, hx, hg⟩ := choose_good _ (measurableSet_ball.nullMeasurableSet.inter
      (hP.nullMeasurable measurableSet_ball)) inter_subset_left hb
    exact ⟨x, hx.2, hg⟩

end DifferentialGeometry
