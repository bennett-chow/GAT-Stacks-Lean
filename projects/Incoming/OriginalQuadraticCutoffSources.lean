/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeQuadraticCutoff
import OriginalMetricChordSources

/-! # Circular defects under the quadratic test -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Apply the paired estimate at every angle. The same angular
average is obtained at either sign of the radius. -/
def nativeCircleDeficitContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y d : E) (R h : ℝ) (D : E → ℝ), 0 < R → Measurable D → Integrable D ρ →
    (∀ x, 0 ≤ D x) → (∃ M : ℝ, ∀ x, D x ≤ M) →
    let K := fun x => max 0 (R ^ 2 - ‖x - y‖ ^ 2)
    let A := fun x => Real.circleAverage (fun z : ℂ => D x - D (x + z • d)) 0 h
    IntegrableOn (fun x => K x * A x) (Metric.ball y R) ρ ∧
    (∫ x in Metric.ball y R, K x * A x ∂ρ) ≤ h ^ 2 * ‖d‖ ^ 2 * ∫ x, D x ∂ρ

/-- Keep the two opposite radii until after the angular integral.
Fubini uses boundedness only on the fixed finite chart volume. -/
theorem native_circle_deficit : nativeCircleDeficitContract := by
  intro E _ _ _ _ _ ρ _ y d R h D hR hm hi hn hb K A
  obtain ⟨M, hM⟩ := hb
  let μ := ρ.restrict (Metric.ball y R)
  let τ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let F := fun (r : ℝ) (x : E) (θ : ℝ) =>
    K x * (D x - D (x + circleMap 0 r θ • d))
  let G := fun (r : ℝ) (θ : ℝ) => ∫ x, F r x θ ∂μ
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hk : Continuous K := by unfold K; fun_prop
  have hj (r : ℝ) : Integrable (Function.uncurry (F r)) (μ.prod τ) := by
    have hc : Continuous (fun a : E × ℝ => a.1 + circleMap 0 r a.2 • d) :=
      continuous_fst.add (((continuous_circleMap _ _).comp continuous_snd).smul continuous_const)
    have hf : Measurable (Function.uncurry (F r)) :=
      (hk.measurable.comp measurable_fst).mul
        ((hm.comp measurable_fst).sub (hm.comp hc.measurable))
    refine Integrable.of_bound hf.aestronglyMeasurable (R ^ 2 * M) (ae_of_all _ fun a => ?_)
    change ‖K a.1 * (D a.1 - D (a.1 + circleMap 0 r a.2 • d))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ K a.1 from le_max_left _ _)]
    refine mul_le_mul (max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))) ?_
      (abs_nonneg _) (sq_nonneg _)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hn _)).trans (hM _),
      (sub_le_self _ (hn _)).trans (hM _)⟩
  have hπ := Real.two_pi_pos
  have he (r : ℝ) (x : E) :
      (∫ θ, F r x θ ∂τ) = 2 * Real.pi *
        (K x * Real.circleAverage (fun z : ℂ => D x - D (x + z • d)) 0 r) := by
    unfold F τ
    rw [integral_const_mul, Real.circleAverage_def, intervalIntegral.integral_of_le hπ.le,
      smul_eq_mul, mul_left_comm, ← mul_assoc (2 * Real.pi), mul_inv_cancel₀ hπ.ne', one_mul]
  have hh (r : ℝ) : Integrable (G r) τ := (hj r).integral_prod_right
  have he' (r : ℝ) : (∫ θ, G r θ ∂τ) = 2 * Real.pi *
      ∫ x, K x * Real.circleAverage (fun z : ℂ => D x - D (x + z • d)) 0 r ∂μ := by
    unfold G
    rw [← integral_integral_swap (f := F r) (hj r), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (he r))
  constructor
  · refine ((hj h).integral_prod_left.const_mul (2 * Real.pi)⁻¹).congr ?_
    filter_upwards with x
    change (2 * Real.pi)⁻¹ * (∫ θ, F h x θ ∂τ) = K x * A x
    rw [he, inv_mul_cancel_left₀ hπ.ne']
  let c := h ^ 2 * ‖d‖ ^ 2 * ∫ x, D x ∂ρ
  have hp (θ : ℝ) : G h θ + G (-h) θ ≤ 2 * c := by
    have hz : circleMap 0 (-h) θ = -circleMap 0 h θ := by simp [circleMap]
    have b := native_quadratic_cutoff ρ y (circleMap 0 h θ • d) R D hR hi (ae_of_all _ hn)
    unfold G F
    rw [hz, neg_smul]
    refine b.trans_eq ?_
    rw [norm_smul, norm_circleMap_zero, mul_pow, sq_abs]
    unfold c
    ring
  have hb' : (∫ θ, G h θ + G (-h) θ ∂τ) ≤ ∫ _ : ℝ, 2 * c ∂τ :=
    integral_mono ((hh h).add (hh (-h))) (integrable_const _) hp
  have hmass : τ.real univ = 2 * Real.pi := by
    simp [τ, Real.volume_real_Ioc_of_le hπ.le]
  rw [integral_add (hh h) (hh (-h)), he', he', integral_const, smul_eq_mul, hmass] at hb'
  simp_rw [Real.circleAverage_neg_radius] at hb'
  change (∫ x, K x * A x ∂μ) ≤ c
  apply le_of_mul_le_mul_left _ hπ
  change 2 * Real.pi * (∫ x, K x * A x ∂μ) + 2 * Real.pi * (∫ x, K x * A x ∂μ) ≤
    2 * Real.pi * (2 * c) at hb'
  linarith only [hb']

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_circle_deficit))

end DifferentialGeometry.PDE.RicciFlow
end
