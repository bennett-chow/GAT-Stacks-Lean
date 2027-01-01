/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDeficitOverlap
import OriginalTraceChordSources

/-! # Logarithmic comparison from the chart metric -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- Both laws are dominated in the original coordinates. Only a
single affine circle inequality is needed on the square-root ball. -/
def nativeMetricOverlapContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (v : E → ℝ) (f : E → ℂ) (r K e : ℝ), 0 < r → r < 1 → 3 < K → K * r ≤ Real.sqrt r →
    let R := Real.sqrt r
    let s := (K - 1) * r / 2
    let P := Metric.ball (0 : E) (s - r)
    let S := {x : E | ‖x‖ < R ∧ f x ≠ 0}
    0 ≤ e → Measurable v → (∃ M : ℝ, ∀ x, ‖x‖ ≤ R → |v x| ≤ M) →
    UpperSemicontinuousOn v (Metric.closedBall 0 R) →
    (∀ (x d : E) (c : ℂ) (t : ℝ), 0 < t → ‖x + c • d‖ + t * ‖d‖ ≤ R →
      CircleIntegrable (fun w => v (x + w • d)) c t ∧
      v (x + c • d) ≤ Real.circleAverage (fun w => v (x + w • d)) c t) →
    (∀ x, ‖x‖ ≤ R → v x ≤ v 0 + e) →
    AnalyticOnNhd ℂ f (Metric.closedBall 0 R) → (∃ p ∈ P, f p ≠ 0) →
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {W : Type*} [TopologicalSpace W] [ChartedSpace V W] [IsManifold 𝓘(ℝ, V) ∞ W]
      [RegularSpace W] [PreconnectedSpace W] (h : SmoothRiemannianMetric 𝓘(ℝ, V) W)
      (F : E → W),
      let H := fun x d =>
        let Y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x d
        h.inner (F x) Y Y
      (∀ x ∈ S, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 F x ∧ ContDiffAt ℝ 2 v x ∧
        ∀ d : E, let Q := fderiv ℝ (fderiv ℝ v) x
                 H x d = (Q d d + Q (Complex.I • d) (Complex.I • d)) / 2) →
      let : PseudoMetricSpace W := h.toPseudoMetricSpace
      ∀ (z : Completion W) (u : E → ℝ), Measurable u →
        (∀ x ∈ S, u x = dist z (F x : Completion W)) →
        let J := (2 : ℝ) ^ Module.finrank ℝ E
        let m := ρ.real (Metric.ball (0 : E) s)
        ∀ (C : ℝ) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
          0 ≤ C → μ ≤ ENNReal.ofReal (C / m) • ρ.restrict P →
          ν ≤ ENNReal.ofReal (C / m) • ρ.restrict P →
          |(∫ x, v x ∂ν) - ∫ x, v x ∂μ| * (-Real.log r) ≤ C * J * (2 * Real.log K * e) ∧
          ((∫ x, u x ∂ν) - ∫ x, u x ∂μ) ^ 2 * (-Real.log r) ≤
            8 * (Module.finrank ℝ E : ℝ) * C ^ 2 * J ^ 2 * (2 * Real.log K * e)

open Metric

private theorem shifted_deficit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ] (v : E → ℝ) (r K e : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hK : 3 < K) (hR : K * r ≤ Real.sqrt r)
    (he : 0 ≤ e) (hv : Measurable v) (hb : ∃ M : ℝ, ∀ x, ‖x‖ ≤ Real.sqrt r → |v x| ≤ M)
    (hsc : UpperSemicontinuousOn v (closedBall 0 (Real.sqrt r)))
    (hc : ∀ (x d : E) (c : ℂ) (t : ℝ), 0 < t → ‖x + c • d‖ + t * ‖d‖ ≤ Real.sqrt r →
      CircleIntegrable (fun w => v (x + w • d)) c t ∧
      v (x + c • d) ≤ Real.circleAverage (fun w => v (x + w • d)) c t)
    (ho : ∀ x, ‖x‖ ≤ Real.sqrt r → v x ≤ v 0 + e) :
    ∃ (y : E) (A : ℝ), ‖y‖ ≤ r ∧
      let U := Metric.ball y (2 * ((K - 1) * r / 2))
      (∀ x ∈ U, v x ≤ A) ∧
      (∫ x in U, |v x - A| ∂ρ) * (-Real.log r) ≤ ρ.real U * (2 * Real.log K * e) := by
  have hm (d : E) (hd : ‖d‖ = 1) (z : ℂ) (_ : r < ‖z‖) (hz : ‖z‖ < Real.sqrt r) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), CircleIntegrable (fun w => v (w • d)) z t ∧
        v (z • d) ≤ Real.circleAverage (fun w => v (w • d)) z t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hz))]
      with t ht ht'
    change t < Real.sqrt r - ‖z‖ at ht'
    simpa only [zero_add] using hc 0 d z t ht (by
      rw [zero_add, norm_smul, hd, mul_one, mul_one]
      linarith only [ht'])
  have hu (y : E) (hy : ‖y‖ ≤ r) (x : E) (hx : x ∈ Metric.ball y ((K - 1) * r)) :
      v y ≤ Real.circleAverage (fun w : ℂ => v (y + w • (x - y))) 0 1 := by
    rw [mem_ball, dist_eq_norm] at hx
    simpa only [zero_smul, add_zero] using (hc y (x - y) 0 1 zero_lt_one (by
      rw [zero_smul, add_zero, one_mul]
      linarith only [hy, hx, hR])).2
  obtain ⟨y, hy, _, ha, hd⟩ :=
    native_chart_deficit ρ v r K e hr hr1 (by linarith) hR he hv hb hsc hm hu ho
  refine ⟨y, v y + 2 * Real.log K * e / (-Real.log r), hy, ?_⟩
  simp only [show 2 * ((K - 1) * r / 2) = (K - 1) * r by ring]
  exact ⟨ha, hd⟩

/-- Move the center using only the scalar potential. Both
measures stay on the original support. -/
theorem native_metric_overlap : nativeMetricOverlapContract := by
  intro E _ _ _ _ _ ρ _ v f r K e hr hr1 hK hR R s P S he hv hb hsc hc ho hf hw
    V _ _ W _ _ _ _ _ h F H hF _ z u hu hz J m C μ ν _ _ hC hμ hν
  obtain ⟨y, A, hy, hA, hd⟩ := shifted_deficit ρ v r K e hr hr1 hK hR he hv hb hsc hc ho
  let B := Metric.ball y s
  let U := Metric.ball y (2 * s)
  let σ := ρ.restrict B
  let τ := ρ.restrict U
  have hs : 0 < s := half_pos (mul_pos (by linarith) hr)
  have hsR : r + 2 * s ≤ R := by unfold s R; linarith only [hR]
  have hU (x : E) (hx : x ∈ U) : ‖x‖ < R := by
    have hxy : ‖x - y‖ < 2 * s := by simpa only [dist_eq_norm] using mem_ball.mp hx
    linarith only [hy, hxy, norm_sub_norm_le x y, hsR]
  have hB : B ⊆ U := ball_subset_ball (by linarith)
  have hP : P ⊆ B := by
    intro p hp
    have hh := mem_ball_zero_iff.mp hp
    rw [show B = Metric.ball y s from rfl, mem_ball, dist_eq_norm]
    linarith only [hy, hh, norm_sub_le p y]
  have hfa : AnalyticOnNhd ℂ f (closedBall y s) := by
    apply hf.mono
    intro x hx
    have hxy := mem_closedBall.mp hx
    rw [dist_eq_norm] at hxy
    rw [mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ R
    linarith only [hy, hxy, norm_sub_norm_le x y, hsR, hs]
  have hwa : ∃ p ∈ B, f p ≠ 0 := by
    obtain ⟨p, hp, hfp⟩ := hw
    exact ⟨p, hP hp, hfp⟩
  have hS : {x | x ∈ B ∧ f x ≠ 0} ⊆ S :=
    fun x hx => ⟨hU x (hB hx.1), hx.2⟩
  obtain ⟨M, hM⟩ := hb
  have hbd : ∃ b : ℝ, ∀ x ∈ U, 0 ≤ A - v x ∧ A - v x ≤ b := by
    refine ⟨A + M, fun x hx => ⟨sub_nonneg.mpr (hA x hx), ?_⟩⟩
    linarith only [(abs_le.mp (hM x (hU x hx).le)).1]
  have hm (d : E) (hd' : ‖d‖ = 1) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball y (3 * s / 2),
        0 ≤ Real.circleAverage (fun w : ℂ => v (x + w • d) - v x) 0 t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hs))] with t ht ht' x hx
    change t < s / 2 at ht'
    rw [mem_ball, dist_eq_norm] at hx
    obtain ⟨hi, hl⟩ := hc x d 0 t ht (by
      rw [zero_smul, add_zero, hd', mul_one]
      linarith only [hy, hx, ht', norm_sub_norm_le x y, hsR])
    rw [Real.circleAverage_fun_sub hi (circleIntegrable_const _ _ _),
      Real.circleAverage_const, sub_nonneg]
    simpa only [zero_smul, add_zero] using hl
  obtain ⟨hui, hi, hp, _⟩ := native_potential_smoothing ρ y s A f v hs hv hfa hwa hbd hm
    h F (fun x hx => hF x (hS hx)) z u hu (fun x hx => hz x (hS hx))
  have hτ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hae : ∀ᵐ x ∂τ, x ∈ U := ae_restrict_mem isOpen_ball.measurableSet
  have hvi : Integrable v τ := Integrable.of_bound hv.aestronglyMeasurable M
    (hae.mono fun x hx => (Real.norm_eq_abs _).trans_le (hM x (hU x hx).le))
  have hdom : ENNReal.ofReal (C / m) • ρ.restrict P ≤ ENNReal.ofReal (C / m) • σ := by
    intro X
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_right (Measure.restrict_mono hP le_rfl X) _
  have hm' : 0 < m :=
    ENNReal.toReal_pos (measure_ball_pos ρ 0 hs).ne' measure_ball_ne_top
  have hvol : ρ.real U = J * m := by
    unfold U
    rw [measureReal_def, Measure.addHaar_ball_mul_of_pos ρ y zero_lt_two s,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  refine native_deficit_overlap σ τ μ ν m C J (Module.finrank ℝ E) (-Real.log r)
    (2 * Real.log K * e) A u v hm' hC (by unfold J; positivity) (by positivity)
    (neg_nonneg.mpr (Real.log_neg hr hr1).le) (Measure.restrict_mono hB le_rfl)
    (hμ.trans hdom) (hν.trans hdom) hui hvi (hae.mono hA) hi ?_ ?_
  · unfold m
    rw [← Measure.addHaar_real_ball_center ρ y s]
    exact hp
  · rw [← hvol]
    exact hd

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_overlap))

end DifferentialGeometry.PDE.RicciFlow
end
