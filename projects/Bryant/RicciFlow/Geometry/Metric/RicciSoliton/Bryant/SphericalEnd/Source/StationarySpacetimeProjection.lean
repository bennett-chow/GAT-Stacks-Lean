/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat
import RicciFlow.Bamler.MetricFlow.KernelTopology

/-! # Recovering stationary spatial coordinates from the natural metric-flow topology -/
noncomputable section
open Set Filter MeasureTheory Bamler Function
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u v
variable {X : Type u} [TopologicalSpace X] {F : MetricFlow.{v} (Iio (0 : ℝ))}
variable (e : SliceCoordinates X F)

/-- A compact-test heat average varies continuously in the native space-time topology,
without first knowing that the terminal spatial coordinates vary continuously. -/
theorem continuousOn_stationary_test_average (a : Iio (0 : ℝ)) (φ : X → ℝ)
    (hc : Continuous φ) (hB : ∀ x, ‖φ x‖ ≤ 1) :
    ContinuousOn (fun z : F.SpaceTime => kernelEvolutionIn e a φ z.time
      ((e z.time).symm z.point)) {z | a < z.time} := by
  let ψ := BoundedContinuousFunction.ofNormedAddCommGroup (φ ∘ (e a).symm)
    (hc.comp (e a).symm.continuous) 1 (fun y => hB _)
  have hh := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).comp
    (F.continuous_pastKernelProbability a)
  rw [continuousOn_iff_continuous_domRestrict]
  apply hh.congr
  intro z
  simp only [domRestrict_apply, kernelEvolutionIn, Homeomorph.apply_symm_apply]
  rw [dite_eq_left (show (z.val.time : ℝ) ∈ Iio 0 ∧ (a : ℝ) ≤ z.val.time from
    ⟨z.val.time.2, z.2.le⟩)]
  rfl

/-- Uniform short-time control of smooth spatial cutoffs recovers the physical spatial point
continuously, even for a noncompact source and varying terminal times. -/
theorem continuous_stationary_spatial_projection {sm : (X → ℝ) → Prop}
    (hcut : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧ φ x = 1 ∧
        support φ ⊆ U ∧ ∀ y, φ y ∈ Icc 0 1)
    (hbound : ∀ φ, sm φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∃ C : ℝ≥0, ∀ (a t : Iio (0 : ℝ)), a < t → ∀ x,
        |kernelEvolutionIn e a φ t x - φ x| ≤ (C : ℝ) * ((t : ℝ) - a)) :
    Continuous (fun z : F.SpaceTime => (e z.time).symm z.point) := by
  apply continuous_iff_continuousAt.mpr
  intro z V hV
  obtain ⟨U, hUV, hU, hzU⟩ := mem_nhds_iff.mp hV
  let x := (e z.time).symm z.point
  obtain ⟨φ, hsm, hc, hK, hφ, hsup, h01⟩ := hcut x U hU hzU
  obtain ⟨C, hC⟩ := hbound φ hsm hK (fun y => (h01 y).1)
  let δ := 1 / (8 * ((C : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcδ : (C : ℝ) * δ < 1 / 8 := by
    dsimp [δ]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 8)]
    linarith
  let a : Iio (0 : ℝ) := ⟨(z.time : ℝ) - δ, (sub_lt_self _ hδ).trans z.time.2⟩
  have ha : a < z.time := sub_lt_self _ hδ
  let v := fun p : F.SpaceTime => kernelEvolutionIn e a φ p.time ((e p.time).symm p.point)
  have hv := (continuousOn_stationary_test_average e a φ hc (fun y => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h01 y).1] using (h01 y).2)).continuousAt
    ((isOpen_Ioi.preimage F.continuous_time).mem_nhds ha)
  have hza : (z.time : ℝ) - a = δ := by dsimp [a]; ring
  have he := abs_le.mp (hC a z.time ha x)
  rw [hza, hφ] at he
  have hpos : 3 / 4 < v z := by change 3 / 4 < kernelEvolutionIn e a φ z.time x; linarith
  have hnear : ∀ᶠ p in 𝓝 z, (p.time : ℝ) < z.time + δ :=
    (F.continuous_time.continuousAt (x := z)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))
  change ∀ᶠ p in 𝓝 z, (e p.time).symm p.point ∈ V
  filter_upwards [hv.eventually (lt_mem_nhds hpos), hnear,
    (isOpen_Ioi.preimage F.continuous_time).mem_nhds ha] with p hp ht hat
  apply hUV
  apply hsup
  apply mem_support.mpr
  intro hzero
  have he' := (abs_le.mp (hC a p.time hat ((e p.time).symm p.point))).2
  rw [hzero, sub_zero] at he'
  have ht' : (p.time : ℝ) - a ≤ 2 * δ := by change _ - ((z.time : ℝ) - δ) ≤ _; linarith
  have hm := mul_le_mul_of_nonneg_left ht' C.coe_nonneg
  change 3 / 4 < kernelEvolutionIn e a φ p.time ((e p.time).symm p.point) at hp
  linarith

end BryantBlueprint.SphericalEnd
