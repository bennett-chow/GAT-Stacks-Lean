/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedScaledSpatialTubeCutoff

/-! # Vanishing integral cost of the first two derivatives of singular-tube cutoffs -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy
local notation "V" => EuclideanSpace ℝ (Fin 4)

private theorem zero_cutoff_jets_outside_larger_tube {u : V → ℝ} {S : Set V}
    {r : ℝ} (hr : 0 < r) (away : ∀ x ∉ thickening (3 * r) S, u x = 0) {x : V}
    (hx : x ∉ thickening (4 * r) S) :
    u x = 0 ∧ fderiv ℝ u x = 0 ∧ fderiv ℝ (fderiv ℝ u) x = 0 := by
  have near : u =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    apply away
    intro hit
    obtain ⟨z,hz,d⟩ := mem_thickening_iff.mp hit
    apply hx
    exact mem_thickening_iff.mpr ⟨z,hz,(dist_triangle _ y _).trans_lt
      (by linarith [mem_ball.mp hy,dist_comm x y])⟩
  exact ⟨near.eq_of_nhds,by simpa using near.fderiv_eq (𝕜 := ℝ),
    by simpa using (near.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)⟩

/-- A cubic tube estimate supplies smooth cutoffs equal to one near the deleted set.
Their values and their first and second spatial directional derivatives tend to zero
together in L¹. The norms being integrated are integrable at every sufficiently late index. -/
theorem exists_cutoffs_with_vanishing_spatial_jet_cost (S : Set V) {A R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ A * r ^ 3)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (shrinks : Tendsto r atTop (𝓝 0)) :
    ∃ u : ℕ → V → ℝ, (∀ i, ContDiff ℝ ∞ (u i)) ∧ (∀ i x, u i x ∈ Icc 0 1) ∧
      (∀ i x, x ∈ thickening (r i) S → u i x = 1) ∧
      (∀ i x, x ∉ thickening (3 * r i) S → u i x = 0) ∧ ∀ v w : V,
      let cost i x := ‖u i x‖ + ‖fderiv ℝ (u i) x v‖ + ‖fderiv ℝ (fderiv ℝ (u i)) x v w‖
      (∀ᶠ i in atTop, Integrable (cost i)) ∧
        Tendsto (fun i => ∫ x, cost i x) atTop (𝓝 0) := by
  obtain ⟨G,H,cutoff⟩ := exists_smooth_scaled_tube_cutoffs
  choose u sm range inside outside grad hess using fun i => cutoff S (r i) (hr i)
  refine ⟨u,sm,range,inside,outside,?_⟩
  intro v w cost
  let c i := 1 + (r i)⁻¹ * G v + (r i)⁻¹ ^ 2 * H v w
  have nonneg i x : 0 ≤ cost i x :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have bound i x : cost i x ≤ c i :=
    add_le_add (add_le_add (by rw [Real.norm_of_nonneg (range i x).1]; exact (range i x).2)
      (grad i x v)) (hess i x v w)
  have cpos i : 0 ≤ c i := (nonneg i 0).trans (bound i 0)
  have zero i x (hx : x ∉ thickening (4 * r i) S) : cost i x = 0 := by
    obtain ⟨z,d,dd⟩ := zero_cutoff_jets_outside_larger_tube (hr i) (outside i) hx
    simp [cost,z,d,dd]
  have cc (i : ℕ) : Continuous (cost i) := by
    exact ((sm i).continuous.norm.add
      (((sm i).continuous_fderiv (by simp)).clm_apply continuous_const).norm).add
      (((((sm i).fderiv_right (m := 1) (by simp)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const).clm_apply continuous_const).norm
  have tends4 : Tendsto (fun i => 4 * r i) atTop (𝓝 0) := by
    simpa using shrinks.const_mul 4
  have late := tends4.eventually (gt_mem_nhds hR)
  constructor
  · filter_upwards [late] with i small
    let T := thickening (4 * r i) S
    have finite := (tube _ (mul_pos (by norm_num) (hr i)) small).1
    have integrable : Integrable (T.indicator (fun _ => c i)) :=
      (integrableOn_const finite.ne).integrable_indicator isOpen_thickening.measurableSet
    apply integrable.mono' (cc i).aestronglyMeasurable
    filter_upwards with x
    by_cases hit : x ∈ T
    · simpa only [indicator_of_mem hit,Real.norm_of_nonneg (nonneg i x)] using bound i x
    · simp [indicator_of_notMem hit,zero i x hit]
  · have tends : Tendsto (fun i => 64 * A * ((r i)^3 + G v * (r i)^2 + H v w * r i))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (((shrinks.pow 3).add (tendsto_const_nhds.mul (shrinks.pow 2))).add
          (tendsto_const_nhds.mul shrinks)) :
        Tendsto _ atTop (𝓝 (64 * A * (0^3 + G v * 0^2 + H v w * 0))))
    apply squeeze_zero' (Eventually.of_forall fun i => integral_nonneg (nonneg i)) _ tends
    filter_upwards [late] with i small
    obtain ⟨finite,vol⟩ := tube _ (mul_pos (by norm_num) (hr i)) small
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (zero i)]
    calc
      _ ≤ ‖∫ x in thickening (4 * r i) S, cost i x‖ := Real.le_norm_self _
      _ ≤ c i * volume.real (thickening (4 * r i) S) :=
        norm_setIntegral_le_of_norm_le_const finite fun x _ => by
          rw [Real.norm_of_nonneg (nonneg i x)]
          exact bound i x
      _ ≤ c i * (A*(4 * r i)^3) := mul_le_mul_of_nonneg_left vol (cpos i)
      _ = _ := by dsimp [c]; field_simp [(hr i).ne']; ring

end RicciFlow.VolumeDichotomy
