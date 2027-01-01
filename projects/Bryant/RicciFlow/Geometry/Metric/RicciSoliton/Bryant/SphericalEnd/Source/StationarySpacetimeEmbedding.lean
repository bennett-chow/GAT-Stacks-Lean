/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryVariance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationarySpacetimeProjection
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.MeasureTheory.WassersteinOne.WeakConvergence

/-! # The natural space-time topology of a stationary geometric presentation -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Function TopologicalSpace
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u v
variable {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : MetricFlow.{v} (Iio (0 : ℝ))}
    {e : SliceCoordinates X F} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
    {sm : (X → ℝ) → Prop} {L : ℝ → (X → ℝ) → X → ℝ}
variable (he : IsGeometricPresentation e d sm L)
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)

include he hcut in
/-- On a fixed earlier slice, the actual backward probabilities converge weakly under joint
variation of the spatial pole and its terminal time in the physical product. -/
theorem tendsto_stationary_past_rows (a : Iio (0 : ℝ)) (z : ℕ → X × Iio (0 : ℝ))
    (p : X × Iio (0 : ℝ)) (hz : Tendsto z atTop (𝓝 p)) (hp : a < p.2)
    (ha : ∀ i, a < (z i).2) :
    Tendsto (fun i => F.kernelProbability a (z i).2 (ha i).le (e _ (z i).1)) atTop
      (𝓝 (F.kernelProbability a p.2 hp.le (e _ p.1))) := by
  let rows := fun i => backwardProbabilityIn e (z i).2 (z i).1 ⟨a, ha i⟩
  let row := backwardProbabilityIn e p.2 p.1 ⟨a, hp⟩
  have hh : Tendsto rows atTop (𝓝 row) := by
    apply tendsto_probabilityMeasure_of_compact_cutoffs (test := fun φ => sm φ ∧ Continuous φ)
    · intro K U hK hU hKU
      obtain ⟨φ, hs, hc, hw⟩ := hcut K U hK hU hKU
      exact ⟨φ, ⟨hs, hc⟩, hc, hw⟩
    · intro φ hφ hs hn
      simp only [rows, row, integral_backwardProbabilityIn _ _ _ _ hφ.2]
      let b : Iio (0 : ℝ) := ⟨p.2 / 2, div_neg_of_neg_of_pos (mem_Iio.mp p.2.2) (by norm_num)⟩
      have hb : (p.2 : ℝ) < b := by dsimp [b]; linarith [mem_Iio.mp p.2.2]
      have hw := (he.solves a b (hp.trans hb) (fun _ h => h.2.trans_lt b.2) φ hφ.1 hs hn).1
      have hN : Icc (a : ℝ) (b : ℝ) ×ˢ (univ : Set X) ∈ 𝓝 ((p.2 : ℝ), p.1) :=
        prod_mem_nhds (Icc_mem_nhds hp hb) univ_mem
      have hg : Tendsto (fun i => (((z i).2 : ℝ), (z i).1)) atTop (𝓝 ((p.2 : ℝ), p.1)) :=
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).continuousAt
          |>.tendsto.comp hz
      exact (hw.continuousAt hN).tendsto.comp hg
  have push (t : Iio (0 : ℝ)) (x : X) (hat : a < t) :
      (backwardProbabilityIn e t x ⟨a, hat⟩).map (e a) =
        F.kernelProbability a t hat.le (e t x) := by
    apply Subtype.ext
    change ((F.kernel a t hat.le (e t x)).map (e a).symm).map (e a) = _
    rw [Measure.map_map (e a).continuous.measurable (e a).symm.continuous.measurable,
      (e a).self_comp_symm, Measure.map_id]
    rfl
  have hm := ((ProbabilityMeasure.continuous_map (e a).continuous).continuousAt
    (x := row)).tendsto.comp hh
  simpa only [Function.comp_def, rows, row, push] using hm

include he hcut in
/-- Joint continuity of the stationary coordinates as maps into the native space-time. -/
theorem continuous_stationary_spacetime_inclusion {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    Continuous (fun z : X × Iio (0 : ℝ) => (⟨z.2, e z.2 z.1⟩ : F.SpaceTime)) := by
  classical
  apply continuous_iff_seqContinuous.mpr
  intro z p hz
  apply F.tendsto_of_time_of_hasPastKernelLimit _ _ _
    (MetricFlow.isLeftAccumulationTime_of_isOpen isOpen_Iio p.2.2)
  · exact (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hz
  intro a ha ε hε
  let w := fun i => if a < (z i).2 then z i else p
  have ht := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hz
  have hevent : ∀ᶠ i in atTop, a < (z i).2 := ht.eventually (lt_mem_nhds ha)
  have hw : ∀ᶠ i in atTop, z i = w i := hevent.mono fun i hi => (ite_eq_left hi).symm
  have ha' (i : ℕ) : a < (w i).2 := by dsimp [w]; split <;> assumption
  have hh := tendsto_stationary_past_rows he hcut a w p (hz.congr' hw) ha ha'
  let C := (H : ℝ) * (-(a : ℝ))
  have hb (i : ℕ) := hF a (w i).2 (ha' i).le (e _ (w i).1) (e _ (w i).1)
  let μ := fun i => F.kernelProbability a (w i).2 (ha' i).le (e _ (w i).1)
  have hvar (i : ℕ) : metricVariance ((μ i).toMeasure) ((μ i).toMeasure) ≤
      ENNReal.ofReal C := by
    have hv := hb i
    simp only [edist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hv
    exact hv.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
      change (↑(w i).2 : ℝ) - a ≤ -(a : ℝ)
      linarith [mem_Iio.mp (w i).2.2]) H.coe_nonneg))
  have hcost := tendsto_wassersteinOnePrimal_of_tendsto_of_bounded_metricVariance hh
    (C := C.toNNReal) (Eventually.of_forall hvar)
  have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  filter_upwards [hw, hcost.eventually (gt_mem_nhds hε')] with i heq hi
  change ∃ h : a ≤ (z i).2, wassersteinOnePrimal
    (F.kernelProbability a (z i).2 h (e _ (z i).1)) _ < _
  rw [heq]
  exact ⟨(ha' i).le, hi⟩

/-- Physical product coordinates with the native metric-flow topology on their target. -/
def stationarySpacetimeHomeomorph {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hbound : ∀ φ, sm φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∃ C : ℝ≥0, ∀ (a t : Iio (0 : ℝ)), a < t → ∀ x,
        |kernelEvolutionIn e a φ t x - φ x| ≤ (C : ℝ) * ((t : ℝ) - a)) :
    (X × Iio (0 : ℝ)) ≃ₜ F.SpaceTime where
  toFun z := ⟨z.2, e z.2 z.1⟩
  invFun z := ((e z.time).symm z.point, z.time)
  left_inv z := Prod.ext ((e z.2).symm_apply_apply _) rfl
  right_inv z := by cases z; simp
  continuous_toFun := continuous_stationary_spacetime_inclusion he hcut hF
  continuous_invFun := by
    apply Continuous.prodMk _ (continuous_induced_rng.mpr F.continuous_time)
    apply continuous_stationary_spatial_projection e _ hbound
    intro x U hU hx
    obtain ⟨φ, hφ, hc, hK, hone, hs, h01⟩ := hcut {x} U isCompact_singleton hU
      (singleton_subset_iff.mpr hx)
    exact ⟨φ, hφ, hc, hK, hone (mem_singleton x), hs, h01⟩

end BryantBlueprint.SphericalEnd
