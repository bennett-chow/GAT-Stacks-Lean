/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointshift

/-! # The initial trace under a bounded affine change of gauge -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- A finite auxiliary test measure can be used in the initial trace alone.
It has full support and retains the same representative and lower bound. -/
def nativeDiscPointTrace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (f : ℝ → X → ℝ) (u : X → ℝ) (K : ℝ) : Prop :=
  ∃ ν : Measure X, IsFiniteMeasure ν ∧ Measure.IsOpenPosMeasure ν ∧
    (∀ᵐ x ∂ν, -K ≤ u x) ∧ (∀ t, eLpNorm (f t - u) 1 ν ≤ eLpNorm (f t - u) 1 μ) ∧
    ∀ a b : X → ℝ, Continuous b → (∃ B : ℝ, ∀ x, |b x| ≤ B) →
      Tendsto (fun t => eLpNorm ((fun x => f t x - a x - t * b x) - (u - a)) 1 ν)
        (𝓝[>] 0) (𝓝 0)

/-- No total mass bound for the original test measure is needed. The new test
measure is chosen before the smooth affine changes of reference are specified. -/
def nativeDiscMarkingPointtraceContract : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] (μ : Measure X)
    [Measure.IsOpenPosMeasure μ] (f : ℝ → X → ℝ) (u : X → ℝ) (K : ℝ),
    (∀ t, Continuous (f t)) → (∀ᵐ x ∂μ, -K ≤ u x) →
    Tendsto (fun t => eLpNorm (f t - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
    nativeDiscPointTrace μ f u K

open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

private lemma locally_fixed (μ : Measure X) (U : Set X) (ho : IsOpen U)
    (hi : ∀ V : Set X, V ⊆ U → IsOpen V → V.Nonempty → μ V = ⊤)
    (g : X → ℝ) (hg : Continuous g) (hm : eLpNorm g 1 μ < ⊤) :
    ∀ x ∈ U, g x = 0 := by
  intro x hx
  by_contra hn
  let ε := ‖g x‖ₑ / 2
  have hp : 0 < ‖g x‖ₑ := enorm_pos.mpr hn
  have hε : 0 < ε := ENNReal.div_pos hp.ne' (by simp)
  have hl : ε < ‖g x‖ₑ := ENNReal.half_lt_self hp.ne' (by simp)
  let V := U ∩ {y | ε < ‖g y‖ₑ}
  have hv : μ V = ⊤ := hi V inter_subset_left
    (ho.inter (isOpen_lt continuous_const hg.enorm)) ⟨x, hx, hl⟩
  have he : ε * μ {y | ε ≤ ‖g y‖ₑ} ≤ eLpNorm g 1 μ := by
    simpa using mul_meas_ge_le_pow_eLpNorm μ (f := g) (p := 1) one_ne_zero ENNReal.one_ne_top ε
  have hf : ε * μ V < ⊤ :=
    lt_of_le_of_lt (mul_le_mul_right (measure_mono fun y h => (show ε < ‖g y‖ₑ from h.2).le) ε)
      (he.trans_lt hm)
  rw [hv, ENNReal.mul_top hε.ne'] at hf
  exact lt_irrefl _ hf

private lemma trace_on_open [T2Space X] [BorelSpace X] (μ : Measure X)
    [Measure.IsOpenPosMeasure μ] (f : ℝ → X → ℝ) (u : X → ℝ) (K : ℝ)
    (hf : ∀ t, Continuous (f t)) (hu : ∀ᵐ x ∂μ, -K ≤ u x)
    (ht : Tendsto (fun t => eLpNorm (f t - u) 1 μ) (𝓝[>] 0) (𝓝 0))
    (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ ν : Measure X, ν univ ≠ ⊤ ∧ 0 < ν U ∧ (∀ᵐ x ∂ν, -K ≤ u x) ∧
      ∀ t, eLpNorm (f t - u) 1 ν ≤ eLpNorm (f t - u) 1 μ := by
  by_cases he : ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ μ V ≠ ⊤
  · obtain ⟨V, hV, hv, hn, hfin⟩ := he
    refine ⟨μ.restrict V, by simpa, ?_, ae_restrict_of_ae hu,
      fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self⟩
    rw [Measure.restrict_apply ho.measurableSet, inter_eq_self_of_subset_right hV]
    exact hv.measure_pos μ hn
  push Not at he
  obtain ⟨σ, hσ, ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht).exists_seq_tendsto_ae'
  obtain ⟨x, hx, hk, hl⟩ := (Measure.dense_of_ae (hu.and ha)).inter_open_nonempty U ho hne
  refine ⟨Measure.dirac x, measure_ne_top _ _, ?_, ?_, ?_⟩
  · simp [Measure.dirac_apply' _ ho.measurableSet, hx]
  · simpa using hk
  intro t
  by_cases h : eLpNorm (f t - u) 1 μ = ⊤
  · rw [h]
    exact le_top
  have hc : (fun i => f (σ i) x) =ᶠ[atTop] fun _ => f t x := by
    filter_upwards [(ht.comp hσ).eventually (eventually_lt_nhds ENNReal.zero_lt_top)]
      with i hi
    have hm : eLpNorm (f (σ i) - f t) 1 μ < ⊤ := by
      rw [← sub_sub_sub_cancel_right (f (σ i)) (f t) u]
      exact (eLpNorm_sub_le le_rfl).trans_lt (ENNReal.add_lt_top.mpr ⟨hi, lt_top_iff_ne_top.mpr h⟩)
    exact sub_eq_zero.mp (locally_fixed μ U ho he _ ((hf _).sub (hf _)) hm x hx)
  have htx := tendsto_nhds_unique (hl.congr' hc) tendsto_const_nhds
  rw [eLpNorm_dirac _ _ one_ne_zero, Pi.sub_apply, ← htx, sub_self, enorm_zero]
  exact bot_le

omit [TopologicalSpace X] in
private lemma trace_combination {ι : Type*} [Countable ι] (ν : ι → Measure X)
    (w : ι → ℝ≥0∞) (hw : ∑' i, w i ≤ 1) (g : X → ℝ) (C : ℝ≥0∞)
    (h : ∀ i, eLpNorm g 1 (ν i) ≤ C) :
    eLpNorm g 1 (Measure.sum fun i => w i • ν i) ≤ C := by
  by_cases hC : C = ⊤
  · exact le_top.trans_eq hC.symm
  have hm : AEStronglyMeasurable g (Measure.sum fun i => w i • ν i) := by
    apply aestronglyMeasurable_sum_measure_iff.mpr
    intro i
    exact (aestronglyMeasurable_of_eLpNorm_ne_top
      (lt_of_le_of_lt (h i) (lt_top_iff_ne_top.mpr hC)).ne).smul_measure _
  rw [eLpNorm_one_eq_lintegral_enorm hm, lintegral_sum_measure]
  refine le_trans (b := ∑' i, w i * C) (ENNReal.tsum_le_tsum fun i => ?_) ?_
  · refine (lintegral_enorm_le_eLpNorm_one (f := g)).trans ?_
    rw [eLpNorm_one_smul_measure]
    exact mul_le_mul_right (h i) _
  · rw [ENNReal.tsum_mul_right]
    exact mul_le_of_le_one_left' hw

open TopologicalSpace

private lemma trace_finite [SecondCountableTopology X] [T2Space X] [BorelSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] (f : ℝ → X → ℝ) (u : X → ℝ) (K : ℝ)
    (hf : ∀ t, Continuous (f t)) (hu : ∀ᵐ x ∂μ, -K ≤ u x)
    (ht : Tendsto (fun t => eLpNorm (f t - u) 1 μ) (𝓝[>] 0) (𝓝 0)) :
    ∃ ν : Measure X, IsFiniteMeasure ν ∧ Measure.IsOpenPosMeasure ν ∧
      (∀ᵐ x ∂ν, -K ≤ u x) ∧ (∀ t, eLpNorm (f t - u) 1 ν ≤ eLpNorm (f t - u) 1 μ) := by
  let ι := ↥(countableBasis X)
  let : Countable ι := (countable_countableBasis X).to_subtype
  choose ν hν hp hk hle using fun i : ι =>
    trace_on_open μ f u K hf hu ht i.val (isOpen_of_mem_countableBasis i.property)
      (nonempty_of_mem_countableBasis i.property)
  obtain ⟨w, hw, hs⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (show (1 : ℝ≥0∞) ≠ 0 from one_ne_zero) (fun i => ν i univ + 1)
      (fun i => ENNReal.add_ne_top.mpr ⟨hν i, ENNReal.one_ne_top⟩)
  let c := fun i => (w i : ℝ≥0∞)
  let ρ := fun i => c i • ν i
  have hc : ∑' i, c i ≤ 1 := by
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hs.le
    exact le_mul_of_one_le_left' (le_add_self)
  refine ⟨Measure.sum ρ, ⟨?_⟩, ⟨?_⟩, Measure.ae_sum_iff.mpr (fun i =>
    Measure.ae_smul_measure (hk i) (c i)), fun t =>
      trace_combination ν c hc _ _ (fun i => hle i t)⟩
  · rw [Measure.sum_apply_of_countable]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) (hs.trans ENNReal.one_lt_top)
    change c i * ν i univ ≤ (ν i univ + 1) * c i
    rw [mul_comm]
    exact mul_le_mul_left (le_self_add) _
  · rintro U ho ⟨x, hx⟩
    obtain ⟨V, hv, hxv, hsub⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx ho
    let i : ι := ⟨V, hv⟩
    have hvp : 0 < ρ i V := ENNReal.mul_pos (ENNReal.coe_pos.mpr (hw i)).ne' (hp i).ne'
    exact (hvp.trans_le ((measure_mono hsub).trans (Measure.le_sum ρ i U))).ne'

/-- Choose finite restrictions on basis opens wherever possible. On the remaining
opens every continuous difference of finite L¹ norm vanishes. There a single good
point for a subsequence controls every clock. Sum before making the affine change. -/
theorem native_disc_marking_pointtrace : nativeDiscMarkingPointtraceContract := by
  intro X _ _ _ _ _ μ _ f u K hf hu ht
  obtain ⟨ν, hν, hp, hk, hle⟩ := trace_finite μ f u K hf hu ht
  refine ⟨ν, hν, hp, hk, hle, ?_⟩
  rintro a b hc ⟨B, hB⟩
  have hb : MemLp b 1 ν :=
    MemLp.of_bound hc.aestronglyMeasurable B (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hB x)
  have hn : Tendsto (fun t : ℝ => ‖t‖ₑ * eLpNorm b 1 ν) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).enorm
       (Or.inr hb.eLpNorm_ne_top)
  have hsum := ht.add hn
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) ?_
  intro t
  have he : (fun x => f t x - a x - t * b x) - (u - a) = (f t - u) - t • b := by
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  dsimp only
  rw [he]
  exact (eLpNorm_sub_le le_rfl).trans (add_le_add (hle t) (eLpNorm_const_smul t b 1 ν).le)

end DifferentialGeometry.PDE.RicciFlow
end
