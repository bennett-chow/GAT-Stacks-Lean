/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingGluing
import RicciFlow.MeasureTheory.Measure.CouplingMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
/-! # One actual common-marginal coupling before all cost tests -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace MeasureTheory.Measure
universe u v w

/-- Construct ONE actual coupling of the first marginals before ALL measurable
nonnegative cost tests. It satisfies the ordinary triangle-integral bound and
the common-second-coordinate restricted triangle bound for every measurable
restriction set. Only the second first-marginal carrier needs to be standard Borel. -/
theorem exists_isCoupling_with_common_second_integral_bounds
    {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Y]
    (μ : Measure X) (ν : Measure Y) (σ : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {q : Measure (X × Z)} {p : Measure (Y × Z)}
    (hq : q.IsCoupling μ σ) (hp : p.IsCoupling ν σ) :
    ∃ r : Measure (X × Y), r.IsCoupling μ ν ∧
      ∀ (a : X × Z → ℝ≥0∞) (b : Y × Z → ℝ≥0∞) (c : X × Y → ℝ≥0∞),
        Measurable a → Measurable b → Measurable c →
        ((∀ x y z, c (x, y) ≤ a (x, z) + b (y, z)) →
          (∫⁻ z, c z ∂r) ≤ (∫⁻ z, a z ∂q) + ∫⁻ z, b z ∂p) ∧
        (∀ (K : Set Z), MeasurableSet K →
          (∀ x y z, a (x, z) ≤ c (x, y) + b (y, z)) →
          (∫⁻ z, (Prod.snd ⁻¹' K).indicator a z ∂q) ≤
            (∫⁻ z, c z ∂r) + ∫⁻ z, (Prod.snd ⁻¹' K).indicator b z ∂p) := by
  classical
  obtain ⟨Q, hQ, hfirst, hlast, houter⟩ := exists_joint_of_isCoupling μ σ ν hq hp.swap
  have hsecond : Q.map (fun z => (z.2, z.1.2)) = p := by
    have h := congrArg (fun m => m.map Prod.swap) hlast
    rw [Measure.map_map measurable_swap (measurable_fst.snd.prodMk measurable_snd),
      Measure.map_map measurable_swap measurable_swap] at h
    exact h.trans Measure.map_id
  let r : Measure (X × Y) := Q.map (fun z => (z.1.1, z.2))
  have hf (a : X × Z → ℝ≥0∞) (ha : Measurable a) :
      (∫⁻ z, a z.1 ∂Q) = ∫⁻ z, a z ∂q :=
    (lintegral_map (μ := Q) ha measurable_fst).symm.trans
      (congrArg (fun m => ∫⁻ z, a z ∂m) hfirst)
  have hs (b : Y × Z → ℝ≥0∞) (hb : Measurable b) :
      (∫⁻ z, b (z.2, z.1.2) ∂Q) = ∫⁻ z, b z ∂p :=
    (lintegral_map (μ := Q) hb (measurable_snd.prodMk measurable_fst.snd)).symm.trans
      (congrArg (fun m => ∫⁻ z, b z ∂m) hsecond)
  have ho (c : X × Y → ℝ≥0∞) (hc : Measurable c) :
      (∫⁻ z, c (z.1.1, z.2) ∂Q) = ∫⁻ z, c z ∂r :=
    (lintegral_map (μ := Q) hc (measurable_fst.fst.prodMk measurable_snd)).symm
  refine ⟨r, houter, fun a b c ha hb hc => ⟨?_, ?_⟩⟩
  · intro htri
    calc
      _ = ∫⁻ z, c (z.1.1, z.2) ∂Q := (ho c hc).symm
      _ ≤ ∫⁻ z, a z.1 + b (z.2, z.1.2) ∂Q :=
        lintegral_mono fun z => htri z.1.1 z.2 z.1.2
      _ = (∫⁻ z, a z.1 ∂Q) + ∫⁻ z, b (z.2, z.1.2) ∂Q :=
        lintegral_add_left (ha.comp measurable_fst) _
      _ = _ := congrArg₂ (· + ·) (hf a ha) (hs b hb)
  · intro K hK htri
    let aK (z : X × Z) : ℝ≥0∞ := (Prod.snd ⁻¹' K).indicator a z
    let bK (z : Y × Z) : ℝ≥0∞ := (Prod.snd ⁻¹' K).indicator b z
    have haK : Measurable aK := ha.indicator (measurable_snd hK)
    have hbK : Measurable bK := hb.indicator (measurable_snd hK)
    calc
      _ = ∫⁻ z, aK z.1 ∂Q := (hf aK haK).symm
      _ ≤ ∫⁻ z, c (z.1.1, z.2) + bK (z.2, z.1.2) ∂Q := by
        apply lintegral_mono
        intro z
        by_cases hz : z.1.2 ∈ K
        · simpa only [aK, bK, Set.indicator, mem_preimage, ite_eq_left hz] using
            htri z.1.1 z.2 z.1.2
        · simp only [aK, bK, Set.indicator, mem_preimage, ite_eq_right hz, zero_le]
      _ = (∫⁻ z, c (z.1.1, z.2) ∂Q) + ∫⁻ z, bK (z.2, z.1.2) ∂Q :=
        lintegral_add_left (hc.comp (measurable_fst.fst.prodMk measurable_snd)) _
      _ = _ := congrArg₂ (· + ·) (ho c hc) (hs bK hbK)
end MeasureTheory.Measure
