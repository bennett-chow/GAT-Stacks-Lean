/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

/-!
# Sequential compactness of finite measures with compact support

Bounded masses and a common compact support give a genuinely convergent subsequence
in the usual weak topology. The argument normalizes measures, extracts a subsequence
of mass/probability pairs, and rescales; zero mass is included.
-/
open Filter Set Topology TopologicalSpace
open scoped NNReal
noncomputable section
namespace MeasureTheory.FiniteMeasure
variable {E : Type*} [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a compact metrizable space, a mass-bounded sequence of finite measures has a
weakly convergent subsequence. No positive lower bound on mass is needed. -/
theorem exists_subsequence_tendsto_of_compactSpace [CompactSpace E]
    (μs : ℕ → FiniteMeasure E) (C : ℝ≥0) (hC : ∀ i, (μs i).mass ≤ C) :
    ∃ μ : FiniteMeasure E, μ.mass ≤ C ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (μs ∘ s) atTop (𝓝 μ) := by
  classical
  cases isEmpty_or_nonempty E with
  | inl he =>
    have hz : ∀ i, μs i = 0 := by
      intro i
      apply toMeasure_injective
      exact Subsingleton.elim _ _
    refine ⟨0, by simp, id, strictMono_id, ?_⟩
    simpa only [Function.comp_def, hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : FiniteMeasure E)) atTop (𝓝 0))
  | inr he =>
    let z : ℕ → Icc (0 : ℝ≥0) C × ProbabilityMeasure E := fun i =>
      (⟨(μs i).mass, bot_le, hC i⟩, (μs i).normalize)
    obtain ⟨a, s, hs, hlim⟩ := SeqCompactSpace.tendsto_subseq z
    have hm : Tendsto (fun i => (μs (s i)).mass) atTop (𝓝 (a.1 : ℝ≥0)) :=
      by
        simpa only [z, Function.comp_def] using!
          (continuous_subtype_val.tendsto a.1).comp ((continuous_fst.tendsto a).comp hlim)
    have hp : Tendsto (fun i => (μs (s i)).normalize.toFiniteMeasure) atTop
        (𝓝 a.2.toFiniteMeasure) := ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _
          |>.comp ((continuous_snd.tendsto a).comp hlim)
    have hμ : Tendsto (μs ∘ s) atTop (𝓝 ((a.1 : ℝ≥0) • a.2.toFiniteMeasure)) := by
      simpa only [← self_eq_mass_smul_normalize, Function.comp_def] using! hm.smul hp
    refine ⟨_, ?_, s, hs, hμ⟩
    exact le_of_tendsto hμ.mass (Eventually.of_forall fun i => hC (s i))

/-- A mass-bounded sequence supported on one compact set has a weakly convergent
subsequence, with the same mass bound and support in the limit. -/
theorem exists_subsequence_tendsto_of_isCompact
    (μs : ℕ → FiniteMeasure E) (C : ℝ≥0) (hC : ∀ i, (μs i).mass ≤ C)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ i, μs i Kᶜ = 0) :
    ∃ μ : FiniteMeasure E, μ.mass ≤ C ∧ μ Kᶜ = 0 ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (μs ∘ s) atTop (𝓝 μ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → E := Subtype.val
  have hf : IsClosedEmbedding f := IsClosedEmbedding.subtypeVal hK.isClosed
  let νs : ℕ → FiniteMeasure K := fun i => (μs i).comap f
  have hrec (i : ℕ) : (νs i).map f = μs i := by
    apply toMeasure_injective
    simp only [toMeasure_map, toMeasure_comap, νs, hf.measurableEmbedding.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [show range f = K from Subtype.range_val]
    exact (null_iff_toMeasure_null (μs i) Kᶜ).mp (hsupp i)
  obtain ⟨ν, _, s, hs, hlim⟩ := exists_subsequence_tendsto_of_compactSpace
    νs C (fun i => (mass_comap_le f (μs i)).trans (hC i))
  have hμ : Tendsto (μs ∘ s) atTop (𝓝 (ν.map f)) := by
    have hh := (continuous_map hf.continuous).tendsto ν |>.comp hlim
    simpa only [Function.comp_def, hrec] using hh
  refine ⟨ν.map f, le_of_tendsto hμ.mass (Eventually.of_forall fun i => hC (s i)),
    ?_, s, hs, hμ⟩
  rw [map_apply ν hf.measurable hK.measurableSet.compl]
  simp [f]
end MeasureTheory.FiniteMeasure
