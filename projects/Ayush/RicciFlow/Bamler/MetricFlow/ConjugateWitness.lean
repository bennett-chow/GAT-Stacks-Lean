/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.MeasureTheory.MetricVariance.FullSupport
/-! # Actual local conjugate-flow witnesses for time continuity
The local full-support witness uses a future point source or a full-support
terminal probability at a greatest time. Nonempty slices are an explicit
hypothesis of the combined producer; they are not imposed on all metric flows.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Every point-source conjugate heat flow has finite variance throughout its past. -/
theorem conjugateHeatKernel_variance_ne_top (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (T : I) (x : F.Slice T)
    (s : ↥(I ∩ Iic (T : ℝ))) :
    metricVariance
      ((F.conjugateHeatKernel T x).probability s :
        Measure ((F.restrict inter_subset_left).Slice s))
      ((F.conjugateHeatKernel T x).probability s) ≠ ∞ := by
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (edist_ne_top x x),
      ENNReal.ofReal_ne_top⟩)
    (hF ⟨s, s.property.1⟩ T s.property.2 x x)

/-- Strictly before its source time, the point-source conjugate heat flow has
the intrinsic support of the original flow. -/
theorem conjugateHeatKernel_support (F : MetricFlow.{u} I)
    (T : I) (x : F.Slice T) (s : ↥(I ∩ Iic (T : ℝ))) (hs : (s : ℝ) < T) :
    (((F.conjugateHeatKernel T x).probability s :
      Measure ((F.restrict inter_subset_left).Slice s))).support =
        F.sliceSupport ⟨s, s.property.1⟩ :=
  (F.sliceSupport_eq_kernel_support ⟨s, s.property.1⟩ T hs x).symm

/-- At a nonempty greatest slice one can choose a full-support finite-variance
terminal probability and evolve it through the whole time domain. -/
theorem exists_fullSupport_finiteVariance_conjugateHeatFlow_of_greatest
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (ht : ∀ t : I, t ≤ t₀) [Nonempty (F.Slice t₀)] :
    ∃ μ : F.ConjugateHeatFlow,
      (∀ t, metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≠ ∞) ∧
      (μ.probability t₀ : Measure (F.Slice t₀)).support = univ := by
  obtain ⟨ν, hνsupport, hνvar⟩ :=
    MeasureTheory.exists_probabilityMeasure_fullSupport_finiteVariance (F.Slice t₀)
  let μ := F.conjugateHeatFlowOfTerminal t₀ ht ν
  have hterm : μ.probability t₀ = ν := F.conjugateHeatFlowOfTerminal_terminal t₀ ht ν
  refine ⟨μ, ?_, ?_⟩
  · intro t
    exact μ.variance_ne_top_of_le F hF μ t t₀ (ht t) (by rw [hterm]; exact hνvar)
  · rw [hterm]
    let := hνsupport
    exact Measure.support_eq_univ

/-- A concentrated flow with nonempty slices has the source's local full-support
finite-variance witness at every full-intrinsic-support time. -/
theorem exists_local_fullSupport_finiteVariance_conjugateHeatFlow
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) (hne : ∀ t : I, Nonempty (F.Slice t)) :
    ∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ μ : (F.restrict hJI).ConjugateHeatFlow,
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) ∧
        (μ.probability ⟨t₀, h₀⟩ :
          Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ := by
  by_cases hfut : ∃ T : I, t₀ < T
  · obtain ⟨T, hT⟩ := hfut
    obtain ⟨x⟩ := hne T
    refine ⟨I ∩ Iic (T : ℝ), inter_subset_left,
      ⟨t₀.property, hT.le⟩, ?_, F.conjugateHeatKernel T x, ?_, ?_⟩
    · refine ⟨(T : ℝ) - t₀, sub_pos.mpr hT, ?_⟩
      intro t ht
      exact ⟨ht.1, by change t ≤ (T : ℝ); have := ht.2.2; linarith⟩
    · exact F.conjugateHeatKernel_variance_ne_top hF T x
    · exact (F.conjugateHeatKernel_support T x
        ⟨t₀, t₀.property, hT.le⟩ hT).trans hsupport
  · have ht : ∀ t : I, t ≤ t₀ := fun t => le_of_not_gt (fun h => hfut ⟨t, h⟩)
    let := hne t₀
    obtain ⟨μ, hμfin, hμsupport⟩ :=
      F.exists_fullSupport_finiteVariance_conjugateHeatFlow_of_greatest hF t₀ ht
    let μ' : (F.restrict (Subset.refl I)).ConjugateHeatFlow :=
      ⟨fun t => μ.probability t, fun s t hst => μ.reproduction s t hst⟩
    exact ⟨I, Subset.refl I, t₀.property, ⟨1, one_pos, inter_subset_left⟩,
      μ', hμfin, hμsupport⟩
end Bamler.MetricFlow
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Local nonemptiness suffices for the source's witness; no condition is imposed
on remote time slices. -/
theorem exists_local_fullSupport_finiteVariance_conjugateHeatFlow_of_local_nonempty
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t)) :
    ∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ μ : (F.restrict hJI).ConjugateHeatFlow,
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) ∧
        (μ.probability ⟨t₀, h₀⟩ :
          Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ := by
  let N := I ∩ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ)
  have hNI : N ⊆ I := inter_subset_left
  have h₀N : (t₀ : ℝ) ∈ N := ⟨t₀.property, by constructor <;> linarith⟩
  let tN : N := ⟨t₀, h₀N⟩
  have hsupportN : (F.restrict hNI).sliceSupport tN = univ := by
    apply eq_univ_of_forall
    intro x
    simp only [sliceSupport, mem_iInter]
    intro T hT y
    have hx : x ∈ F.sliceSupport t₀ := by rw [hsupport]; trivial
    rw [F.sliceSupport_eq_kernel_support t₀ ⟨T, T.property.1⟩ hT y] at hx
    exact hx
  obtain ⟨J, hJN, h₀J, ⟨ε, hε, hεJ⟩, μ, hμfin, hμsupport⟩ :=
    (F.restrict hNI).exists_local_fullSupport_finiteVariance_conjugateHeatFlow
      (hF.restrict F hNI) tN hsupportN (fun t => hne ⟨t, t.property.1⟩ t.property.2)
  refine ⟨J, hJN.trans hNI, h₀J, ⟨min δ ε, lt_min hδ hε, ?_⟩, μ, hμfin, hμsupport⟩
  intro t ht
  apply hεJ
  have hminδ := min_le_left δ ε
  have hminε := min_le_right δ ε
  refine ⟨⟨ht.1, ?_⟩, ?_⟩
  · constructor <;> have := ht.2.1 <;> have := ht.2.2 <;> linarith
  · constructor <;> have := ht.2.1 <;> have := ht.2.2 <;> change _ < _ <;> linarith
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- For a concentrated flow with full intrinsic support at the reference time,
local slice nonemptiness is exactly the existence condition for a local
full-support finite-variance conjugate heat flow. -/
theorem exists_local_fullSupport_finiteVariance_conjugateHeatFlow_iff
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hsupport : F.sliceSupport t₀ = univ) :
    (∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ μ : (F.restrict hJI).ConjugateHeatFlow,
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) ∧
        (μ.probability ⟨t₀, h₀⟩ :
          Measure ((F.restrict hJI).Slice ⟨t₀, h₀⟩)).support = univ) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : I,
      (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) → Nonempty (F.Slice t) := by
  constructor
  · rintro ⟨J, hJI, _, ⟨δ, hδ, hδJ⟩, μ, _, _⟩
    refine ⟨δ, hδ, fun t ht => ?_⟩
    exact (μ.probability ⟨t, hδJ ⟨t.property, ht⟩⟩).nonempty
  · rintro ⟨δ, hδ, hne⟩
    exact F.exists_local_fullSupport_finiteVariance_conjugateHeatFlow_of_local_nonempty
      hF t₀ hsupport hδ hne
end Bamler.MetricFlow
