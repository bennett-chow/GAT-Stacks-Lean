/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedVariance
import RicciFlow.Bamler.MetricFlow.PairConullRestriction
import RicciFlow.Bamler.MetricFlow.PairWindowProbabilityVariance

/-! # Concentration and the terminal pole of the measured tangent

The correspondence can discard prescribed times, including time zero.
Concentration passes to a single conull set of actual times. At the terminal
singleton, the absolute variance of the distinguished probabilities supplies
the missing endpoint estimate without assuming convergence at zero.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.PhysicalTangentSequence
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
universe u
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
attribute [local instance] scale_ne secondScale_ne

private theorem kernel_self_variance_le {I : Set ℝ} (F : MetricFlow.{u} I)
    (s : I) (H : ℝ≥0) (x y : F.Slice s) :
    metricVariance (F.kernel s s le_rfl x) (F.kernel s s le_rfl y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((s : ℝ) - s)) := by
  simp [F.kernel_refl, Kernel.id_apply]

/-- A conull restriction of the *given* measured tangent retains its terminal
singleton, has the standard H₄ concentration, and has finite distinguished
variance at every earlier retained time. -/
theorem exists_concentrated_conull_tangent (R : PhysicalTangentSequence S Q) :
    ∃ (G : Set ℝ) (hG : G ⊆ Q.times) (hn : volume (Iic 0 \ G) = 0), 0 ∈ G ∧
      (Q.conullRestrict hG hn).flow.IsHConcentrated (bamlerHn 4) ∧
      ∀ t : G, (Q.conullRestrict hG hn).conjugate.variance t ≤
        ENNReal.ofReal ((bamlerHn 4 : ℝ) * -(t : ℝ)) := by
  classical
  let P := rescaledPairFamily (fun n =>
    (S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).pointedPast
      ⟨R.secondTime, R.actual n⟩ (R.secondPole n)) R.secondTime Q R.secondScale
  let H := bamlerHn 4
  have hI : (Iic (0 : ℝ)).OrdConnected := ordConnected_Iic
  obtain ⟨κ, _, E, hanti, _, _, hnull, _, hK, _⟩ :=
    R.converges.exists_subsequence_timewise hI
  let (t : Iic (0 : ℝ)) : SeparableSpace ((R.correspondence.reindex (Option.map κ)).Space t) :=
    R.separable t
  obtain ⟨hz, hsing⟩ := R.terminal
  let G := insert 0 (Q.times \ ⋂ i, E i)
  have hG : G ⊆ Q.times := insert_subset hz sdiff_subset
  have hn : volume (Iic 0 \ G) = 0 := by
    apply measure_mono_null (t := (Iic 0 \ Q.times) ∪ ⋂ i, E i) _
      (measure_union_null Q.null_compl hnull)
    intro t ht
    by_cases h : t ∈ Q.times
    · exact Or.inr (by_contra fun he => ht.2 (Or.inr ⟨h, he⟩))
    · exact Or.inl ⟨ht.1, h⟩
  have hex {t : ℝ} (ht : t ∈ G) (ht' : t ≠ 0) : ∃ i, t ∉ E i := by
    have hs : t ∈ Q.times \ ⋂ i, E i := ht.resolve_left ht'
    simpa only [mem_iInter, not_forall] using hs.2
  have hv (t : G) (ht : (t : ℝ) ≠ 0) :
      Q.conjugate.variance ⟨t, hG t.2⟩ ≤ ENNReal.ofReal ((H : ℝ) * -(t : ℝ)) := by
    obtain ⟨i, hi⟩ := hex t.2 ht
    apply ConvergesWithinOnCompacts.variance_le_of_retained_window
      (P := fun o => P (o.map κ)) (C := R.correspondence.reindex (Option.map κ))
      (hK i) ⟨t, hG t.2⟩ ⟨Q.subset (hG t.2), hi⟩
    apply Eventually.of_forall
    intro n h
    exact (S.isHConcentrated.rescaledPointedPair (R.time (κ n)) (R.pole (κ n))
      (R.scale (κ n))).rescaledPointed_variance_le ⟨R.secondTime, R.actual (κ n)⟩
      (R.secondPole (κ n)) (R.secondScale (κ n)) ⟨t, h⟩
  have hc : (Q.conullRestrict hG hn).flow.IsHConcentrated H := by
    intro a b hab x y
    rcases lt_or_eq_of_le hab with hlt | rfl
    · have ha : (a : ℝ) ≠ 0 := ne_of_lt ((show (a : ℝ) < b from hlt).trans_le (Q.subset (hG b.2)))
      by_cases hb : (b : ℝ) = 0
      · have hb' : (⟨b, hG b.2⟩ : Q.times) = ⟨0, hz⟩ := Subtype.ext hb
        let t : Q.times := ⟨b, hG b.2⟩
        have heq : t = ⟨0, hz⟩ := hb'
        have : Subsingleton (Q.flow.Slice t) := heq ▸ hsing
        change metricVariance (Q.flow.kernel _ t hab x) (Q.flow.kernel _ t hab y) ≤ _
        rw [Q.conjugate.kernel_eq_probability_of_subsingleton _ t hab x,
          Q.conjugate.kernel_eq_probability_of_subsingleton _ t hab y]
        have he : x = y := Subsingleton.elim (α := Q.flow.Slice t) _ _
        rw [he, edist_self, zero_pow (by decide : 2 ≠ 0), zero_add, hb, zero_sub]
        exact hv a ha
      · obtain ⟨i, hi⟩ := hex a.2 ha
        obtain ⟨j, hj⟩ := hex b.2 hb
        exact ConvergesWithinOnCompacts.kernel_variance_le_of_retained_window
          (P := fun o => P (o.map κ)) (C := R.correspondence.reindex (Option.map κ))
          hI (hK (max i j)) (fun n => R.isHConcentrated (κ n))
          ⟨a, hG a.2⟩ ⟨b, hG b.2⟩
          ⟨Q.subset (hG a.2), fun h => hi (hanti (le_max_left i j) h)⟩
          ⟨Q.subset (hG b.2), fun h => hj (hanti (le_max_right i j) h)⟩ hab x y
    · exact kernel_self_variance_le (Q.conullRestrict hG hn).flow a H x y
  refine ⟨G, hG, hn, mem_insert _ _, hc, ?_⟩
  intro t
  by_cases ht : (t : ℝ) = 0
  · let a : Q.times := ⟨t, hG t.2⟩
    have he : a = ⟨0, hz⟩ := Subtype.ext ht
    have : Subsingleton (Q.flow.Slice a) := he ▸ hsing
    obtain ⟨x⟩ := Q.nonempty_slice a
    change metricVariance (Q.conjugate.probability a).toMeasure
      (Q.conjugate.probability a).toMeasure ≤ _
    rw [← Q.conjugate.kernel_eq_probability_of_subsingleton a a le_rfl x,
      Q.flow.kernel_refl]
    simp [Kernel.id_apply]
  · exact hv t ht

end BryantBlueprint.PhysicalTangentSequence
