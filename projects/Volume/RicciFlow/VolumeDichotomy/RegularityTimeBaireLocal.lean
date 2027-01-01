/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireCover
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A uniform finite-difference bound on part of any closed time set -/
noncomputable section
open Set Metric TopologicalSpace
namespace RicciFlow.VolumeDichotomy

/-- Baire on the closed set of potentially bad times yields a genuine ambient
open interval meeting that set, with one common spatial difference bound.
No spatial derivative is assumed continuous in time. -/
theorem exists_time_interval_uniform_difference_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E → ℝ) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {S : Set ℝ} (hS : IsClosed S) (hne : S.Nonempty)
    (ht : ∀ x ∈ K, ContinuousOn (fun t => u t x) S)
    (hu : ∀ t ∈ S, ContDiff ℝ (⊤ : ℕ∞) (u t)) :
    ∃ m : ℕ, ∃ a b : ℝ, a < b ∧ (S ∩ Ioo a b).Nonempty ∧
      ∀ t ∈ S ∩ Ioo a b, t ∈ regularityTimeDifferenceBoundSet u K m := by
  let : IsClosed S := hS
  let : Nonempty S := hne.to_subtype
  let v : S → E → ℝ := fun t => u t.val
  have hc (m : ℕ) : IsClosed (regularityTimeDifferenceBoundSet v K m) :=
    regularityTimeDifferenceBoundSet_isClosed v K m fun x hx =>
      (ht x hx).comp_continuous continuous_subtype_val (fun t => t.property)
  have hcover := iUnion_regularityTimeDifferenceBoundSet v hK hconv
    (fun t => hu t.val t.property)
  obtain ⟨m, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hc hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  refine ⟨m, x.val-r, x.val+r, by linarith,
    ⟨x.val, x.property, by constructor <;> linarith⟩, ?_⟩
  intro t htS
  have hdist : dist (⟨t, htS.1⟩ : S) x < r := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [htS.2.1], by linarith [htS.2.2]⟩
  have hg : (⟨t, htS.1⟩ : S) ∈ regularityTimeDifferenceBoundSet v K m :=
    interior_subset (hball hdist)
  simpa only [regularityTimeDifferenceBoundSet, mem_iInter, mem_inter_iff,
    mem_ofPred_eq, v] using hg

end RicciFlow.VolumeDichotomy
