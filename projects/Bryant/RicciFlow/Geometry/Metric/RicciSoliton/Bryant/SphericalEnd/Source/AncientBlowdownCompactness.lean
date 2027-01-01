/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BlowdownWindowChain
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit

/-! # Unconditional pointed blowdown compactness on the entire ancient interval

The same subsequence and the same measured flow work at every positive depth.
All transition kernels, the distinguished laws, and the terminal point have
been glued from finite-window limits of the original rescalings.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u

/-- An ancient H-concentrated metric flow has a pointed subsequential limit
along every prescribed sequence of positive length scales, based at the
original specified point. The limit includes a genuine terminal singleton,
is H-concentrated and obeys the variance bound from its vertex. -/
theorem exists_concentrated_tangent_subsequence {I : Set ℝ} (F : MetricFlow.{u} I)
    (t : I) (ht : Iic (t : ℝ) ⊆ I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (x : F.Slice t) (l : ℕ → ℝ≥0) [h : ∀ i, NeZero (l i)] :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)),
      Q.flow.IsHConcentrated H ∧
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ))) ∧
      @MetricFlow.IsTangentFlowAlong I F t x Q (l ∘ σ) (fun i => h (σ i)) := by
  classical
  obtain ⟨σ, hσ, U, hU⟩ := exists_simultaneous_blowdownWindows F t ht hF x l
  let a := l ∘ σ
  let : ∀ n, NeZero (a n) := fun n => h (σ n)
  have hc (k : ℕ) := compatible_blowdownWindow_limits F t ht x a (Nat.le_succ k)
    (U k) (U (k+1)) (hU k).1 (hU (k+1)).1 (hU k).2.2.2 (hU (k+1)).2.2.2
  choose e he using hc
  let D : BlowdownWindowChain U := ⟨e,fun n => he n (mem_singleton _)⟩
  let Q := D.limitPair
  have hfull (T : ℝ) (n : ℕ) : tangentWindow I t (a n) T = Icc (-T) 0 :=
    tangentWindow_eq_Icc (fun _ h => ht h.2)
  have hlim (k : ℕ) : Tendsto (fun i => fDistance
      (actualBlowdownPair F t ht (a i) x ((k:ℝ)+1))
      (Q.restrict (show blowdownWindow k ⊆ Iic 0 from fun _ h => h.2)) ∅) atTop (𝓝 0) := by
    apply (hU k).2.2.2.congr
    exact fun i => ((D.windowIsometry k).fDistance_eq_right (empty_subset _)
      (actualBlowdownPair F t ht (a i) x ((k:ℝ)+1))).symm
  have hH := D.tower.global_concentrated (H := H)
    (fun k => (hU k).2.1.restrict (U k).flow (D.times_subset k))
  refine ⟨σ, hσ, Q, hH, ?_,
    D.vertex_singleton (fun k => (hU k).1), ?_, ?_⟩
  · intro v
    exact (hU (D.tower.first v)).2.2.1 ⟨v, D.times_subset _ (D.tower.mem_first v)⟩
  · intro T _
    obtain ⟨k,hk⟩ := exists_nat_ge T
    have hsub : Icc (-T) 0 ⊆ blowdownWindow k :=
      Icc_subset_Icc (neg_le_neg (by linarith : T ≤ (k : ℝ)+1)) le_rfl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim k) (fun _ => bot_le)
    intro i
    have hh := fDistance_restrict_le_of_subset (F.rescaledPointedPair t x (a i)) Q
      (closedWindow_subset_rescaled_past t ht (a i) ((k:ℝ)+1))
      (show blowdownWindow k ⊆ Iic 0 from fun _ h => h.2) hsub measurableSet_Icc ∅
    exact (fDistance_restrict_congr_window (F.rescaledPointedPair t x (a i)) Q _ _ _ _
      (hfull T i) ∅).trans_le (by simpa only [empty_inter] using hh)
  · intro T _
    change Tendsto (fun n => volume (Icc (-T) 0 \ tangentWindow I t (a n) T)) atTop (𝓝 0)
    simpa only [hfull, sdiff_self, measure_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

end BryantBlueprint.SphericalEnd
