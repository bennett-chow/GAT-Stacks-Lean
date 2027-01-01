/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ActualBlowdownWindow
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequence
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealization
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit

/-! # One comparison retaining any two good times of a pointed blowdown window -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u

/-- A single subsequence with full slice embeddings and with convergence retaining
every finite collection of good times in the same correspondence. -/
structure ObservableWindow {W : Set ℝ} (P : ℕ → MetricFlowPair.{u} W)
    (Q : MetricFlowPair.{u} W) where
  comparison : Correspondence.{u,u} (fun o => (sequenceFamily P Q o).flow) W
  separable : ∀ t, SeparableSpace (comparison.Space t)
  source_times : ∀ n, comparison.times (some n) = (P n).times
  limit_times : comparison.times none = Q.times
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  good : Set ℝ
  good_subset : good ⊆ W
  exceptional_null : volume (W \ good) = 0
  retained : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ good → Tendsto
    (fun n => comparison.fDistanceWithin (some (subsequence n)) none
      (P (subsequence n)).conjugate Q.conjugate S) atTop (𝓝 0)

theorem exists_observableWindow {W : Set ℝ} (P : ℕ → MetricFlowPair.{u} W)
    (Q : MetricFlowPair.{u} W)
    (h : Tendsto (fun n => fDistance (P n) Q ∅) atTop (𝓝 0)) : Nonempty (ObservableWindow P Q) := by
  classical
  obtain ⟨C, _, hs, ht, h₀, hc⟩ := exists_convergesWithin_increasing P Q
    (fun _ => ∅) monotone_const (fun _ => h)
  obtain ⟨κ, hκ, E, hE, _, _, hnull, _, hstage, _⟩ := (hc 0).exists_subsequence_timewise
  let G := W \ ⋂ n, E n
  refine ⟨⟨C, hs, ht, h₀, κ, hκ, G, sdiff_subset, ?_, ?_⟩⟩
  · exact measure_mono_null (fun x hx => by
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩) hnull
  · intro S hS
    have hstage' (N : ℕ) : Tendsto (fun n => C.fDistanceWithin (some (κ n)) none
        (P (κ n)).conjugate Q.conjugate (W \ E N)) atTop (𝓝 0) := by
      apply (hstage N).2.2.congr
      intro n
      exact Correspondence.fDistanceWithin_reindex ..
    have hgood (x : ℝ) (hx : x ∈ S) : ∀ᶠ n : ℕ in atTop, x ∈ W \ E n := by
      obtain ⟨N, hN⟩ : ∃ N, x ∉ E N := by simpa only [mem_iInter, not_forall] using (hS hx).2
      exact eventually_atTop.mpr ⟨N, fun k h => ⟨(hS hx).1, fun he => hN (hE h he)⟩⟩
    obtain ⟨N, hN⟩ := ((S.finite_toSet.eventually_all).mpr hgood).exists
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hstage' N)
      (fun _ => bot_le) (fun _ => Correspondence.fDistanceWithin_mono_retained hN)

theorem observableWindow_of_tangent {I : Set ℝ} {F : MetricFlow.{u} I}
    (t : I) (ht : Iic (t : ℝ) ⊆ I) (p : F.Slice t) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (l : ℕ → ℝ≥0) [∀ i, NeZero (l i)] (hT : F.IsTangentFlowAlong t p Q l) {T : ℝ}
    (h : 0 < T) : Nonempty (ObservableWindow (fun n => actualBlowdownPair F t ht (l n) p T)
      (Q.restrict (show Icc (-T) 0 ⊆ Iic 0 from fun _ hx => hx.2))) := by
  apply exists_observableWindow
  apply (hT.2.1 T h).congr
  intro n
  exact fDistance_restrict_congr_window (F.rescaledPointedPair t p (l n)) Q _ _ _ _
    (tangentWindow_eq_Icc (c := l n) (fun _ hx => ht hx.2)) ∅

end BryantBlueprint.SphericalEnd
