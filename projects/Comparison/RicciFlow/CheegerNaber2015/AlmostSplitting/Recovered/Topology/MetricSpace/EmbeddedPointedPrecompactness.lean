/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedPrecompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniformCovers
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.UniformCoversFromEventual
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import Mathlib.Analysis.SpecificLimits.Basic

/-! Proper embedded families inherit pointed precompactness from a proper pointed limit. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Actual based isometric embeddings into a converging family give a proper
pointed subsequential limit of the embedded spaces. -/
theorem exists_pointed_limit_subseq_of_based_isometric_embeddings
    (A X : ℕ → Type*) [∀ i, MetricSpace (A i)] [∀ i, ProperSpace (A i)]
    [∀ i, PseudoMetricSpace (X i)] (a : ∀ i, A i) (o : ∀ i, X i)
    (e : ∀ i, A i → X i) (he : ∀ i, Isometry (e i)) (he0 : ∀ i, e i (a i) = o i)
    {Z : Type*} [PseudoMetricSpace Z] [ProperSpace Z] {p : Z}
    (hlim : TendstoPointedGromovHausdorff X o p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y),
        TendstoPointedGromovHausdorff (fun i => A (φ i)) (fun i => a (φ i)) b := by
  classical
  let R : ℕ → ℝ := fun m => (m : ℝ) + 1
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR (m : ℕ) : 0 ≤ R m := by dsimp [R]; positivity
  have hu (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have hmono : Monotone R := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    dsimp only [R]
    linarith
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ))
    · intro m
      dsimp only [R]
      linarith
    · exact tendsto_natCast_atTop_atTop
  have hall (m n : ℕ) : ∃ K : ℕ, ∀ i,
      ∃ s : Finset (closedBall (a i) (R m)), s.card ≤ K ∧
        ∀ y : closedBall (a i) (R m), ∃ x ∈ s, dist y x < u n := by
    apply exists_uniform_closedBall_cover_bound_of_eventually A a (hu n)
    obtain ⟨K, hK⟩ := hlim.eventually_closedBall_finset_covers (hR m)
      (show 0 < u n / 4 by positivity)
    refine ⟨K, ?_⟩
    filter_upwards [hK] with i hi
    obtain ⟨s, hs, hc⟩ := hi
    let F : closedBall (a i) (R m) → X i := fun x => e i x
    have hFd (x y : closedBall (a i) (R m)) :
        |dist (F x) (F y) - dist x y| ≤ 0 := by
      rw [show dist (F x) (F y) = dist x y from (he i).dist_eq x y, sub_self, abs_zero]
    have hFc (x : closedBall (a i) (R m)) :
        ∃ z ∈ s.image Subtype.val, dist (F x) z < u n / 4 := by
      have hx : F x ∈ closedBall (o i) (R m) := by
        change dist (e i x) (o i) ≤ R m
        rw [← he0 i, (he i).dist_eq]
        exact x.property
      obtain ⟨z, hz, hdist⟩ := hc ⟨F x, hx⟩
      exact ⟨z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, hdist⟩
    obtain ⟨t, ht, htc⟩ := exists_finset_cover_of_distortion_and_image_cover F hFd
      (s.image Subtype.val) hFc
    refine ⟨t, ht.trans (Finset.card_image_le.trans hs), fun y => ?_⟩
    obtain ⟨x, hx, hdist⟩ := htc y
    exact ⟨x, hx, hdist.trans_le (by linarith [hu n])⟩
  choose K hK using hall
  exact exists_pointed_limit_subseq_of_closedBall_finset_covers A a R hR hmono hRtop
    (u := u) (K := K) tendsto_one_div_add_atTop_nhds_zero_nat (fun m i n => hK m n i)
end Metric
