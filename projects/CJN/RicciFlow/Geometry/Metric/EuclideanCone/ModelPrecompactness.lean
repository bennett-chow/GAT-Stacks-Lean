/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.MarkedApproximations
import RicciFlow.Geometry.Metric.EuclideanCone.ClosedModels

/-! Angular-link approximations extracted from covering just one ball in each model. -/

noncomputable section

open Set Filter GromovHausdorff
open scoped Topology

namespace Metric

/-- A net in the actual closed ball of the given cardinality and mesh. -/
def HasBallNet {X : Type*} [MetricSpace X] (p : X) (R s : ℝ) (N : ℕ) : Prop :=
  ∃ F : Finset (closedBall p R), F.card ≤ N ∧ ∀ x, ∃ y ∈ F, dist x y < s

/-- Uniform total boundedness of a sequence of closed balls, ignoring finite initial segments. -/
def UniformBallNets {X : ℕ → Type*} [∀ i, MetricSpace (X i)] (o : ∀ i, X i) (R : ℝ) : Prop :=
  ∀ s > 0, ∃ N, ∀ᶠ i in atTop, HasBallNet (o i) R s N

theorem UniformBallNets.comp {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
    {o : ∀ i, X i} {R : ℝ} (H : UniformBallNets o R) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    UniformBallNets (fun i => o (φ i)) R := by
  intro s hs
  obtain ⟨N, hN⟩ := H s hs
  exact ⟨N, hφ.eventually hN⟩

namespace SplitCone

/-- Uniform unit-ball nets give a compact angular link and actual maps from the original links,
after their canonical distance truncation. Every angular error vanishes along the subsequence. -/
theorem exists_angular_approximations_subseq (k : ℕ) (Z : ℕ → Type*)
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    (H : UniformBallNets (fun i => (vertex : SplitCone k (Z i))) 1) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MetricSpace W) (_ : CompactSpace W) (_ : Nonempty W)
      (δ : ℕ → ℝ) (f : ∀ i, AngularLink (Z (φ i)) → W), StrictMono φ ∧ (∀ i, 0 ≤ δ i) ∧
      Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun i => ghDist (AngularLink (Z (φ i))) W) atTop (𝓝 0) ∧
      (∀ i j l, |dist (f i j) (f i l) - dist j l| ≤ δ i) ∧
      ∀ i w, ∃ j, dist (f i j) w ≤ δ i := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnet (n : ℕ) : ∃ K, ∀ i, ∃ t : Finset (AngularLink (Z i)), t.card ≤ K ∧
      ∀ z, ∃ w ∈ t, dist z w < u n := by
    let r := u n / Real.pi
    have hr : 0 < r := by dsimp [r, u]; positivity
    obtain ⟨K, hK⟩ := exists_uniform_closedBall_cover_bound_of_eventually
      (fun i => SplitCone k (Z i)) (fun _ => vertex) hr (H r hr)
    refine ⟨K, fun i => ?_⟩
    obtain ⟨s, hs, hcover⟩ := hK i
    obtain ⟨t, ht, hn⟩ := exists_link_cover_of_unit_ball_cover k s hcover
    have he : Real.pi * r = u n := by dsimp [r]; field_simp
    exact ⟨t, ht.trans hs, by simpa only [he] using hn⟩
  choose K hK using hnet
  obtain ⟨a, φ, hφ, h⟩ := exists_tendsto_subseq_toGHSpace_of_finset_covers
    (fun i => AngularLink (Z i)) hu (fun _ => AngularLink.diam_le_pi) (fun i n => hK n i)
  have htGH : Tendsto (fun i => ghDist (AngularLink (Z (φ i))) a.Rep) atTop (𝓝 0) := by
    simpa only [ghDist, a.toGHSpace_rep, dist_self] using h.dist (tendsto_const_nhds (x := a))
  obtain ⟨δ, f, hδ, ht, hd, hn⟩ := exists_approximations_of_link_convergence
    (fun i => AngularLink (Z (φ i))) a.Rep htGH
  exact ⟨φ, a.Rep, inferInstance, inferInstance, inferInstance, δ, f, hφ, hδ, ht, htGH, hd, hn⟩

/-- A based isometry identifies with the original angularized split cone even at a moving tip. -/
theorem angularLinkIsometry_dist_vertex (k : ℕ) (Z : Type*) [MetricSpace Z] (x : SplitCone k Z) :
    dist (angularLinkIsometry k Z x) vertex = dist x vertex :=
  (angularLinkIsometry k Z).dist_eq x vertex

theorem angularLinkIsometry_radius (k : ℕ) (Z : Type*) [MetricSpace Z] (x : SplitCone k Z) :
    (angularLinkIsometry k Z x).snd.radius = x.snd.radius := by
  change (EuclideanCone.mapLink AngularLink.ofLink x.snd).radius = x.snd.radius
  exact EuclideanCone.radius_mapLink _ _

end SplitCone
end Metric
