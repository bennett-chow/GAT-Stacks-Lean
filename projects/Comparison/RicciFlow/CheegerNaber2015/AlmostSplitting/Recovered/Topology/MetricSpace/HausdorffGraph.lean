/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.HausdorffSelection
import Mathlib.Topology.Sequences

/-!
# Isometries determined by limits of the original graphs

Joint graphs retain the correspondence between two realizations of the same
compact source. Their Hausdorff limit is the graph of an actual isometry, and
all converging source selections pass through it. This avoids choosing unrelated
abstract isometries when assembling a pointed exhaustion.
-/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
namespace Metric

/-- A convergent joint graph of isometric realizations determines a limit
isometry, with convergence through the original maps for every source selection. -/
theorem exists_isometry_of_tendsto_compact_graphs
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    {A B : Type*} [MetricSpace A] [MetricSpace B]
    (e : ∀ n, X n → A) (f : ∀ n, X n → B)
    (he : ∀ n, Isometry (e n)) (hf : ∀ n, Isometry (f n))
    (L : NonemptyCompacts A) (G : NonemptyCompacts (A × B))
    (hL : Tendsto (fun n => hausdorffDist (range (e n)) (L : Set A)) atTop (𝓝 0))
    (hG : Tendsto (fun n => hausdorffDist (range fun x => (e n x, f n x))
      (G : Set (A × B))) atTop (𝓝 0)) :
    ∃ j : L → B, Isometry j ∧
      (G : Set (A × B)) = range (fun x : L => ((x : A), j x)) ∧
      ∀ (x : ∀ n, X n) (z : L),
        Tendsto (fun n => e n (x n)) atTop (𝓝 (z : A)) →
        Tendsto (fun n => f n (x n)) atTop (𝓝 (j z)) := by
  let gs : ℕ → NonemptyCompacts (A × B) := fun n =>
    ⟨⟨range (fun x => (e n x, f n x)),
      isCompact_range ((he n).continuous.prodMk (hf n).continuous)⟩, range_nonempty _⟩
  let es : ℕ → NonemptyCompacts A := fun n =>
    ⟨⟨range (e n), isCompact_range (he n).continuous⟩, range_nonempty _⟩
  have hg : Tendsto gs atTop (𝓝 G) := tendsto_iff_dist_tendsto_zero.mpr hG
  have hel : Tendsto es atTop (𝓝 L) := tendsto_iff_dist_tendsto_zero.mpr hL
  have hproj : G.map Prod.fst continuous_fst = L := by
    apply tendsto_nhds_unique _ hel
    have hh := continuous_fst.nonemptyCompacts_map.tendsto G |>.comp hg
    apply hh.congr
    intro n
    apply NonemptyCompacts.ext
    change Prod.fst '' range (fun x => (e n x, f n x)) = range (e n)
    rw [← range_comp]
    rfl
  have hsel (z : A × B) (hz : z ∈ G) :
      ∃ x : ∀ n, X n, Tendsto (fun n => (e n (x n), f n (x n))) atTop (𝓝 z) := by
    exact ContinuousMap.exists_source_tendsto_of_hausdorffDist X
      (fun n => ⟨_, (he n).continuous.prodMk (hf n).continuous⟩) hG hz
  have hd (u v : A × B) (hu : u ∈ G) (hv : v ∈ G) : dist u.1 v.1 = dist u.2 v.2 := by
    obtain ⟨x, hx⟩ := hsel u hu
    obtain ⟨y, hy⟩ := hsel v hv
    apply tendsto_nhds_unique (hx.fst_nhds.dist hy.fst_nhds)
    apply (hx.snd_nhds.dist hy.snd_nhds).congr
    intro n
    rw [(he n).dist_eq, (hf n).dist_eq]
  have hex (z : L) : ∃ b : B, ((z : A), b) ∈ G := by
    have hz : (z : A) ∈ G.map Prod.fst continuous_fst := hproj.symm ▸ z.property
    obtain ⟨⟨a,b⟩, hab, ha⟩ := hz
    exact ⟨b, ha ▸ hab⟩
  choose j hj using hex
  have hjiso : Isometry j := Isometry.of_dist_eq fun x y => (hd _ _ (hj x) (hj y)).symm
  have hgraph : (G : Set (A × B)) = range (fun x : L => ((x : A), j x)) := by
    ext u
    constructor
    · intro hu
      have ha : u.1 ∈ L := hproj ▸ ⟨u, hu, rfl⟩
      refine ⟨⟨u.1, ha⟩, ?_⟩
      have hh := hd u (u.1, j ⟨u.1, ha⟩) hu (hj ⟨u.1, ha⟩)
      have hb : u.2 = j ⟨u.1, ha⟩ := dist_eq_zero.mp (by simpa using hh.symm)
      exact Prod.ext rfl hb.symm
    · rintro ⟨x, rfl⟩
      exact hj x
  refine ⟨j, hjiso, hgraph, ?_⟩
  intro x z hx
  obtain ⟨y, hy⟩ := hsel ((z : A), j z) (hj z)
  have hdist : Tendsto (fun n => dist (f n (x n)) (f n (y n))) atTop (𝓝 0) := by
    have hh := hx.dist hy.fst_nhds
    simp only [dist_self] at hh
    exact hh.congr fun n => by rw [(he n).dist_eq, (hf n).dist_eq]
  exact hy.snd_nhds.congr_dist (by simpa only [dist_comm] using hdist)

/-- Two compact ambient realizations of the same compact source sequence admit
a subsequence whose joint graphs converge to an isometry of the first limit. -/
theorem exists_isometry_subseq_of_compact_realizations
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
    {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
    (e : ∀ n, X n → A) (f : ∀ n, X n → B)
    (he : ∀ n, Isometry (e n)) (hf : ∀ n, Isometry (f n))
    (L : NonemptyCompacts A)
    (hL : Tendsto (fun n => hausdorffDist (range (e n)) (L : Set A)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ j : L → B, Isometry j ∧
      Tendsto (fun n => hausdorffDist (range fun x => (e (φ n) x, f (φ n) x))
        (range fun x : L => ((x : A), j x))) atTop (𝓝 0) ∧
      ∀ (x : ∀ n, X (φ n)) (z : L),
        Tendsto (fun n => e (φ n) (x n)) atTop (𝓝 (z : A)) →
        Tendsto (fun n => f (φ n) (x n)) atTop (𝓝 (j z)) := by
  let gs : ℕ → NonemptyCompacts (A × B) := fun n =>
    ⟨⟨range (fun x => (e n x, f n x)),
      isCompact_range ((he n).continuous.prodMk (hf n).continuous)⟩, range_nonempty _⟩
  obtain ⟨G, φ, hφ, hg⟩ := CompactSpace.tendsto_subseq gs
  have hG : Tendsto (fun n => hausdorffDist (range fun x => (e (φ n) x, f (φ n) x))
      (G : Set (A × B))) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hg
  obtain ⟨j, hj, hgraph, hmove⟩ := exists_isometry_of_tendsto_compact_graphs
    (fun n => X (φ n)) (fun n => e (φ n)) (fun n => f (φ n))
    (fun n => he (φ n)) (fun n => hf (φ n)) L G (hL.comp hφ.tendsto_atTop) hG
  exact ⟨φ, hφ, j, hj, hgraph ▸ hG, hmove⟩
end Metric
