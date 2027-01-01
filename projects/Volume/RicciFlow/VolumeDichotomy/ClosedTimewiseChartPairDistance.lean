/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasAfterSelection

/-! # Distances between prescribed chart points at a time of timewise convergence

The two poles may belong to different regular charts. The larger slice distance
is computed in the same comparison space for both charts, even when their images
are disjoint.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Timewise convergence controls the physical distance uniformly on a product
of two compact chart sets, on a single tail of the same subsequence. -/
theorem closedSlice_timewise_distances_on_two_chart_compacts
    (K B : ConvergenceChart P C J) (hK : TimewiseTendsto K) (hB : TimewiseTendsto B)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (t : ℝ) (ht : t ∈ K.lim.times) (ht' : t ∈ B.lim.times)
    (timewise : ConvergesWithinOnCompacts (fun o => P (o.map σ)) (C.reindex (Option.map σ))
      (J ∪ {t})) (past : ∀ T, IsGreatest (I none) T → t < T)
    (S : Set K.lim.Carrier) (T : Set B.lim.Carrier) (hS : IsCompact S) (hT : IsCompact T)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ (ha : t ∈ (K.chart (σ i)).times) (hb : t ∈ (B.chart (σ i)).times),
      ∀ x ∈ S, ∀ y ∈ T,
        |dist ((K.chart (σ i)).slice ⟨t,ha⟩ (K.toCarrier (σ i) x))
          ((B.chart (σ i)).slice ⟨t,hb⟩ (B.toCarrier (σ i) y)) -
          dist (K.lim.slice ⟨t,ht⟩ x) (B.lim.slice ⟨t,ht'⟩ y)| < ε := by
  have first := hK σ hσ t ht timewise past S hS (ε / 2) (half_pos hε)
  have second := hB σ hσ t ht' timewise past T hT (ε / 2) (half_pos hε)
  filter_upwards [first, second, hσ.tendsto_atTop.eventually K.eventually_embedding,
    hσ.tendsto_atTop.eventually B.eventually_embedding] with i left right src dst
  refine ⟨src.1 ht, dst.1 ht', ?_⟩
  intro x hx y hy
  obtain ⟨ha, hc, ax⟩ := left x hx
  obtain ⟨hb, _, ay⟩ := right y hy
  let e := C.embedding (some (σ i)) ⟨t,hc.1⟩
  let f := C.embedding none ⟨t,hc.2⟩
  let a := (K.chart (σ i)).slice ⟨t,ha⟩ (K.toCarrier (σ i) x)
  let b := (B.chart (σ i)).slice ⟨t,hb⟩ (B.toCarrier (σ i) y)
  let p := K.lim.slice ⟨t,ht⟩ x
  let q := B.lim.slice ⟨t,ht'⟩ y
  have near := dist_dist_dist_le (e a) (e b) (f p) (f q)
  have he : Isometry e := C.isometry_embedding _ _
  have hf : Isometry f := C.isometry_embedding _ _
  rw [Real.dist_eq, he.dist_eq, hf.dist_eq] at near
  exact near.trans_lt ((add_lt_add (edist_lt_ofReal.mp ax) (edist_lt_ofReal.mp ay)).trans_eq
    (add_halves ε))

end RicciFlow.VolumeDichotomy
