/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence
import Mathlib.Topology.Sequences

/-! # Compact subsets of actual P-star neighborhoods under convergence

Uniform containment near compact subsets is the topological step needed to pass
one common measure bound from smooth sources to the limit. All source points,
kernel rows, metrics and correspondence embeddings remain the original ones.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

private theorem exists_uniform_tube_of_subsequence_stability
    {Z : Type*} [MetricSpace Z] {X : ℕ → Type*}
    (i : ∀ n, X n → Z) (S : ∀ n, Set (X n)) {K : Set Z} (hK : IsCompact K)
    (hstable : ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ (y : ∀ k, X (ns k)) (z : Z), z ∈ K →
      Tendsto (fun k => i (ns k) (y k)) atTop (𝓝 z) →
        ∀ᶠ k in atTop, y k ∈ S (ns k)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ y : X n, ∀ z ∈ K,
      dist (i n y) z < ε → y ∈ S n := by
  classical
  by_contra! hbad
  have hbad' (k : ℕ) : ∃ᶠ n in atTop, ∃ y : X n, ∃ z ∈ K,
      dist (i n y) z < 1 / ((k : ℝ) + 1) ∧ y ∉ S n :=
    hbad _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨ns, hns, hseq⟩ := extraction_forall_of_frequently hbad'
  choose y z hz hd hnot using hseq
  obtain ⟨z₀, hz₀, κ, hκ, hlim⟩ := hK.tendsto_subseq hz
  have hdist : Tendsto (fun k => dist (z (κ k)) (i (ns (κ k)) (y (κ k))))
      atTop (𝓝 0) := by
    have h := squeeze_zero (fun k => dist_nonneg (x := i (ns (κ k)) (y (κ k))))
      (fun k => (hd (κ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ.tendsto_atTop)
    simpa only [dist_comm] using h
  have hylim := hlim.congr_dist hdist
  obtain ⟨k, hk⟩ := (hstable (ns ∘ κ) (hns.comp hκ) (fun k => y (κ k))
    z₀ hz₀ hylim).exists
  exact hnot (κ k) hk

private theorem pointConvergesWithin_subsequence
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} F A} {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    (h : C.PointConvergesWithin T x J) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    (C.reindex (Option.map ns)).PointConvergesWithin
      (fun o => T (o.map ns)) (fun o => x (o.map ns)) J :=
  h.comp_strictMono hns

private theorem pointConvergesWithin_empty
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    {C : Correspondence.{u, v} F A} {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    (h : C.PointConvergesWithin T x J) : C.PointConvergesWithin T x ∅ := by
  refine ⟨h.1, fun a b hab => ?_⟩
  obtain ⟨_, _, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  refine ⟨by simp, .of_forall (fun _ => by simp), E, hE, ?_, hvol, hW⟩
  exact hgood.mono fun _ hn => ⟨by simp, hn.2⟩

/-- A compact subset of a smaller limit P-star slice has one positive ambient
neighborhood whose original source points eventually lie in the enlarged source
P-star neighborhoods. The common slice time is retained in the original compact
pair convergence. No source containment or comparison radius is assumed. -/
theorem exists_uniform_neighborhood_of_isCompact_parabolicNeighborhood_slice
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) (hTimes : (P none).times.OrdConnected)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times)
    {K : Set ((P none).flow.Slice ⟨T, C.subset_domain none (hT none)⟩)}
    (hK : IsCompact K)
    (hKmem : ∀ z ∈ K, (⟨⟨T, C.subset_domain none (hT none)⟩, z⟩ :
      (P none).flow.SpaceTime) ∈ (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      ∀ y : (P (some n)).flow.Slice ⟨T, C.subset_domain (some n) (hT (some n))⟩,
      ∀ z ∈ K,
        dist (C.embedding (some n) ⟨T, hT (some n)⟩ y)
          (C.embedding none ⟨T, hT none⟩ z) < ε →
        ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
          (⟨⟨T, C.subset_domain (some n) (hT (some n))⟩, y⟩ :
            (P (some n)).flow.SpaceTime) ∈
            (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb := by
  let S (n : ℕ) : Set ((P (some n)).flow.Slice
      ⟨T, C.subset_domain (some n) (hT (some n))⟩) :=
    {y | ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
      (⟨⟨T, C.subset_domain (some n) (hT (some n))⟩, y⟩ :
        (P (some n)).flow.SpaceTime) ∈
        (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb}
  have hcompact := hK.image (C.isometry_embedding none ⟨T, hT none⟩).continuous
  obtain ⟨ε, hε, hevent⟩ := exists_uniform_tube_of_subsequence_stability
    (fun n => C.embedding (some n) ⟨T, hT (some n)⟩) S hcompact (by
      intro ns hns y z hz hlim
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      let t (o : Option ℕ) : (P (o.map ns)).times :=
        ⟨T, C.subset_domain (o.map ns) (hT (o.map ns))⟩
      let y' : ∀ o, (P (o.map ns)).flow.Slice (t o) := fun o =>
        match o with
        | none => z₀
        | some k => y k
      have hy := ((hconv.comp_strictMono hns).pointConvergesWithin hI
        (fun o => hT (o.map ns)) hTJ y' hlim).1
      exact eventually_mem_parabolicNeighborhood_of_pointConverges
        (hconv.comp_strictMono hns) hTimes (fun o => x (o.map ns))
        (fun o => ⟨t o, y' o⟩) (pointConvergesWithin_subsequence hx hns)
        (pointConvergesWithin_empty hy) hA hm hp hbase₀ hbase₁
        (hns.tendsto_atTop.eventually hsourceBase) (hKmem z₀ hz₀))
  exact ⟨ε, hε, hevent.mono fun _ hn y z hz hd => hn y _ ⟨z, hz, rfl⟩ hd⟩

end RicciFlow.Bamler.Structure
