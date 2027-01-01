/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Sequences
import Mathlib.Topology.Connected.Basic

/-! # Approximation at a possibly multiple special root

Only the fixed degree and convergence of the evaluation at one test
point are used. No ordering of all roots and no simple-root condition
at the limit are needed.
-/

open Filter Polynomial Set
open scoped Topology

namespace MMPCheck

/-- The distance to the nearest root, to the power of the degree,
is bounded by the absolute value of the monic polynomial. -/
theorem root_power_le_eval (p : Polynomial ℂ) (hm : p.Monic) (hd : 0 < p.natDegree)
    (x : ℂ) : ∃ y : ℂ, p.IsRoot y ∧ ‖x - y‖ ^ p.natDegree ≤ ‖p.eval x‖ := by
  have hs : p.Splits := IsAlgClosed.splits _
  have hn : p.roots ≠ 0 := Multiset.card_pos.mp (hs.natDegree_eq_card_roots ▸ hd)
  obtain ⟨y, hy, hmin⟩ := Multiset.exists_min_image (fun z => ‖x - z‖) hn
  refine ⟨y, Polynomial.isRoot_of_mem_roots hy, ?_⟩
  have h := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun _ => ‖x - y‖) (fun z => ‖x - z‖) (fun _ _ => norm_nonneg _) hmin
  rw [hs.eval_eq_prod_roots_of_monic hm, Multiset.norm_prod_map, hs.natDegree_eq_card_roots]
  simpa only [Multiset.map_const', Multiset.prod_replicate] using h

/-- Approximate one root on a family over an arbitrary parameter filter.
All roots selected here are genuine roots of the respective polynomials. -/
theorem roots_tendsto_of_eval {ι : Type*} {l : Filter ι} (p : ι → Polynomial ℂ)
    {r : ℕ} (hr : 0 < r) (hm : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = r)
    (x : ℂ) (he : Tendsto (fun i => (p i).eval x) l (𝓝 0)) :
    ∃ y : ι → ℂ, (∀ i, (p i).IsRoot (y i)) ∧ Tendsto y l (𝓝 x) := by
  have h (i : ι) : ∃ y : ℂ, (p i).IsRoot y ∧ ‖x - y‖ ^ r ≤ ‖(p i).eval x‖ := by
    rw [← hd i]
    exact root_power_le_eval _ (hm i) (by rw [hd i]; exact hr) x
  choose y hy hle using h
  refine ⟨y, hy, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have h0 : Tendsto (fun i => ‖(p i).eval x‖) l (𝓝 0) := by simpa using he.norm
  filter_upwards [h0.eventually (gt_mem_nhds (pow_pos hε r))] with i hi
  rw [dist_comm, dist_eq_norm]
  exact lt_of_not_ge fun hge => (not_le_of_gt hi)
    ((pow_le_pow_left₀ hε.le hge r).trans (hle i))

/-- At a chosen exceptional base value, the primitive coordinate b need
only distinguish the desired x from other points of the same fiber.
Compactness can come from the monic equations for all coordinate generators.
The root lifting premise is imposed only along the good parameters u i. -/
theorem closure_of_lifted_roots {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {l : Filter ι} [l.NeBot]
    (t : X → Y) (b : X → ℂ) (ht : Continuous t) (hb : Continuous b)
    (x : X) (sep : ∀ a, t a = t x → b a = b x → a = x)
    (A K : Set X) (hk : IsCompact K)
    (u : ι → Y) (hu : Tendsto u l (𝓝 (t x)))
    (p : ι → Polynomial ℂ) {r : ℕ} (hr : 0 < r)
    (hm : ∀ i, (p i).Monic) (hd : ∀ i, (p i).natDegree = r)
    (he : Tendsto (fun i => (p i).eval (b x)) l (𝓝 0))
    (lift : ∀ i z, (p i).IsRoot z → ∃ a ∈ A ∩ K, t a = u i ∧ b a = z) :
    x ∈ closure A := by
  obtain ⟨y, hy, lim⟩ := roots_tendsto_of_eval p hr hm hd (b x) he
  have hc : IsClosed ((fun a => (t a, b a)) '' (K ∩ closure A)) :=
    ((hk.inter_right isClosed_closure).image (ht.prodMk hb)).isClosed
  have hx : (t x, b x) ∈ (fun a => (t a, b a)) '' (K ∩ closure A) := by
    apply hc.mem_of_tendsto (hu.prodMk_nhds lim)
    exact Eventually.of_forall fun i => by
      obtain ⟨a, ha, hta, hba⟩ := lift i (y i) (hy i)
      exact ⟨a, ⟨ha.2, subset_closure ha.1⟩, Prod.ext hta hba⟩
  obtain ⟨a, ha, e⟩ := hx
  have hax : a = x := sep a (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact hax ▸ ha.2

/-- Apply the previous result to the good open set in a finite normalization.
The primitive polynomial is allowed to have a multiple root at t x. -/
theorem closure_good_locus {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [FrechetUrysohnSpace Y]
    (t : X → Y) (b : X → ℂ) (ht : Continuous t) (hb : Continuous b)
    (proper : ∀ K : Set Y, IsCompact K → IsCompact (t ⁻¹' K))
    (x : X) (sep : ∀ a, t a = t x → b a = b x → a = x)
    (U : Set Y) (hu : t x ∈ closure U)
    (p : Y → Polynomial ℂ) {r : ℕ} (hr : 0 < r)
    (hm : ∀ i ∈ U, (p i).Monic) (hd : ∀ i ∈ U, (p i).natDegree = r)
    (he : ContinuousAt (fun i => (p i).eval (b x)) (t x))
    (root : (p (t x)).eval (b x) = 0)
    (lift : ∀ i ∈ U, ∀ z, (p i).IsRoot z → ∃ a, t a = i ∧ b a = z) :
    x ∈ closure (t ⁻¹' U) := by
  obtain ⟨u, hu', lim⟩ := mem_closure_iff_seq_limit.mp hu
  refine closure_of_lifted_roots t b ht hb x sep _ _
    (proper _ lim.isCompact_insert_range) u lim (p ∘ u) hr
    (fun i => hm _ (hu' i)) (fun i => hd _ (hu' i)) ?_ ?_
  · have h := he.tendsto.comp lim
    change Tendsto (fun i => (p (u i)).eval (b x)) atTop (𝓝 ((p (t x)).eval (b x))) at h
    rw [root] at h
    exact h
  · intro i z hz
    obtain ⟨a, ha, hba⟩ := lift _ (hu' i) z hz
    refine ⟨a, ?_, ha, hba⟩
    change t a ∈ U ∧ t a ∈ insert (t x) (range u)
    rw [ha]
    exact ⟨hu' i, mem_insert_of_mem _ (mem_range_self i)⟩

/-- The open locus may be selected separately for each pair of points. -/
theorem preconnected_of_pairwise_closures {X : Type*} [TopologicalSpace X]
    (h : ∀ x y : X, ∃ A : Set X, IsPreconnected A ∧ x ∈ closure A ∧ y ∈ closure A) :
    PreconnectedSpace X := by
  constructor
  apply isPreconnected_of_forall_pair
  intro x _ y _
  obtain ⟨A, hA, hx, hy⟩ := h x y
  exact ⟨closure A, subset_univ _, hx, hy, hA.closure⟩

end MMPCheck
