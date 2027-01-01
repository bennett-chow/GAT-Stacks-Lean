/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

/-! # Length control and continuation along a spatial parameter interval -/
noncomputable section
open Set Filter Topology
open scoped Topology NNReal
namespace BryantBlueprint

/-- A uniform local metric bound along a real interval controls both
endpoints with exactly the same constant. -/
theorem dist_le_of_local_interval_bound {X : Type*} [PseudoMetricSpace X]
    {a b L : ℝ} (hab : a ≤ b) (f : ℝ → X)
    (hlocal : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝[Icc a b] t, ∀ x ∈ U ∩ Icc a b, ∀ y ∈ U ∩ Icc a b,
      dist (f x) (f y) ≤ L * |x - y|) :
    dist (f a) (f b) ≤ L * (b - a) := by
  classical
  choose U hU hdist using fun t : Icc a b => hlocal t t.2
  have hsub (t : Icc a b) : ((↑) : Icc a b → ℝ) ⁻¹' U t ∈ 𝓝 t :=
    (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt.tendsto,
      Eventually.of_forall (fun x : Icc a b => x.2)⟩) (hU t)
  choose V hVU hV hp using fun t => mem_nhds_iff.mp (hsub t)
  obtain ⟨q, hq₀, hm, ⟨N, hN⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hV
    (fun t _ => mem_iUnion.mpr ⟨t, hp t⟩)
  have hstep (k : ℕ) :
      dist (f (q k)) (f (q (k+1))) ≤ L * ((q (k+1) : ℝ) - q k) := by
    obtain ⟨i, hi⟩ := hcov k
    have hk := hm (Nat.le_succ k)
    have h₁ := hVU i (hi (left_mem_Icc.mpr hk))
    have h₂ := hVU i (hi (right_mem_Icc.mpr hk))
    rw [← abs_of_nonneg (sub_nonneg.mpr (show (q k : ℝ) ≤ q (k+1) from hk)), abs_sub_comm]
    exact hdist i _ ⟨h₁, (q k).2⟩ _ ⟨h₂, (q (k+1)).2⟩
  have hbound (k : ℕ) : dist (f (q 0)) (f (q k)) ≤ L * ((q k : ℝ) - q 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (dist_triangle _ (f (q k)) _).trans ((add_le_add ih (hstep k)).trans_eq
        (by ring))
  simpa only [hq₀, hN N le_rfl] using hbound N

/-- To propagate through a path parameter interval it suffices to close its
first possible point of failure. Openness ensures the first failure is attained. -/
theorem Icc_subset_of_no_first_failure {a b : ℝ} {A : Set ℝ} (hA : IsOpen A) (ha : a ∈ A)
    (hcontinue : ∀ t ∈ Ioc a b, Ico a t ⊆ A → t ∈ A) : Icc a b ⊆ A := by
  intro x hx
  by_contra hn
  have hK : IsCompact (Icc a b ∩ Aᶜ) := isCompact_Icc.inter_right hA.isClosed_compl
  obtain ⟨t, ht, hleast⟩ := hK.exists_isLeast ⟨x, hx, hn⟩
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun h => ht.2 (h ▸ ha))
  apply ht.2 (hcontinue t ⟨hat, ht.1.2⟩ ?_)
  intro y hy
  by_contra hy'
  exact hy.2.not_ge (hleast ⟨⟨hy.1, hy.2.le.trans ht.1.2⟩, hy'⟩)

end BryantBlueprint
