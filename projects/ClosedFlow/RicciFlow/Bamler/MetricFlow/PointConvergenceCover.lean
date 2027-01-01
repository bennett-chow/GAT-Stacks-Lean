/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood
import RicciFlow.Topology.IntervalAdmission
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodCenters
import RicciFlow.Combinatorics.SetFamily.FinitePacking

/-! # Finite covers of full metric flows pass to prescribed limit sets

Bamler III, arXiv:2009.03243v2, `Lem_pass_covering_limit`. The original
space-time points and arbitrary prescribed source sets are retained, including
terminal nonpole points. Source covering centers need not converge or belong
to the prescribed sets. Source radius r/8 becomes target radius r with the
same cardinal bound; target centers belong to the inner limit set.

Only point convergence, conull correspondence windows and actual compact-
interval time-domain admission enter. Pair-convergence specializations remain
in Structure, with their old public contracts unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology NNReal
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}

private theorem mem_of_center_eq {I' : Set ℝ} (F : MetricFlow.{u} I')
    {x₁ x₂ y : F.SpaceTime} {A Tm Tp : ℝ≥0} (heq : x₁ = x₂)
    (hb₁ : (x₁.time : ℝ) - Tm ∈ I') (hb₂ : (x₂.time : ℝ) - Tm ∈ I')
    (hy : y ∈ F.parabolicNeighborhood x₁ A Tm Tp hb₁) :
    y ∈ F.parabolicNeighborhood x₂ A Tm Tp hb₂ := by
  subst x₂
  exact hy

/-- Uniform finite source covers at radius r/8 give a limit cover at radius r,
with the same cardinal bound and centers in the prescribed limit set. Source
time admission for recentering is derived from actual compact-interval admission.
No retained-time membership or convergent covering centers are assumed. -/
theorem exists_finset_parabolicNeighborhood_cover_of_convergent_source_covers
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (hadmit : ∀ a b, Icc a b ⊆ I none → ∀ᶠ n in atTop, Icc a b ⊆ I (some n))
    (S : ∀ o, Set (F o).SpaceTime) (N : ℕ) {r : ℝ≥0} (hr : 0 < r)
    (hbase : ∀ z ∈ S none, (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none)
    (happrox : ∀ z ∈ S none, ∃ x : ∀ o, (F o).SpaceTime,
      x none = z ∧ C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ ∧
        ∀ᶠ n in atTop, x (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (F (some n)).SpaceTime,
      c.card ≤ N ∧ ∀ z ∈ S (some n), ∃ p ∈ c,
        ∃ hb : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood p (r / 8)
            ((r / 8) ^ 2) ((r / 8) ^ 2) hb) :
    ∃ c : Finset (F none).SpaceTime, (c : Set _) ⊆ S none ∧ c.card ≤ N ∧
      ∀ z ∈ S none, ∃ p ∈ c,
        ∃ hb : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none,
          z ∈ (F none).parabolicNeighborhood p r (r ^ 2) (r ^ 2) hb := by
  classical
  have hhalf : 0 < r / 2 := by positivity
  have hquarter : 0 < r / 4 := by positivity
  have hquarterhalf : r / 4 < r / 2 := by
    exact div_lt_div_of_pos_left hr (by norm_num) (by norm_num)
  have hquarterr : r / 4 < r := div_lt_self hr (by norm_num)
  have hhalfr : r / 2 ≤ r := (div_lt_self hr (by norm_num)).le
  have hbHalf (z : (F none).SpaceTime) (hz : z ∈ S none) :
      (z.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I none := by
    apply hTimes.out (hbase z hz) z.time.2
    refine ⟨sub_le_sub_left ?_ _, sub_le_self _ ((r / 2) ^ 2).coe_nonneg⟩
    exact_mod_cast pow_le_pow_left₀ (zero_le : (0 : ℝ≥0) ≤ r / 2) hhalfr 2
  let B (z : (F none).SpaceTime) : Set (F none).SpaceTime := {y |
    ∃ hb : (z.time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I none,
      y ∈ (F none).parabolicNeighborhood z (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2) hb}
  let V (z : (F none).SpaceTime) : Set (F none).SpaceTime := {y |
    ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none,
      y ∈ (F none).parabolicNeighborhood z r (r ^ 2) (r ^ 2) hb}
  have hself (z : (F none).SpaceTime) (hz : z ∈ S none) : z ∈ B z :=
    ⟨hbHalf z hz, (F none).mem_parabolicNeighborhood_self z _ _ _ hhalf _⟩
  have hbound (q : Finset (F none).SpaceTime) (hqS : (q : Set _) ⊆ S none)
      (hqB : (q : Set _).PairwiseDisjoint B) : q.card ≤ N := by
    by_contra hbad
    have hcard : N < q.card := Nat.lt_of_not_ge hbad
    choose x hx0 hxconv hxmem using fun i : q => happrox i.1 (hqS i.2)
    have hbSource (i : q) : ∀ᶠ n in atTop,
        ((x i (some n)).time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ I (some n) := by
      apply Set.eventually_sub_mem_of_compact_interval_admission hTimes hadmit
        (((C.pointConvergesWithin_iff _ _ _).mp (hxconv i)).1)
        (x i none).time.2 (M := (r ^ 2 : ℝ≥0))
      · simpa only [hx0 i] using hbase i.1 (hqS i.2)
      · exact_mod_cast sq_pos_of_pos hquarter
      · exact_mod_cast (sq_lt_sq₀ (zero_le : (0 : ℝ≥0) ≤ r / 4)
          (zero_le : (0 : ℝ≥0) ≤ r)).mpr hquarterr
    have hcollision : ∀ᶠ n in atTop, ∃ i j : q, i ≠ j ∧
        ∃ hb : ((x i (some n)).time : ℝ) - ((r / 4) ^ 2 : ℝ≥0) ∈ I (some n),
          x j (some n) ∈ (F (some n)).parabolicNeighborhood (x i (some n))
            (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) hb := by
      filter_upwards [hcover, eventually_all.mpr hxmem, eventually_all.mpr hbSource]
        with n hn hmem hb
      obtain ⟨c, hc, hcov⟩ := hn
      choose f hf hbf hmf using fun i : q => hcov (x i (some n)) (hmem i)
      let f' (i : q) : c := ⟨f i, hf i⟩
      have hni : ¬ Function.Injective f' := by
        intro hi
        have hh := Fintype.card_le_of_injective f' hi
        simp only [Fintype.card_coe] at hh
        exact (not_le_of_gt hcard) (hh.trans hc)
      simp only [Function.Injective] at hni
      push Not at hni
      obtain ⟨i, j, hij, hne⟩ := hni
      have hfeq : f i = f j := congrArg Subtype.val hij
      have hjmem : x j (some n) ∈ (F (some n)).parabolicNeighborhood (f i)
          (r / 8) ((r / 8) ^ 2) ((r / 8) ^ 2) (hbf i) := by
        exact mem_of_center_eq (F (some n)) hfeq.symm (hbf j) (hbf i) (hmf j)
      refine ⟨i, j, hne, hb i, ?_⟩
      apply (F (some n)).parabolicNeighborhood_subset_reverse_of_le
        (x i (some n)) (f i) (r / 8) ((r / 8) ^ 2) ((r / 8) ^ 2)
        (r / 4) ((r / 4) ^ 2) ((r / 4) ^ 2) ?_ ?_ ?_ (hbf i) (hb i) (hmf i) hjmem
      all_goals norm_num [div_pow]; nlinarith [sq_nonneg r]
    obtain ⟨i, hi⟩ := frequently_exists.mp hcollision.frequently
    obtain ⟨j, hj⟩ := frequently_exists.mp hi
    have hne : i ≠ j := hj.exists.choose_spec.1
    have hbLimit : ((x i none).time : ℝ) - ((r / 2) ^ 2 : ℝ≥0) ∈ I none := by
      simpa only [hx0 i] using hbHalf i.1 (hqS i.2)
    have hlim := mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem
      hC hTimes (x i) (x j) (hxconv i) (hxconv j) hquarterhalf
      ((sq_lt_sq₀ (zero_le : (0 : ℝ≥0) ≤ r / 4)
        (zero_le : (0 : ℝ≥0) ≤ r / 2)).mpr hquarterhalf)
      (pow_le_pow_left₀ (zero_le : (0 : ℝ≥0) ≤ r / 4) hquarterhalf.le 2)
      hbLimit (hj.mono fun _ hh => hh.2)
    have hjB : j.1 ∈ B i.1 := by
      refine ⟨hbHalf i.1 (hqS i.2), ?_⟩
      have hh := mem_of_center_eq (F none) (hx0 i) hbLimit
        (hbHalf i.1 (hqS i.2)) hlim
      simpa only [hx0 j] using hh
    exact (disjoint_left.mp (hqB i.2 j.2 (Subtype.val_injective.ne hne)))
      hjB (hself j.1 (hqS j.2))
  have henlarge (z : (F none).SpaceTime) (_hz : z ∈ S none)
      (y : (F none).SpaceTime) (hy : y ∈ S none) (hinter : (B z ∩ B y).Nonempty) :
      z ∈ V y := by
    obtain ⟨w, ⟨hbz, hwz⟩, ⟨hby, hwy⟩⟩ := hinter
    refine ⟨hbase y hy, (F none).mem_parabolicNeighborhood_of_overlap_of_le
      z y (r / 2) (r / 2) ((r / 2) ^ 2) ((r / 2) ^ 2)
      ((r / 2) ^ 2) ((r / 2) ^ 2) r (r ^ 2) (r ^ 2)
      ?_ ?_ ?_ hbz hby (hbase y hy) ⟨w, hwz, hwy⟩⟩
    all_goals norm_num [div_pow] <;> nlinarith [sq_nonneg r]
  obtain ⟨c, hcS, _, hcN, hc⟩ := exists_finset_cover_of_pairwiseDisjoint_card_le
    (S none) B V N (fun z hz => ⟨z, hself z hz⟩) hbound henlarge
  refine ⟨c, hcS, hcN, ?_⟩
  intro z hz
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hc hz)
  obtain ⟨hpc, hzp⟩ := mem_iUnion.mp hp
  exact ⟨p, hpc, hzp⟩

/-- Finite covers on the outer original-source neighborhoods give a cover of
an arbitrary prescribed limit set inside the inner terminal neighborhood.
All target covering centers lie in that set AND in the inner neighborhood.
The same cardinal bound is retained, with source radius r/8 and target radius r. -/
theorem exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (hadmit : ∀ a b, Icc a b ⊆ I none → ∀ᶠ n in atTop, Icc a b ⊆ I (some n))
    (x : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hfixed : ∀ n, ((x (some n)).time : ℝ) = (x none).time)
    (htop : ∀ n, IsGreatest (I (some n)) ((x (some n)).time : ℝ))
    {A₀ A₁ m₀ m₁ r : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hr : 0 < r)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none)
    (hdeep : ((x none).time : ℝ) - m₀ - (r ^ 2 : ℝ≥0) ∈ I none)
    (S : ∀ o, Set (F o).SpaceTime) (N : ℕ)
    (happrox : ∀ z ∈ S none, ∃ y : ∀ o, (F o).SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (F (some n)).SpaceTime,
      c.card ≤ N ∧ ∀ z ∈ S (some n),
        ∀ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ I (some n),
              z ∈ (F (some n)).parabolicNeighborhood p (r / 8)
                ((r / 8) ^ 2) ((r / 8) ^ 2) hp) :
    ∃ c : Finset (F none).SpaceTime,
      (c : Set _) ⊆ S none ∩ (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ ∧
      c.card ≤ N ∧ ∀ z ∈ S none ∩
        (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀,
        ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none,
          z ∈ (F none).parabolicNeighborhood p r (r ^ 2) (r ^ 2) hp := by
  let U : ∀ o, Set (F o).SpaceTime := fun o => match o with
    | none => S none ∩ (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀
    | some n => {z | z ∈ S (some n) ∧
        ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb}
  have hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ I (some n) := by
    let b : ℝ := (x none).time - m₁
    have hb : Icc b b ⊆ I none := by
      intro t ht
      have htb : t = b := le_antisymm ht.2 ht.1
      subst t
      exact hbase₁
    filter_upwards [hadmit b b hb] with n hn
    rw [hfixed n]
    exact hn ⟨le_rfl, le_rfl⟩
  apply exists_finset_parabolicNeighborhood_cover_of_convergent_source_covers
    hC hTimes hadmit U N hr
  · intro z hz
    apply hTimes.out hdeep z.time.2
    have hl : ((x none).time : ℝ) - m₀ ≤ (z.time : ℝ) := hz.2.1
    exact ⟨sub_le_sub_right hl _, sub_le_self _ (r ^ 2).coe_nonneg⟩
  · intro z hz
    obtain ⟨y, hy0, hy, hymem⟩ := happrox z hz.1
    refine ⟨y, hy0, hy, ?_⟩
    have hup : ∀ᶠ n in atTop, ((y (some n)).time : ℝ) ≤ (x (some n)).time + (0 : ℝ≥0) :=
      Eventually.of_forall fun n => by simpa using (htop n).2 (y (some n)).time.2
    have he := eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
      hC hTimes x y hx hy hA hm hbase₀ hbase₁ hsourceBase hup
      (by simpa only [hy0] using hz.2)
    exact hymem.and he
  · filter_upwards [hcover] with n hn
    obtain ⟨c, hc, hcov⟩ := hn
    refine ⟨c, hc, ?_⟩
    intro z hz
    obtain ⟨hb, hmem⟩ := hz.2
    exact hcov z hz.1 hb hmem

end Bamler.MetricFlow.Correspondence
