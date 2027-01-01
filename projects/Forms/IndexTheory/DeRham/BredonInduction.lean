import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Finset.Lattice.Prod

/-! # Bredon's induction principle for open subsets of `ℝⁿ`

The purely topological induction used in the proof of the de Rham theorem (Bredon, *Topology and
Geometry*, Lemma V.9.5; Lee, *Introduction to Smooth Manifolds*, 2nd ed., proof of Thm 18.14).

Let `E` be a finite-dimensional real normed space and `P` a property of open subsets of `E` such
that (a) `P U` for every convex open `U`; (b) `P U → P V → P (U ⊓ V) → P (U ⊔ V)`; (c) `P` passes
to unions of sequences of pairwise disjoint open sets. Then `P W` for every open `W`
(`bredon_induction`).

Proof: (1) by (a) and (b), `P` holds for finite unions of convex open sets
(`prop_finset_sup_of_convex`, induction on the number of sets, quantified over all finite
families); (2) for `W ≠ E`, with `f x = ‖x‖ + dist(x, Wᶜ)⁻¹`, the compact pieces
`{n ≤ f ≤ n + 1}` are covered by finite unions `U n` of balls inside `W ∩ f⁻¹(n - ½, n + 3⁄2)`
(`exists_seq_isFinConvexUnion`); `U n` and `U m` are disjoint for `m ≥ n + 2`, so the even
and odd unions, and their intersection `⨆ n, U n ⊓ U (n + 1)`, are disjoint unions of sets
satisfying `P` (`prop_iSup_of_disjoint_of_two_le`); conclude with (c) and (b).
-/

open Set TopologicalSpace Metric Function

namespace IndexTheory.DeRham

section Combinatorics

variable {X : Type*} [TopologicalSpace X]

/-- The even/odd step of the induction: if consecutive pieces of a sequence of open sets are the
only ones that may meet, then `P` passes from the pieces and consecutive overlaps to the union. -/
theorem prop_iSup_of_disjoint_of_two_le (P : Opens X → Prop)
    (hunion : ∀ U V : Opens X, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hdisj : ∀ U : ℕ → Opens X, Pairwise (Disjoint on U) → (∀ i, P (U i)) → P (⨆ i, U i))
    (U : ℕ → Opens X) (hsep : ∀ n m, n + 2 ≤ m → Disjoint (U n) (U m))
    (hP : ∀ n, P (U n)) (hP' : ∀ n, P (U n ⊓ U (n + 1))) : P (⨆ n, U n) := by
  have hsep' : ∀ n m, n + 2 ≤ m ∨ m + 2 ≤ n → Disjoint (U n) (U m) := by
    rintro n m (h | h)
    · exact hsep n m h
    · exact (hsep m n h).symm
  have hev : P (⨆ n, U (2 * n)) :=
    hdisj _ (fun n m hnm => hsep' (2 * n) (2 * m) (by omega)) fun n => hP _
  have hod : P (⨆ n, U (2 * n + 1)) :=
    hdisj _ (fun n m hnm => hsep' (2 * n + 1) (2 * m + 1) (by omega)) fun n => hP _
  have hint : P (⨆ n, U n ⊓ U (n + 1)) := by
    refine hdisj _ (fun n m hnm => ?_) hP'
    rcases Nat.lt_or_gt_of_ne hnm with h | h
    · exact (hsep n (m + 1) (by omega)).mono inf_le_left inf_le_right
    · exact (hsep m (n + 1) (by omega)).symm.mono inf_le_right inf_le_left
  have heq1 : (⨆ n, U (2 * n)) ⊓ (⨆ n, U (2 * n + 1)) = ⨆ n, U n ⊓ U (n + 1) := by
    apply le_antisymm
    · rw [iSup_inf_eq]
      refine iSup_le fun n => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun m => ?_
      rcases (by omega : m = n ∨ m + 1 = n ∨ (2 * n + 2 ≤ 2 * m + 1 ∨ 2 * m + 1 + 2 ≤ 2 * n))
        with rfl | rfl | h
      · exact le_iSup (fun j => U j ⊓ U (j + 1)) (2 * m)
      · rw [inf_comm]
        refine le_iSup_of_le (2 * m + 1) (le_of_eq ?_)
        congr 2
      · rw [(hsep' _ _ h).eq_bot]
        exact bot_le
    · refine iSup_le fun j => ?_
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · exact inf_le_inf (le_iSup (fun n => U (2 * n)) k) (le_iSup (fun n => U (2 * n + 1)) k)
      · rw [inf_comm]
        refine inf_le_inf (le_iSup_of_le (k + 1) (le_of_eq ?_))
          (le_iSup (fun n => U (2 * n + 1)) k)
        congr 1
  have heq2 : (⨆ n, U (2 * n)) ⊔ (⨆ n, U (2 * n + 1)) = ⨆ n, U n := by
    apply le_antisymm
    · exact sup_le (iSup_le fun n => le_iSup U _) (iSup_le fun n => le_iSup U _)
    · refine iSup_le fun j => ?_
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · exact le_sup_of_le_left (le_iSup (fun n => U (2 * n)) k)
      · exact le_sup_of_le_right (le_iSup (fun n => U (2 * n + 1)) k)
  have h := hunion _ _ hev hod (heq1 ▸ hint)
  rwa [heq2] at h

end Combinatorics

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `U` is a finite union of convex open sets. -/
def IsFinConvexUnion (U : Opens E) : Prop :=
  ∃ s : Finset (Opens E), (∀ V ∈ s, Convex ℝ (V : Set E)) ∧ s.sup id = U

theorem IsFinConvexUnion.inf {U V : Opens E} (hU : IsFinConvexUnion U)
    (hV : IsFinConvexUnion V) : IsFinConvexUnion (U ⊓ V) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hU
  obtain ⟨t, ht, rfl⟩ := hV
  refine ⟨(s ×ˢ t).image (fun p => p.1 ⊓ p.2), ?_, ?_⟩
  · intro W hW
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hW
    rw [Finset.mem_product] at hp
    show Convex ℝ ((p.1 ⊓ p.2 : Opens E) : Set E)
    rw [Opens.coe_inf]
    exact (hs _ hp.1).inter (ht _ hp.2)
  · rw [Finset.sup_image, Finset.sup_inf_sup]
    rfl

/-- Step one: by (a) and (b), `P` holds for finite unions of convex open sets. -/
theorem prop_finset_sup_of_convex (P : Opens E → Prop)
    (hconv : ∀ U : Opens E, Convex ℝ (U : Set E) → P U)
    (hunion : ∀ U V : Opens E, P U → P V → P (U ⊓ V) → P (U ⊔ V)) :
    ∀ (n : ℕ) (s : Finset (Opens E)), s.card ≤ n → (∀ V ∈ s, Convex ℝ (V : Set E)) →
      P (s.sup id) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hs), Finset.sup_empty]
    exact hconv ⊥ (by rw [Opens.coe_bot]; exact convex_empty)
  | succ n ih =>
    intro s hs hs'
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ih ∅ (by simp) (by simp)
    · have hcard : (s.erase a).card ≤ n := by
        rw [Finset.card_erase_of_mem ha]
        omega
      have hconv' : ∀ V ∈ s.erase a, Convex ℝ (V : Set E) :=
        fun V hV => hs' V (Finset.mem_of_mem_erase hV)
      rw [← Finset.insert_erase ha, Finset.sup_insert]
      refine hunion _ _ (hconv a (hs' a ha)) (ih _ hcard hconv') ?_
      have heq : a ⊓ (s.erase a).sup id = ((s.erase a).image (fun b => a ⊓ b)).sup id := by
        rw [Finset.sup_image, Finset.sup_inf_distrib_left]
        rfl
      rw [id, heq]
      refine ih _ (Finset.card_image_le.trans hcard) ?_
      intro V hV
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hV
      show Convex ℝ ((a ⊓ b : Opens E) : Set E)
      rw [Opens.coe_inf]
      exact (hs' a ha).inter (hconv' b hb)

theorem prop_of_isFinConvexUnion (P : Opens E → Prop)
    (hconv : ∀ U : Opens E, Convex ℝ (U : Set E) → P U)
    (hunion : ∀ U V : Opens E, P U → P V → P (U ⊓ V) → P (U ⊔ V)) {U : Opens E}
    (hU : IsFinConvexUnion U) : P U := by
  obtain ⟨s, hs, rfl⟩ := hU
  exact prop_finset_sup_of_convex P hconv hunion s.card s le_rfl hs

/-- A compact subset of an open set is covered by a finite union of convex open subsets. -/
theorem exists_isFinConvexUnion_of_isCompact {K : Set E} (hK : IsCompact K) (O : Opens E)
    (hKO : K ⊆ O) : ∃ U : Opens E, IsFinConvexUnion U ∧ K ⊆ U ∧ U ≤ O := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun i : {V : Opens E // Convex ℝ (V : Set E) ∧ V ≤ O} => ((i.1 : Opens E) : Set E))
    (fun i => i.1.isOpen) (by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp O.isOpen x (hKO hx)
      exact mem_iUnion.mpr ⟨⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, convex_ball x ε, hball⟩,
        Metric.mem_ball_self hε⟩)
  refine ⟨(t.image Subtype.val).sup id, ⟨t.image Subtype.val, ?_, rfl⟩, ?_, ?_⟩
  · intro V hV
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hV
    exact i.2.1
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hi)) hxi
  · refine Finset.sup_le fun V hV => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hV
    exact i.2.2

end Convex

section Exhaustion

variable {E : Type*} [NormedAddCommGroup E]

/-- The exhaustion function `x ↦ ‖x‖ + dist(x, Wᶜ)⁻¹` of a set `W`. -/
noncomputable def exhaustFun (W : Set E) (x : E) : ℝ :=
  ‖x‖ + (infDist x Wᶜ)⁻¹

theorem exhaustFun_nonneg (W : Set E) (x : E) : 0 ≤ exhaustFun W x :=
  add_nonneg (norm_nonneg x) (inv_nonneg.mpr infDist_nonneg)

theorem infDist_compl_pos {W : Set E} (hW : IsOpen W) (hne : Wᶜ.Nonempty) {x : E}
    (hx : x ∈ W) : 0 < infDist x Wᶜ :=
  (hW.isClosed_compl.notMem_iff_infDist_pos hne).mp fun h => h hx

theorem continuousOn_exhaustFun {W : Set E} (hW : IsOpen W) (hne : Wᶜ.Nonempty) :
    ContinuousOn (exhaustFun W) W :=
  continuous_norm.continuousOn.add ((continuous_infDist_pt _).continuousOn.inv₀ fun _ hx =>
    (infDist_compl_pos hW hne hx).ne')

theorem mem_of_inv_le_infDist {W : Set E} {C : ℝ} (hC : 0 < C) {x : E}
    (hx : C⁻¹ ≤ infDist x Wᶜ) : x ∈ W := by
  by_contra h
  have h0 : infDist x Wᶜ = 0 := infDist_zero_of_mem h
  have h1 : 0 < C⁻¹ := inv_pos.mpr hC
  linarith

/-- The compact piece `{x ∈ W | n ≤ f x ≤ n + 1}` of the exhaustion, written so that its
compactness is visible. -/
def exhaustPiece (W : Set E) (n : ℕ) : Set E :=
  (closedBall (0 : E) ((n : ℝ) + 1) ∩ {x | ((n : ℝ) + 1)⁻¹ ≤ infDist x Wᶜ}) ∩
    exhaustFun W ⁻¹' Icc (n : ℝ) (n + 1)

theorem isCompact_exhaustPiece [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W : Set E} (hW : IsOpen W)
    (hne : Wᶜ.Nonempty) (n : ℕ) : IsCompact (exhaustPiece W n) := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hLc : IsClosed (closedBall (0 : E) ((n : ℝ) + 1) ∩
      {x | ((n : ℝ) + 1)⁻¹ ≤ infDist x Wᶜ}) :=
    isClosed_closedBall.inter (isClosed_le continuous_const (continuous_infDist_pt _))
  have hLK : IsCompact (closedBall (0 : E) ((n : ℝ) + 1) ∩
      {x | ((n : ℝ) + 1)⁻¹ ≤ infDist x Wᶜ}) :=
    (isCompact_closedBall 0 _).inter_right
      (isClosed_le continuous_const (continuous_infDist_pt _))
  have hLW : closedBall (0 : E) ((n : ℝ) + 1) ∩ {x | ((n : ℝ) + 1)⁻¹ ≤ infDist x Wᶜ} ⊆ W :=
    fun x hx => mem_of_inv_le_infDist hpos hx.2
  exact hLK.of_isClosed_subset
    (((continuousOn_exhaustFun hW hne).mono hLW).preimage_isClosed_of_isClosed hLc isClosed_Icc)
    inter_subset_left

theorem exhaustPiece_subset {W : Set E} (n : ℕ) :
    exhaustPiece W n ⊆ W ∩ exhaustFun W ⁻¹' Ioo ((n : ℝ) - 1 / 2) (n + 3 / 2) := by
  intro x hx
  have h1 : (n : ℝ) ≤ exhaustFun W x := hx.2.1
  have h2 : exhaustFun W x ≤ n + 1 := hx.2.2
  exact ⟨mem_of_inv_le_infDist (by positivity) hx.1.2, by linarith, by linarith⟩

theorem mem_exhaustPiece_floor {W : Set E} (hW : IsOpen W) (hne : Wᶜ.Nonempty) {x : E}
    (hx : x ∈ W) : x ∈ exhaustPiece W ⌊exhaustFun W x⌋₊ := by
  have h1 : (⌊exhaustFun W x⌋₊ : ℝ) ≤ exhaustFun W x := Nat.floor_le (exhaustFun_nonneg W x)
  have h2 : exhaustFun W x < ⌊exhaustFun W x⌋₊ + 1 := Nat.lt_floor_add_one _
  have hd := infDist_compl_pos hW hne hx
  have hinv : 0 ≤ (infDist x Wᶜ)⁻¹ := inv_nonneg.mpr hd.le
  have hf : exhaustFun W x = ‖x‖ + (infDist x Wᶜ)⁻¹ := rfl
  refine ⟨⟨?_, ?_⟩, h1, h2.le⟩
  · rw [mem_closedBall, dist_zero_right]
    linarith [norm_nonneg x]
  · show ((⌊exhaustFun W x⌋₊ : ℝ) + 1)⁻¹ ≤ infDist x Wᶜ
    exact inv_le_of_inv_le₀ hd (by linarith [norm_nonneg x])

/-- Step two: an open set with nonempty complement is the union of a sequence of finite unions
of convex open sets, any two of which are disjoint unless their indices are adjacent. -/
theorem exists_seq_isFinConvexUnion [NormedSpace ℝ E] [FiniteDimensional ℝ E] (W : Opens E)
    (hne : (W : Set E)ᶜ.Nonempty) :
    ∃ U : ℕ → Opens E, (∀ n, IsFinConvexUnion (U n)) ∧
      (∀ n m, n + 2 ≤ m → Disjoint (U n) (U m)) ∧ ⨆ n, U n = W := by
  let O : ℕ → Opens E := fun n =>
    ⟨(W : Set E) ∩ exhaustFun (W : Set E) ⁻¹' Ioo ((n : ℝ) - 1 / 2) (n + 3 / 2),
      (continuousOn_exhaustFun W.isOpen hne).isOpen_inter_preimage W.isOpen isOpen_Ioo⟩
  have hU : ∀ n, ∃ U : Opens E, IsFinConvexUnion U ∧ exhaustPiece (W : Set E) n ⊆ U ∧
      U ≤ O n := fun n =>
    exists_isFinConvexUnion_of_isCompact (isCompact_exhaustPiece W.isOpen hne n) (O n)
      (exhaustPiece_subset n)
  choose U hUfin hKU hUO using hU
  refine ⟨U, hUfin, fun n m hnm => ?_, ?_⟩
  · refine Disjoint.mono (hUO n) (hUO m) ?_
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := Opens.mem_inf.mp hx
    have h3 : (n : ℝ) + 2 ≤ m := by exact_mod_cast hnm
    exfalso
    linarith [h1.2, h2.1]
  · apply le_antisymm
    · exact iSup_le fun n => (hUO n).trans fun x hx => hx.1
    · intro x hx
      exact Opens.mem_iSup.mpr ⟨_, hKU _ (mem_exhaustPiece_floor W.isOpen hne hx)⟩

end Exhaustion

/-- **Bredon's induction principle** (Bredon, *Topology and Geometry*, Lemma V.9.5): a property
of open subsets of a finite-dimensional real normed space that holds for convex open sets, is
inherited by `U ∪ V` from `U`, `V`, `U ∩ V`, and by countable disjoint unions from their members,
holds for every open set. -/
theorem bredon_induction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Opens E → Prop)
    (hconv : ∀ U : Opens E, Convex ℝ (U : Set E) → P U)
    (hunion : ∀ U V : Opens E, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hdisj : ∀ U : ℕ → Opens E, Pairwise (Disjoint on U) → (∀ i, P (U i)) → P (⨆ i, U i))
    (W : Opens E) : P W := by
  rcases (W : Set E)ᶜ.eq_empty_or_nonempty with hW | hW
  · have hWtop : W = ⊤ := Opens.ext (by rw [Opens.coe_top]; exact compl_empty_iff.mp hW)
    rw [hWtop]
    exact hconv ⊤ (by rw [Opens.coe_top]; exact convex_univ)
  · obtain ⟨U, hUfin, hsep, hUW⟩ := exists_seq_isFinConvexUnion W hW
    rw [← hUW]
    exact prop_iSup_of_disjoint_of_two_le P hunion hdisj U hsep
      (fun n => prop_of_isFinConvexUnion P hconv hunion (hUfin n))
      (fun n => prop_of_isFinConvexUnion P hconv hunion ((hUfin n).inf (hUfin (n + 1))))

end IndexTheory.DeRham
