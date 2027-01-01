/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.RefinementResidual
import HarmonicMaps.Analysis.Normed.RelativeBallCover
import HarmonicMaps.Analysis.Normed.FiniteCenterPacking
import HarmonicMaps.QuantitativeStratification.StratumRefinement

/-!
# Actual finite-cutoff routing through a fixed-parent F forest

The target is merely a subset of the original unit ball. Full local marker sets
are retained, while only recursive E/F balls meeting the fixed target become
labels. An initial root smaller than the test threshold is charged to the
separate outer root inventory. No all-scale residual or rectifiability claim
is made here.
-/

section

open Set Metric MeasureTheory DeGiorgi Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi

private theorem finiteCutoffForest_countable_generation {V : Type*}
    (children : V → Set V) (hc : ∀ v, (children v).Countable)
    (n : ℕ) (root : V) :
    (refinementMarkers children (id : V → V) (fun _ => ∅) n root).Countable := by
  induction n generalizing root with
  | zero =>
      simpa only [refinementMarkers, id_eq] using (countable_singleton root)
  | succ n ih =>
      simpa only [refinementMarkers, empty_union] using
        (hc root).biUnion (fun v _ => ih v)

private theorem finiteCutoffForest_reachable_stop {V : Type*}
    (children : V → Set V) (r : V → ℝ) (Active Stop : V → Prop)
    {q ell : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hell : 0 < ell)
    (hactive : ∀ v, Active v → ell < r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ q * r v)
    (hstep : ∀ v, Active v → Stop v ∨ ∃ w ∈ children v, Active w)
    (root : V) (hroot : Active root) :
    ∃ n w, w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root ∧
      Active w ∧ Stop w := by
  classical
  by_contra hnone
  have havoid : ∀ m w,
      w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) m root →
        Active w → ¬ Stop w := by
    intro m w hw ha hs
    exact hnone ⟨m, w, hw, ha, hs⟩
  have hlim : Tendsto (fun n : ℕ => q ^ n * r root) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (r root)
  have hdesc' (n : ℕ) : ∃ w,
      w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root ∧
      Active w ∧ r w ≤ q ^ n * r root := by
    -- The induction only visits active states; the strengthened predicate
    -- avoids asking for any assertion about unrelated inactive descendants.
    have aux (m : ℕ) (v : V) (hv : Active v)
        (avoid : ∀ j w,
          w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) j v →
            Active w → ¬ Stop w) :
        ∃ w, w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) m v ∧
          Active w ∧ r w ≤ q ^ m * r v := by
      induction m generalizing v with
      | zero =>
          exact ⟨v, by simp only [refinementMarkers, id_eq, mem_singleton_iff], hv,
            by simp only [pow_zero, one_mul, le_refl]⟩
      | succ m ih =>
          rcases hstep v hv with hs | ⟨w, hw, ha⟩
          · exact False.elim (avoid 0 v (by
              simp only [refinementMarkers, id_eq, mem_singleton_iff]) hv hs)
          · have haw : ∀ j z,
                z ∈ refinementMarkers children (id : V → V) (fun _ => ∅) j w →
                  Active z → ¬ Stop z := by
              intro j z hz
              exact avoid (j + 1) z (Or.inr (mem_iUnion₂.mpr ⟨w, hw, hz⟩))
            obtain ⟨z, hz, ha', hrz⟩ := ih w ha haw
            refine ⟨z, Or.inr (mem_iUnion₂.mpr ⟨w, hw, hz⟩), ha', ?_⟩
            calc
              r z ≤ q ^ m * r w := hrz
              _ ≤ q ^ m * (q * r v) :=
                mul_le_mul_of_nonneg_left (hshrink v w hw) (pow_nonneg hq m)
              _ = q ^ (m + 1) * r v := by rw [pow_succ]; ring
    exact aux n root hroot havoid
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hell).exists
  obtain ⟨w, _hw, ha, hrw⟩ := hdesc' n
  exact (not_lt_of_ge ((hactive w ha).le.trans hrw)) hn

open Classical in
/-- A countable actual F forest for finite-cutoff tests inside one fixed energy
parent. Its node and emitted-E contents are bounded. Every positive-cutoff
point with `L * t < R` reaches either the finite outer root inventory, an active
node's full marker set, or one emitted E-ball larger than that threshold. -/
theorem exists_actual_finite_cutoff_fixed_parent_forest
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∃ L : ℝ, 1 ≤ L ∧ ∃ χ > (0 : ℝ), χ ≤ 1 / 64 ∧
      ∃ N : ℕ, ∃ CE > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ W : Set (EuclideanSpace ℝ (Fin d)), W ⊆ ball o 1 →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → (R ≤ 1 / 32 ∨ (p = o ∧ R = 1)) →
      (ball p R ∩ W).Nonempty →
      let S := W ∩ ball p R
      let V := {v : EuclideanSpace ℝ (Fin d) × ℝ //
        0 < v.2 ∧ v.2 ≤ χ * R ∧ (ball v.1 v.2 ∩ S).Nonempty}
      let c : V → EuclideanSpace ℝ (Fin d) := fun v => v.1.1
      let r : V → ℝ := fun v => v.1.2
      let Mparent := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ∃ (roots : Finset V) (Qroot : Finset (EuclideanSpace ℝ (Fin d)))
        (children : V → Set V) (Q : V → Set (EuclideanSpace ℝ (Fin d))) (IE : V → Type),
        (∀ v, Countable (IE v)) ∧
        ∃ (xe : ∀ v, IE v → EuclideanSpace ℝ (Fin d)) (re : ∀ v, IE v → ℝ),
          roots.card ≤ N ∧ Qroot = roots.image c ∧ Qroot.card ≤ N ∧
          (∀ z ∈ Qroot, z ∈ S) ∧
          (∀ v ∈ roots, c v ∈ S ∧ r v = χ * R) ∧
          S ⊆ ⋃ v ∈ roots, ball (c v) (r v) ∧
          (∀ v, ball (c v) (20 * r v) ⊆ ball o 20) ∧
          (∀ v i, xe v i ∈ ball (c v) (2 * r v) ∧ 0 < re v i ∧
            re v i ≤ r v / 2 ∧ dist (xe v i) (c v) + 17 * re v i ≤ 20 * r v ∧
            re v i ≤ R / 32 ∧ ball (xe v i) (20 * re v i) ⊆ ball p (2 * R) ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * re v i)) ''
              ball (xe v i) (re v i)) < Mparent - min ξ 1 / 2 ∧
            (ball (xe v i) (re v i) ∩ S).Nonempty) ∧
          (∀ v, (∑' i, ENNReal.ofReal (re v i) ^ k) ≤
            ENNReal.ofReal Ccontent * ENNReal.ofReal (r v) ^ k) ∧
          (∀ v, (children v).Countable) ∧
          (∀ v w, w ∈ children v →
            dist (c w) (c v) < 2 * r v ∧ r w ≤ r v / 32) ∧
          (∀ v, (∑' w : children v, ENNReal.ofReal (r w) ^ k) ≤
            (1 / 4 : ℝ≥0∞) * ENNReal.ofReal (r v) ^ k) ∧
          (∀ v, ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball (c v) (4 * r v)) →
            (∀ i, (ball (x i) (s i / 2) ∩ Q v).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal (r v) ^ k) ∧
          (∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball p (4 * R)) →
            (∀ i, (ball (x i) (s i / 2) ∩ (Qroot : Set _)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              (N : ℝ≥0∞) * ENNReal.ofReal (4 * R) ^ k) ∧
          let G (m : ℕ) (root : V) :=
            refinementMarkers children (id : V → V) (fun _ => ∅) m root
          let Reach := ⋃ root ∈ roots, ⋃ m, G m root
          (∀ m root, (G m root).Countable) ∧ Reach.Countable ∧
          Countable (Σ v : Reach, IE v) ∧
          (∑' v : Reach, ENNReal.ofReal (r v) ^ k) ≤
            ENNReal.ofReal ((4 / 3 : ℝ) * ((N : ℝ) + 1)) * ENNReal.ofReal R ^ k ∧
          (∑' i : Σ v : Reach, IE v, ENNReal.ofReal (re i.1 i.2) ^ k) ≤
            ENNReal.ofReal CE * ENNReal.ofReal R ^ k ∧
          ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < t → L * t < R →
            x ∈ S → x ∈ quantitativeStratumAtScale hu (ball o 1) k ε t →
            (∃ z ∈ Qroot, dist x z < L * t) ∨
            (∃ v : Reach, x ∈ ball (c v) (r v) ∧ L * t < r v ∧
              ∃ z ∈ Q v, dist x z < L * t) ∨
            ∃ v : Reach, ∃ i : IE v,
              x ∈ ball (xe v i) (re v i) ∧ L * t < re v i := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent,
    _σ, _hσ, _hσcap, L, hL, χ, hχ, hχcap, hstep⟩ :=
    exists_actual_finite_cutoff_fixed_parent_step d hd hΛ hε
      (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N, hroots⟩ := exists_uniform_finite_internal_relative_ball_cover
    (E := EuclideanSpace ℝ (Fin d)) χ hχ
  let CE : ℝ := Ccontent * (4 / 3) * ((N : ℝ) + 1)
  have hCE : 0 < CE := by dsimp only [CE]; positivity
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, L, hL, χ, hχ, hχcap, N,
    CE, hCE, ?_⟩
  intro n o u hu hstat henergy k hkd W hW p R hR hparent hparentMeet
  let S := W ∩ ball p R
  let V := {v : EuclideanSpace ℝ (Fin d) × ℝ //
    0 < v.2 ∧ v.2 ≤ χ * R ∧ (ball v.1 v.2 ∩ S).Nonempty}
  let c : V → EuclideanSpace ℝ (Fin d) := fun v => v.1.1
  let r : V → ℝ := fun v => v.1.2
  have hlocal (v : V) := hstep o hu hstat henergy k hkd W hW p R hR hparent
    hparentMeet (c v) (r v) v.2.1 v.2.2.1 v.2.2.2
  choose hsource T A Z IB IE IF hIB hIE hIF xb rb xe re xf rf
    hT hZT hTrect hA hZ hrect hsymA hB hE hF hFsum hBsum hEsum hcover hpacking
    hfilteredCover hEparent hFstate hroute using hlocal
  let JE (v : V) := {i : IE v // (ball (xe v i) (re v i) ∩ S).Nonempty}
  let JF (v : V) := {i : IF v // (ball (xf v i) (rf v i) ∩ S).Nonempty}
  let : ∀ v, Countable (IE v) := hIE
  let : ∀ v, Countable (IF v) := hIF
  let Q (v : V) := T v ∪ (Z v ∪ range (xb v) ∪ range (xe v) ∪ range (xf v))
  let next (v : V) (i : JF v) : V :=
    ⟨(xf v i.1, rf v i.1), (hF v i.1).2.1, hFstate v i.1, i.2⟩
  let children : V → Set V := fun v => range (next v)
  have hchildCount (v : V) : (children v).Countable := countable_range (next v)
  have hchild (v w : V) (hw : w ∈ children v) :
      dist (c w) (c v) < 2 * r v ∧ r w ≤ r v / 32 := by
    obtain ⟨i, rfl⟩ := hw
    exact ⟨(hF v i.1).1, (hF v i.1).2.2.1⟩
  have hcontent (v : V) : (∑' w : children v, ENNReal.ofReal (r w) ^ k) ≤
      (1 / 4 : ℝ≥0∞) * ENNReal.ofReal (r v) ^ k := by
    let e : JF v → children v := fun i => ⟨next v i, mem_range_self i⟩
    have he : Function.Surjective e := by
      intro w
      obtain ⟨i, hi⟩ := w.2
      exact ⟨i, Subtype.ext hi⟩
    calc
      (∑' w : children v, ENNReal.ofReal (r w) ^ k) ≤
          ∑' i : JF v, ENNReal.ofReal (rf v i.1) ^ k :=
        ENNReal.tsum_le_tsum_comp_of_surjective he _
      _ ≤ ∑' i : IF v, ENNReal.ofReal (rf v i) ^ k :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (Subtype.val_injective : Function.Injective (fun i : JF v => i.1))
          (fun i : IF v => ENNReal.ofReal (rf v i) ^ k)
      _ ≤ _ := by
        simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using (hFsum v).le
  have hEdata (v : V) (i : JE v) :
      xe v i.1 ∈ ball (c v) (2 * r v) ∧ 0 < re v i.1 ∧ re v i.1 ≤ r v / 2 ∧
      dist (xe v i.1) (c v) + 17 * re v i.1 ≤ 20 * r v ∧ re v i.1 ≤ R / 32 ∧
      ball (xe v i.1) (20 * re v i.1) ⊆ ball p (2 * R) ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * re v i.1)) ''
        ball (xe v i.1) (re v i.1)) <
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) -
          min ξ 1 / 2 ∧ (ball (xe v i.1) (re v i.1) ∩ S).Nonempty := by
    exact ⟨(hE v i.1).1, (hE v i.1).2.1, (hE v i.1).2.2.1,
      (hE v i.1).2.2.2.1, (hEparent v i.1).1, (hEparent v i.1).2.1,
      (hEparent v i.1).2.2, i.2⟩
  have hEcontent (v : V) : (∑' i : JE v, ENNReal.ofReal (re v i.1) ^ k) ≤
      ENNReal.ofReal Ccontent * ENNReal.ofReal (r v) ^ k :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun i : IE v => ENNReal.ofReal (re v i) ^ k)).trans (hEsum v)
  obtain ⟨C, hC, hCcard, hCcover⟩ := hroots p R hR S (fun _ hz => hz.2)
  let rootOf (z : C) : V := ⟨(z, χ * R), mul_pos hχ hR, le_rfl,
    ⟨z, mem_ball_self (mul_pos hχ hR), hC z z.2⟩⟩
  let roots : Finset V := Finset.univ.image rootOf
  let Qroot := roots.image c
  have hrootCard : roots.card ≤ N := by
    calc
      roots.card ≤ Fintype.card C := by
        simpa only [Finset.card_univ] using
          (Finset.card_image_le (s := Finset.univ) (f := rootOf))
      _ = C.card := Fintype.card_coe C
      _ ≤ N := hCcard
  have hQcard : Qroot.card ≤ N := (Finset.card_image_le).trans hrootCard
  have hrootData (v : V) (hv : v ∈ roots) : c v ∈ S ∧ r v = χ * R := by
    obtain ⟨z, _hz, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hC z z.2, rfl⟩
  have hQroot (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ Qroot) : z ∈ S := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact (hrootData v hv).1
  have hrootCover : S ⊆ ⋃ v ∈ roots, ball (c v) (r v) := by
    intro z hz
    obtain ⟨a, haC, hza⟩ := mem_iUnion₂.mp (hCcover hz)
    refine mem_iUnion₂.mpr ⟨rootOf ⟨a, haC⟩, ?_, hza⟩
    exact Finset.mem_image.mpr ⟨⟨a, haC⟩, Finset.mem_univ _, rfl⟩
  have hrootPack {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
      (hdj : Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))))
      (hwin : ∀ i, ball (x i) (s i) ⊆ ball p (4 * R))
      (hmeet : ∀ i, (ball (x i) (s i / 2) ∩ (Qroot : Set _)).Nonempty) :
      ∑' i, ENNReal.ofReal (s i) ^ k ≤ (N : ℝ≥0∞) * ENNReal.ofReal (4 * R) ^ k := by
    exact (Metric.tsum_pow_le_card_mul_of_disjoint_ball_meets_finset
      Qroot x s p (by positivity) hdj hmeet hwin k).trans
        (mul_le_mul' (by exact_mod_cast hQcard) le_rfl)
  let G (m : ℕ) (root : V) :=
    refinementMarkers children (id : V → V) (fun _ => ∅) m root
  let Reach := ⋃ root ∈ roots, ⋃ m, G m root
  have hgen (m : ℕ) (root : V) : (G m root).Countable :=
    finiteCutoffForest_countable_generation children hchildCount m root
  have hreachCount : Reach.Countable :=
    roots.countable_toSet.biUnion (fun root _ => countable_iUnion (fun m => hgen m root))
  let : Countable Reach := hreachCount
  have hrootWeight : (∑ v ∈ roots, r v ^ k) ≤ (N : ℝ) * R ^ k := by
    calc
      (∑ v ∈ roots, r v ^ k) ≤ ∑ _v ∈ roots, R ^ k := by
        apply Finset.sum_le_sum
        intro v hv
        apply pow_le_pow_left₀ v.2.1.le
        change r v ≤ R
        rw [(hrootData v hv).2]
        have hc : χ ≤ 1 := hχcap.trans (by norm_num)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hR.le
      _ = (roots.card : ℝ) * R ^ k := by simp
      _ ≤ (N : ℝ) * R ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hrootCard) (pow_nonneg hR.le k)
  have hrootWeightE : (∑' v : roots, ENNReal.ofReal (r v) ^ k) ≤
      ENNReal.ofReal ((N : ℝ) * R ^ k) := by
    calc
      (∑' v : roots, ENNReal.ofReal (r v) ^ k) =
          ∑ v ∈ roots, ENNReal.ofReal (r v) ^ k :=
        Finset.tsum_subtype roots (fun v : V => ENNReal.ofReal (r v) ^ k)
      _ = ENNReal.ofReal (∑ v ∈ roots, r v ^ k) := by
        have hrv (v : V) : 0 ≤ r v := v.2.1.le
        rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => pow_nonneg (hrv v) k)]
        exact Finset.sum_congr rfl fun v _ => (ENNReal.ofReal_pow (hrv v) k).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hrootWeight
  have hratio : ENNReal.ofReal (4 / 3 : ℝ) = (4 / 3 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hg : (∑' m : ℕ, (1 / 4 : ℝ≥0∞) ^ m) = (4 / 3 : ℝ≥0∞) := by
    rw [ENNReal.tsum_geometric]
    calc
      (1 - (1 / 4 : ℝ≥0∞))⁻¹ = ENNReal.ofReal (((1 : ℝ) - 1 / 4)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_sub 1 (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
        norm_num
      _ = ENNReal.ofReal (4 / 3 : ℝ) := by congr 1; norm_num
      _ = _ := hratio
  have hweights : (∑' v : Reach, ENNReal.ofReal (r v) ^ k) ≤
      (4 / 3 : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) * R ^ k) := by
    have hh := Metric.tsum_refinement_reachable_weight_le children roots
      (fun v => ENNReal.ofReal (r v) ^ k) (1 / 4) hcontent
    rw [hg] at hh
    exact hh.trans (mul_le_mul' le_rfl hrootWeightE)
  have htotalReach : (∑' v : Reach, ENNReal.ofReal (r v) ^ k) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * ((N : ℝ) + 1)) * ENNReal.ofReal R ^ k := by
    calc
      (∑' v : Reach, ENNReal.ofReal (r v) ^ k) ≤
          (4 / 3 : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) * R ^ k) := hweights
      _ = ENNReal.ofReal ((4 / 3 : ℝ) * (N : ℝ) * R ^ k) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Nat.cast_nonneg N)),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
          ENNReal.ofReal_mul (Nat.cast_nonneg N), hratio]
        ring
      _ ≤ ENNReal.ofReal ((4 / 3 : ℝ) * ((N : ℝ) + 1) * R ^ k) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by nlinarith : (4 / 3 : ℝ) * (N : ℝ) ≤ (4 / 3) * ((N : ℝ) + 1))
          (pow_nonneg hR.le k))
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR.le]
  have htotalE : (∑' i : Σ v : Reach, JE v, ENNReal.ofReal (re i.1 i.2.1) ^ k) ≤
      ENNReal.ofReal CE * ENNReal.ofReal R ^ k := by
    calc
      (∑' i : Σ v : Reach, JE v, ENNReal.ofReal (re i.1 i.2.1) ^ k) =
          ∑' v : Reach, ∑' i : JE v, ENNReal.ofReal (re v i.1) ^ k :=
        ENNReal.tsum_sigma' _
      _ ≤ ∑' v : Reach, ENNReal.ofReal Ccontent * ENNReal.ofReal (r v) ^ k :=
        ENNReal.tsum_le_tsum fun v => hEcontent v
      _ = ENNReal.ofReal Ccontent * ∑' v : Reach, ENNReal.ofReal (r v) ^ k :=
        ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Ccontent *
          (ENNReal.ofReal ((4 / 3 : ℝ) * ((N : ℝ) + 1)) * ENNReal.ofReal R ^ k) :=
        mul_le_mul' le_rfl htotalReach
      _ = _ := by
        dsimp only [CE]
        rw [ENNReal.ofReal_mul (mul_nonneg hCcontent.le (by norm_num)),
          ENNReal.ofReal_mul hCcontent.le,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        ring
  refine ⟨roots, Qroot, children, Q, JE, (fun _ => inferInstance),
    (fun v i => xe v i.1), (fun v i => re v i.1), hrootCard, rfl, hQcard, hQroot,
    hrootData, hrootCover, hsource, hEdata, hEcontent, hchildCount, hchild, hcontent,
    hpacking, hrootPack, hgen, hreachCount, inferInstance, htotalReach, htotalE, ?_⟩
  intro x t ht _hactiveParent hxS hxstratum
  obtain ⟨root, hroot, hxroot⟩ := mem_iUnion₂.mp (hrootCover hxS)
  by_cases hsmall : r root ≤ L * t
  · exact Or.inl ⟨c root, Finset.mem_image.mpr ⟨root, hroot, rfl⟩,
      (show dist x (c root) < r root from hxroot).trans_le hsmall⟩
  have hactiveRoot : x ∈ ball (c root) (r root) ∧ L * t < r root :=
    ⟨hxroot, lt_of_not_ge hsmall⟩
  let Active (v : V) := x ∈ ball (c v) (r v) ∧ L * t < r v
  let Stop (v : V) := (∃ z ∈ Q v, dist x z < L * t) ∨
    ∃ i : JE v, x ∈ ball (xe v i.1) (re v i.1) ∧ L * t < re v i.1
  have hstop (v : V) (hv : Active v) : Stop v ∨ ∃ w ∈ children v, Active w := by
    rcases hroute v x t ht hxS hv.1 hxstratum with hnear | hElarge | ⟨i, hxi, hlarge⟩
    · exact Or.inl (Or.inl hnear)
    · exact Or.inl (Or.inr hElarge)
    · exact Or.inr ⟨next v i, mem_range_self i, hxi, hlarge⟩
  obtain ⟨m, v, hvgen, hvactive, hvstop⟩ := finiteCutoffForest_reachable_stop
    children r Active Stop (q := (1 / 32 : ℝ)) (ell := L * t)
    (by norm_num) (by norm_num) (mul_pos (lt_of_lt_of_le zero_lt_one hL) ht)
    (fun _ hv => hv.2)
    (fun v w hw => by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using (hchild v w hw).2)
    hstop root hactiveRoot
  have hvReach : v ∈ Reach := mem_iUnion₂.mpr
    ⟨root, hroot, mem_iUnion.mpr ⟨m, hvgen⟩⟩
  rcases hvstop with hnear | hlarge
  · exact Or.inr (Or.inl ⟨⟨v, hvReach⟩, hvactive.1, hvactive.2, hnear⟩)
  · exact Or.inr (Or.inr ⟨⟨v, hvReach⟩, hlarge⟩)

end DeGiorgi
end

end
