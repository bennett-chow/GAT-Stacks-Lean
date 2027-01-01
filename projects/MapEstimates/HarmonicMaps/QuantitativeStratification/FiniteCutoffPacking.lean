/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RegularizedBaseline
import HarmonicMaps.MeasureTheory.RefinementResidual
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import HarmonicMaps.QuantitativeStratification.StratumRectifiability
import HarmonicMaps.Analysis.Normed.RelativeBallCover
import HarmonicMaps.QuantitativeStratification.Strata
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening
import HarmonicMaps.QuantitativeStratification.FiniteCutoffRefinementForest
import HarmonicMaps.Topology.MetricSpace.LocalMarkerPacking
import HarmonicMaps.MeasureTheory.PackingMinkowskiVolume

/-!
# Actual varying-cutoff packing on an original twenty-ball source

One actual inner F forest is selected for every literal outer energy parent.
Its emitted E-balls form the next outer generation. The SAME original-map
baseline decreases at every outer edge, so the outer depth is uniformly finite.
Each finite-cutoff test is routed to a full local marker set or to a finite
outer root inventory. No desired global packing or all-scale target is assumed.

This is the B20/B1 version. The manuscript's inflated disjointness is preserved:
one common constant controls both B_(C r_i) disjointness and the content bound.
No reduction of a test's cutoff is made.
-/

section

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

private theorem finiteCutoffOuter_generation_energy_le {V : Type*}
    (children : V → Set V) (M : V → ℝ) (a : ℝ)
    (hgap : ∀ v w, w ∈ children v → M w ≤ M v - a)
    (n : ℕ) (root v : V)
    (hv : v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root) :
    M v ≤ M root - (n : ℝ) * a := by
  induction n generalizing root with
  | zero =>
      have heq : v = root := by
        simpa only [refinementMarkers, id_eq, mem_singleton_iff] using hv
      subst root
      simp only [Nat.cast_zero, zero_mul, sub_zero, le_refl]
  | succ n ih =>
      rcases hv with hv | hv
      · exact hv.elim
      · obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.mp hv
        have hi := ih w hvw
        have hg := hgap root w hw
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [hi, hg]

private theorem finiteCutoffOuter_reachable_stop {V : Type*}
    (children : V → Set V) (Active Stop : V → Prop)
    (hstep : ∀ v, Active v → Stop v ∨ ∃ w ∈ children v, Active w)
    (root : V) (hroot : Active root) (D : ℕ)
    (hdepth : ∀ v,
      v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) D root → False) :
    ∃ n w, w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root ∧
      Active w ∧ Stop w := by
  classical
  by_contra hn
  have aux (n : ℕ) (v : V) (hv : Active v)
      (havoid : ∀ j w,
        w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) j v →
          Active w → ¬ Stop w) :
      ∃ w, w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n v ∧ Active w := by
    induction n generalizing v with
    | zero =>
        exact ⟨v, by simp only [refinementMarkers, id_eq, mem_singleton_iff], hv⟩
    | succ n ih =>
        rcases hstep v hv with hs | ⟨w, hw, ha⟩
        · exact False.elim (havoid 0 v (by
            simp only [refinementMarkers, id_eq, mem_singleton_iff]) hv hs)
        · have haw : ∀ j z,
              z ∈ refinementMarkers children (id : V → V) (fun _ => ∅) j w →
                Active z → ¬ Stop z := by
            intro j z hz
            exact havoid (j + 1) z (Or.inr (mem_iUnion₂.mpr ⟨w, hw, hz⟩))
          obtain ⟨z, hz, haz⟩ := ih w ha haw
          exact ⟨z, Or.inr (mem_iUnion₂.mpr ⟨w, hw, hz⟩), haz⟩
  obtain ⟨v, hv, _ha⟩ := aux D root hroot (by
    intro j w hw ha hs
    exact hn ⟨j, w, hw, ha, hs⟩)
  exact hdepth v hv

/-- Uniform packing for actual varying-cutoff quantitative strata of a
stationary map on the original twenty-ball. The same constant is used for
the inflated disjoint balls and the final content bound. Cutoffs remain the
actual positive `t i < 1`; no all-positive-scale assumption is inserted. -/
theorem exists_uniform_packing_of_quantitativeStratumAtScale_ball_twenty
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ {I : Type}
        (x : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
        (∀ i, 0 < t i ∧ t i < 1) →
        (∀ i, x i ∈ quantitativeStratumAtScale hu (ball o 1) k ε (t i)) →
        Pairwise (fun i j => Disjoint (ball (x i) (C * t i)) (ball (x j) (C * t j))) →
        ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, _hCcontent, L, hL, χ, _hχ, _hχcap,
    N, CE, hCE, hforest⟩ :=
    exists_actual_finite_cutoff_fixed_parent_forest d hd hΛ hε
  let a : ℝ := min ξ 1 / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  let B : ℝ := ‖(16 : ℝ) ^ (2 - (d : ℝ))‖ * Λ
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) hΛ
  obtain ⟨D, hD⟩ := exists_nat_gt (B / a)
  have hdepth : B < (D : ℝ) * a := (div_lt_iff₀ ha).mp hD
  let Souter : ℝ := ∑ j ∈ Finset.range (D + 1), CE ^ j
  have hSouter : 0 ≤ Souter := by dsimp only [Souter]; positivity
  let Kinner : ℝ := (4 / 3) * ((N : ℝ) + 1)
  have hKinner : 0 ≤ Kinner := by dsimp only [Kinner]; positivity
  let CP : ℝ := max Cpack ((N : ℝ) * (4 : ℝ) ^ d)
  have hCP : 0 < CP := hCpack.trans_le (le_max_left _ _)
  let Bnodes : ℝ := (1 + Kinner) * Souter
  have hBnodes : 0 ≤ Bnodes := mul_nonneg (by positivity) hSouter
  let C : ℝ := max 1 (max (4 * L) (1 + CP * Bnodes))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCscale : 4 * L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcontent : 1 + CP * Bnodes ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC1, ?_⟩
  intro n o u hu hstat henergy k hkd I x t ht hx hdisjoint
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let V := {v : EuclideanSpace ℝ (Fin d) × ℝ //
    0 < v.2 ∧ (v.2 ≤ 1 / 32 ∨ (v.1 = o ∧ v.2 = 1)) ∧
      (ball v.1 v.2 ∩ ball o 1).Nonempty}
  let c : V → EuclideanSpace ℝ (Fin d) := fun v => v.1.1
  let r : V → ℝ := fun v => v.1.2
  let root : V := ⟨(o, 1), zero_lt_one, Or.inr ⟨rfl, rfl⟩,
    ⟨o, mem_ball_self zero_lt_one, mem_ball_self zero_lt_one⟩⟩
  let IV (v : V) := {w : EuclideanSpace ℝ (Fin d) × ℝ //
    0 < w.2 ∧ w.2 ≤ χ * r v ∧ (ball w.1 w.2 ∩ (ball o 1 ∩ ball (c v) (r v))).Nonempty}
  let ic (v : V) (w : IV v) : EuclideanSpace ℝ (Fin d) := w.1.1
  let ir (v : V) (w : IV v) : ℝ := w.1.2
  have hlocal (v : V) := hforest o hu hstat henergy k hkd (ball o 1) Subset.rfl
    (c v) (r v) v.2.1 v.2.2.1 v.2.2.2
  choose roots Qroot fchildren Q IE hIE xe re hcard hQeq hQcard hQsubset
    hrootData hrootCover hsource hE hEsum hfCount hfshrink hfcontent hpack hrootPack
    hgcount hreachCount hEmitCount hReachWeight hEmitWeight hroute using hlocal
  let IR (v : V) := ⋃ w ∈ roots v, ⋃ m,
    refinementMarkers (fchildren v) (id : IV v → IV v) (fun _ => ∅) m w
  let EI (v : V) := Σ w : IR v, IE v w
  let ex (v : V) (i : EI v) := xe v i.1 i.2
  let er (v : V) (i : EI v) := re v i.1 i.2
  let : ∀ v, Countable (EI v) := hEmitCount
  have hrone (v : V) : r v ≤ 1 := by
    rcases v.2.2.1 with hv | ⟨_, hv⟩
    · linarith only [hv]
    · exact hv.le
  have hEflat (v : V) (i : EI v) :
      0 < er v i ∧ er v i ≤ r v / 32 ∧
      ball (ex v i) (20 * er v i) ⊆ ball (c v) (2 * r v) ∧
      (ball (ex v i) (er v i) ∩ ball o 1).Nonempty ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * er v i)) ''
        ball (ex v i) (er v i)) <
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * r v)) ''
          ball (c v) (r v)) - a := by
    have he := hE v i.1 i.2
    refine ⟨he.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, ?_, he.2.2.2.2.2.2.1⟩
    obtain ⟨z, hze, hzunit, _hzparent⟩ := he.2.2.2.2.2.2.2
    exact ⟨z, hze, hzunit⟩
  let next (v : V) (i : EI v) : V :=
    ⟨(ex v i, er v i), (hEflat v i).1,
      Or.inl (by have hh := (hEflat v i).2.1; have hv := hrone v; linarith only [hh, hv]),
      (hEflat v i).2.2.2.1⟩
  let children : V → Set V := fun v => range (next v)
  let M : V → ℝ := fun v => sSup
    ((fun z => regularizedDirichletEnergy hu z (16 * r v)) '' ball (c v) (r v))
  have hb (v : V) : BddAbove
      ((fun z => regularizedDirichletEnergy hu z (16 * r v)) '' ball (c v) (r v)) := by
    refine ⟨‖(16 * r v) ^ (2 - (d : ℝ))‖ *
      (∫ z in ball o 20, weakEnergyDensity hu z), ?_⟩
    rintro b ⟨z, _hz, rfl⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      norm_regularizedDirichletEnergy_le hu z (16 * r v))
  have hMnonneg (v : V) : 0 ≤ M v := by
    have hrv : 0 ≤ r v := v.2.1.le
    exact (regularizedDirichletEnergy_nonneg hu (c v)
      (mul_nonneg (by norm_num) hrv)).trans
      (le_csSup (hb v) ⟨c v, mem_ball_self v.2.1, rfl⟩)
  have hMroot : M root ≤ B := by
    change sSup ((fun z => regularizedDirichletEnergy hu z (16 * 1)) '' ball o 1) ≤ B
    have hne : ((fun z => regularizedDirichletEnergy hu z (16 * 1)) ''
        ball o 1).Nonempty :=
      ⟨regularizedDirichletEnergy hu o (16 * 1), o, mem_ball_self zero_lt_one, rfl⟩
    apply csSup_le hne
    rintro b ⟨z, _hz, rfl⟩
    simp only [mul_one]
    have hzbound : regularizedDirichletEnergy hu z 16 ≤
        ‖(16 : ℝ) ^ (2 - (d : ℝ))‖ * (∫ z in ball o 20, weakEnergyDensity hu z) :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
        norm_regularizedDirichletEnergy_le hu z 16)
    exact hzbound.trans (mul_le_mul_of_nonneg_left henergy (norm_nonneg _))
  have hgap (v w : V) (hw : w ∈ children v) : M w ≤ M v - a := by
    obtain ⟨i, rfl⟩ := hw
    exact (hEflat v i).2.2.2.2.le
  have hcontent (v : V) : (∑' w : children v, ENNReal.ofReal (r w) ^ k) ≤
      ENNReal.ofReal CE * ENNReal.ofReal (r v) ^ k := by
    let e : EI v → children v := fun i => ⟨next v i, mem_range_self i⟩
    have he : Function.Surjective e := by
      intro w
      obtain ⟨i, hi⟩ := w.2
      exact ⟨i, Subtype.ext hi⟩
    exact (ENNReal.tsum_le_tsum_comp_of_surjective he
      (fun w : children v => ENNReal.ofReal (r w) ^ k)).trans (hEmitWeight v)
  let G (j : ℕ) (v : V) :=
    refinementMarkers children (id : V → V) (fun _ => ∅) j v
  have hlevel (j : ℕ) (v : V) (hv : v ∈ G j root) : j < D := by
    have hj := finiteCutoffOuter_generation_energy_le children M a hgap j root v hv
    have hn := hMnonneg v
    by_contra hnot
    have hDj : (D : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hnot)
    have hh := mul_le_mul_of_nonneg_right hDj ha.le
    linarith only [hj, hn, hh, hMroot, hdepth]
  let Reach : Set V := ⋃ j, G j root
  have hReachEq : Reach = ⋃ j ∈ Finset.range (D + 1), G j root := by
    ext v
    constructor
    · intro hv
      obtain ⟨j, hj⟩ := mem_iUnion.mp hv
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by have hh := hlevel j v hj; omega), hj⟩
    · intro hv
      obtain ⟨j, _hj, hvj⟩ := mem_iUnion₂.mp hv
      exact mem_iUnion.mpr ⟨j, hvj⟩
  have htotalOuter : (∑' v : Reach, ENNReal.ofReal (r v) ^ k) ≤
      ENNReal.ofReal Souter := by
    rw [hReachEq]
    calc
      (∑' v : ⋃ j ∈ Finset.range (D + 1), G j root, ENNReal.ofReal (r v) ^ k) ≤
          ∑ j ∈ Finset.range (D + 1), ∑' v : G j root, ENNReal.ofReal (r v) ^ k :=
        ENNReal.tsum_biUnion_le (fun v : V => ENNReal.ofReal (r v) ^ k)
          (Finset.range (D + 1)) (fun j => G j root)
      _ ≤ ∑ j ∈ Finset.range (D + 1), ENNReal.ofReal CE ^ j := by
        apply Finset.sum_le_sum
        intro j _hj
        have hh := Metric.tsum_refinement_generation_weight_le children
          (fun v => ENNReal.ofReal (r v) ^ k) (ENNReal.ofReal CE) hcontent j root
        simpa only [r, root, ENNReal.ofReal_one, one_pow, mul_one] using hh
      _ = ENNReal.ofReal Souter := by
        dsimp only [Souter]
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg hCE.le j)]
        exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_pow hCE.le j).symm
  let Node := Reach ⊕ (Σ v : Reach, IR v)
  let nc : Node → EuclideanSpace ℝ (Fin d) :=
    Sum.elim (fun v => c v) (fun i => ic i.1 i.2)
  let nr : Node → ℝ := Sum.elim (fun v => r v) (fun i => ir i.1 i.2)
  let nQ : Node → Set (EuclideanSpace ℝ (Fin d)) :=
    Sum.elim (fun v => (Qroot v : Set _)) (fun i => Q i.1 i.2)
  have hnodes : (∑' v : Node, ENNReal.ofReal (nr v) ^ k) ≤ ENNReal.ofReal Bnodes := by
    calc
      (∑' v : Node, ENNReal.ofReal (nr v) ^ k) =
          (∑' v : Reach, ENNReal.ofReal (r v) ^ k) +
            ∑' i : Σ v : Reach, IR v, ENNReal.ofReal (ir i.1 i.2) ^ k :=
        ENNReal.summable.tsum_sum ENNReal.summable
      _ = (∑' v : Reach, ENNReal.ofReal (r v) ^ k) +
          ∑' v : Reach, ∑' w : IR v, ENNReal.ofReal (ir v w) ^ k := by
        rw [ENNReal.tsum_sigma' (fun i : Σ v : Reach, IR v =>
          ENNReal.ofReal (ir i.1 i.2) ^ k)]
      _ ≤ (∑' v : Reach, ENNReal.ofReal (r v) ^ k) +
          ∑' v : Reach, ENNReal.ofReal Kinner * ENNReal.ofReal (r v) ^ k :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum fun v => hReachWeight v)
      _ = (1 + ENNReal.ofReal Kinner) * ∑' v : Reach, ENNReal.ofReal (r v) ^ k := by
        rw [ENNReal.tsum_mul_left, add_mul, one_mul]
      _ ≤ (1 + ENNReal.ofReal Kinner) * ENNReal.ofReal Souter :=
        mul_le_mul' le_rfl htotalOuter
      _ = ENNReal.ofReal Bnodes := by
        dsimp only [Bnodes]
        rw [ENNReal.ofReal_mul (p := 1 + Kinner) (q := Souter) (by positivity),
          ENNReal.ofReal_add zero_le_one hKinner,
          ENNReal.ofReal_one]
  have hnpack (v : Node) {J : Type}
      (y : J → EuclideanSpace ℝ (Fin d)) (s : J → ℝ)
      (hdj : Pairwise (fun i j => Disjoint (ball (y i) (s i)) (ball (y j) (s j))))
      (hwin : ∀ i, ball (y i) (s i) ⊆ ball (nc v) (4 * nr v))
      (hmeet : ∀ i, (ball (y i) (s i / 2) ∩ nQ v).Nonempty) :
      ∑' i, ENNReal.ofReal (s i) ^ k ≤
        ENNReal.ofReal CP * ENNReal.ofReal (nr v) ^ k := by
    cases v with
    | inl v =>
        have hh := hrootPack v y s hdj hwin hmeet
        have hcoeff : (N : ℝ≥0∞) * ENNReal.ofReal (4 : ℝ) ^ k ≤ ENNReal.ofReal CP := by
          calc
            (N : ℝ≥0∞) * ENNReal.ofReal (4 : ℝ) ^ k =
                ENNReal.ofReal ((N : ℝ) * (4 : ℝ) ^ k) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg N),
                ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4)]
              norm_num
            _ ≤ _ := ENNReal.ofReal_le_ofReal
              ((mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hkd.le)
                (Nat.cast_nonneg N)).trans (le_max_right _ _))
        calc
          _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (4 * r v) ^ k := hh
          _ = ((N : ℝ≥0∞) * ENNReal.ofReal (4 : ℝ) ^ k) *
              ENNReal.ofReal (r v) ^ k := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow, mul_assoc]
          _ ≤ _ := mul_le_mul' hcoeff le_rfl
    | inr i =>
        exact (hpack i.1 i.2 y s hdj hwin hmeet).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  have hcharge (i : I) (hsmall : L * t i < 1) : ∃ v : Node,
      x i ∈ ball (nc v) (nr v) ∧ L * t i < nr v ∧
        ∃ z ∈ nQ v, dist (x i) z < L * t i := by
    let Active (v : V) := x i ∈ ball (c v) (r v) ∧ L * t i < r v
    let Stop (v : V) := (∃ z ∈ Qroot v, dist (x i) z < L * t i) ∨
      ∃ w : IR v, x i ∈ ball (ic v w) (ir v w) ∧ L * t i < ir v w ∧
        ∃ z ∈ Q v w, dist (x i) z < L * t i
    have hs (v : V) (hv : Active v) : Stop v ∨ ∃ w ∈ children v, Active w := by
      have hxS : x i ∈ ball o 1 ∩ ball (c v) (r v) := ⟨(hx i).1, hv.1⟩
      rcases hroute v (x i) (t i) (ht i).1 hv.2 hxS (hx i) with
        hrootNear | hinnerNear | ⟨w, j, hxE, hlarge⟩
      · exact Or.inl (Or.inl hrootNear)
      · exact Or.inl (Or.inr hinnerNear)
      · exact Or.inr ⟨next v (⟨w, j⟩ : EI v), mem_range_self (⟨w, j⟩ : EI v), hxE, hlarge⟩
    obtain ⟨j, v, hvgen, hvactive, hvstop⟩ := finiteCutoffOuter_reachable_stop
      children Active Stop hs root ⟨(hx i).1, hsmall⟩ D
      (fun v hv => (Nat.lt_irrefl D) (hlevel D v hv))
    have hvReach : v ∈ Reach := mem_iUnion.mpr ⟨j, hvgen⟩
    rcases hvstop with hrootNear | ⟨w, hxw, hlarge, hnear⟩
    · exact ⟨Sum.inl ⟨v, hvReach⟩, hvactive.1, hvactive.2, hrootNear⟩
    · exact ⟨Sum.inr ⟨⟨v, hvReach⟩, w⟩, hxw, hlarge, hnear⟩
  have hdisjoint' : Pairwise (fun i j =>
      Disjoint (ball (x i) (4 * L * t i)) (ball (x j) (4 * L * t j))) := by
    intro i j hij
    exact (hdisjoint hij).mono
      (ball_subset_ball (mul_le_mul_of_nonneg_right hCscale (ht i).1.le))
      (ball_subset_ball (mul_le_mul_of_nonneg_right hCscale (ht j).1.le))
  have hp := Metric.tsum_pow_le_one_add_of_local_marker_charges
    nc nr nQ k (ENNReal.ofReal CP) (ENNReal.ofReal Bnodes) hnodes hnpack o hL x t
    (fun i => (hx i).1) (fun i => (ht i).1) (fun i => (ht i).2.le) hdisjoint' hcharge
  calc
    _ ≤ 1 + ENNReal.ofReal CP * ENNReal.ofReal Bnodes := hp
    _ = ENNReal.ofReal (1 + CP * Bnodes) := by
      rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hCP.le hBnodes),
        ENNReal.ofReal_one, ENNReal.ofReal_mul hCP.le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hCcontent

end DeGiorgi
end

end

section
/-!
# Original two-ball varying-cutoff packing

Source-only: append after the complete ActualFiniteCutoffPackingDraft. Fixed
radius-1/20 charts use actual restricted pullbacks of the original map. Every
small test keeps its exact cutoff after rescaling. Large tests contribute at
most one term. No countability of the original test index is assumed.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- Uniform arbitrary-index packing for the finite-scale quantitative strata
of an actual stationary two-ball map. One constant controls the inflated
disjoint balls and the content bound; the failure cutoff and tolerance are
unchanged. The constant is chosen before the map, rank and test family. -/
theorem exists_uniform_packing_of_quantitativeStratumAtScale_ball_two
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 2)),
      IsDomainStationary hu →
      (∫ z in ball o 2, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ {I : Type}
        (x : I → EuclideanSpace ℝ (Fin d)) (t : I → ℝ),
        (∀ i, 0 < t i ∧ t i < 1) →
        (∀ i, x i ∈ quantitativeStratumAtScale hu (ball o 1) k ε (t i)) →
        Pairwise (fun i j => Disjoint (ball (x i) (C * t i)) (ball (x j) (C * t j))) →
        ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal C := by
  classical
  let R : ℝ := 1 / 20
  have hR : 0 < R := by norm_num [R]
  have hR1 : R ≤ 1 := by norm_num [R]
  let B : ℝ := (20 : ℝ) ^ ((d : ℝ) - 2) * Λ
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hΛ
  obtain ⟨C₀, hC₀, hcore⟩ :=
    exists_uniform_packing_of_quantitativeStratumAtScale_ball_twenty d hd hB hε
  obtain ⟨N, hroots⟩ := exists_uniform_finite_internal_relative_ball_cover
    (E := EuclideanSpace ℝ (Fin d)) R hR
  let C : ℝ := max 40 (max C₀ ((N : ℝ) * C₀ + 1))
  have hC40 : 40 ≤ C := le_max_left _ _
  have hCcore : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCsum : (N : ℝ) * C₀ + 1 ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hC1 : 1 ≤ C := hC₀.trans hCcore
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC1
  have hC₀nonneg : 0 ≤ C₀ := zero_le_one.trans hC₀
  refine ⟨C, hC1, ?_⟩
  intro n o u hu hstat henergy k hkd I x t ht hx hdisj
  obtain ⟨J, hJ, hcard, hrootCover⟩ := hroots o 1 zero_lt_one (ball o 1) Subset.rfl
  let small : Set I := {i | t i < R}
  have hassign (i : small) : ∃ b : J, x i ∈ ball (b : EuclideanSpace ℝ (Fin d)) R := by
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hrootCover (hx i).1)
    exact ⟨⟨b, hb⟩, by simpa only [mul_one] using hxb⟩
  choose p hp using hassign
  have hchart (b : J) :
      (∑' i : p ⁻¹' {b}, ENNReal.ofReal (t i.1) ^ k) ≤ ENNReal.ofReal C₀ := by
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z => (b : EuclideanSpace ℝ (Fin d)) + R • z
    have hsource : ball (b : EuclideanSpace ℝ (Fin d)) 1 ⊆ ball o 2 := by
      intro z hz
      have hb : dist (b : EuclideanSpace ℝ (Fin d)) o < 1 := hJ b b.2
      have hz' : dist z (b : EuclideanSpace ℝ (Fin d)) < 1 := hz
      change dist z o < 2
      have htri := dist_triangle z (b : EuclideanSpace ℝ (Fin d)) o
      linarith only [htri, hb, hz']
    have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) 20 ⊆ F ⁻¹' ball o 2 :=
      ball_subset_blowup_domain (b : EuclideanSpace ℝ (Fin d)) hsource hR
        (by norm_num [R])
    let hv := fun j => ((hu j).compAddSmul (b : EuclideanSpace ℝ (Fin d)) hR.ne').restrict
      isOpen_ball hpull
    have hvstat : IsDomainStationary hv :=
      (hstat.compAddSmul (b : EuclideanSpace ℝ (Fin d)) hR.ne').restrict
        (measurableSet_ball.preimage (by fun_prop)) isOpen_ball hpull
    have hsmallEnergy : (∫ z in ball (b : EuclideanSpace ℝ (Fin d)) 1,
        weakEnergyDensity hu z) ≤ Λ :=
      (setIntegral_mono_set (integrable_weakEnergyDensity hu)
        (Filter.Eventually.of_forall (weakEnergyDensity_nonneg hu))
        (Filter.Eventually.of_forall hsource)).trans henergy
    have hscaled : scaledDirichletEnergy hu (b : EuclideanSpace ℝ (Fin d)) 1 ≤ Λ := by
      simpa only [scaledDirichletEnergy, Real.one_rpow, one_mul] using hsmallEnergy
    have hblow := hstat.integral_weakEnergyDensity_blowup_le measurableSet_ball
      (b : EuclideanSpace ℝ (Fin d)) zero_lt_one hsource hR
      (by norm_num : (0 : ℝ) < 20) (by norm_num [R])
    have hvenergy : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 20,
        weakEnergyDensity hv z) ≤ B := by
      have hh := hblow.trans
        (mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg (by norm_num) _))
      simpa only [hv, weakEnergyDensity_restrict] using hh
    let z (i : p ⁻¹' {b}) : EuclideanSpace ℝ (Fin d) :=
      R⁻¹ • (x i.1 - (b : EuclideanSpace ℝ (Fin d)))
    let s (i : p ⁻¹' {b}) : ℝ := t i.1 / R
    have hFz (i : p ⁻¹' {b}) : F (z i) = x i.1 := by
      dsimp only [F, z]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      abel
    have hs (i : p ⁻¹' {b}) : 0 < s i ∧ s i < 1 := by
      refine ⟨div_pos (ht i.1).1 hR, ?_⟩
      exact (div_lt_one hR).mpr i.1.property
    have hpreBall : F ⁻¹' ball (b : EuclideanSpace ℝ (Fin d)) R =
        ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa only [smul_zero, add_zero, mul_one] using
        preimage_add_smul_ball (b : EuclideanSpace ℝ (Fin d))
          (0 : EuclideanSpace ℝ (Fin d)) hR 1
    have hfailure (i : p ⁻¹' {b}) :
        z i ∈ quantitativeStratumAtScale hv (ball 0 1) k ε (s i) := by
      have hpi : p i.1 = b := i.property
      have hnear : x i.1 ∈ ball (b : EuclideanSpace ℝ (Fin d)) R := by
        simpa only [hpi] using hp i.1
      have hzball : z i ∈ F ⁻¹' ball (b : EuclideanSpace ℝ (Fin d)) R := by
        change F (z i) ∈ ball (b : EuclideanSpace ℝ (Fin d)) R
        rw [hFz]
        exact hnear
      rw [hpreBall] at hzball
      have horiginal : z i ∈ F ⁻¹'
          quantitativeStratumAtScale hu (ball o 1) k ε (t i.1) := by
        change F (z i) ∈ quantitativeStratumAtScale hu (ball o 1) k ε (t i.1)
        rw [hFz]
        exact hx i.1
      have hres := preimage_quantitativeStratumAtScale_subset_restrict_compAddSmul
        hu (ball o 1) k ε (t i.1) (b : EuclideanSpace ℝ (Fin d)) hR hR1
        isOpen_ball hpull horiginal
      exact ⟨hzball, hres.2⟩
    have hballInv (i : p ⁻¹' {b}) :
        F ⁻¹' ball (x i.1) (C₀ * t i.1) = ball (z i) (C₀ * s i) := by
      have hrad : R * (C₀ * s i) = C₀ * t i.1 := by
        calc
          R * (C₀ * s i) = C₀ * t i.1 * (R / R) := by dsimp only [s]; ring
          _ = C₀ * t i.1 := by rw [div_self hR.ne', mul_one]
      have hh := preimage_add_smul_ball (b : EuclideanSpace ℝ (Fin d))
        (z i) hR (C₀ * s i)
      change F ⁻¹' ball (F (z i)) (R * (C₀ * s i)) = ball (z i) (C₀ * s i) at hh
      simpa only [hFz, hrad] using hh
    have hdisjScaled : Pairwise (fun i j : p ⁻¹' {b} =>
        Disjoint (ball (z i) (C₀ * s i)) (ball (z j) (C₀ * s j))) := by
      intro i j hij
      have hphys : Disjoint (ball (x i.1) (C₀ * t i.1))
          (ball (x j.1) (C₀ * t j.1)) :=
        (hdisj (fun he => hij (Subtype.ext (Subtype.ext he)))).mono
          (ball_subset_ball (mul_le_mul_of_nonneg_right hCcore (ht i.1).1.le))
          (ball_subset_ball (mul_le_mul_of_nonneg_right hCcore (ht j.1).1.le))
      simpa only [hballInv] using Disjoint.preimage F hphys
    have hcost := hcore (0 : EuclideanSpace ℝ (Fin d)) hv hvstat hvenergy
      k hkd z s hs hfailure hdisjScaled
    have hscale (i : p ⁻¹' {b}) : ENNReal.ofReal (t i.1) ^ k =
        ENNReal.ofReal R ^ k * ENNReal.ofReal (s i) ^ k := by
      have hreal : t i.1 = R * s i := by
        calc
          t i.1 = t i.1 * (R / R) := by rw [div_self hR.ne', mul_one]
          _ = R * s i := by dsimp only [s]; ring
      conv_lhs => rw [hreal, ENNReal.ofReal_mul hR.le, mul_pow]
    have hRk : ENNReal.ofReal R ^ k ≤ 1 := by
      have hh := pow_le_pow_left' (ENNReal.ofReal_le_ofReal hR1) k
      simpa only [ENNReal.ofReal_one, one_pow] using hh
    calc
      _ = ∑' i : p ⁻¹' {b}, ENNReal.ofReal R ^ k * ENNReal.ofReal (s i) ^ k :=
        tsum_congr hscale
      _ = ENNReal.ofReal R ^ k * ∑' i : p ⁻¹' {b}, ENNReal.ofReal (s i) ^ k :=
        ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal R ^ k * ENNReal.ofReal C₀ := mul_le_mul' le_rfl hcost
      _ ≤ ENNReal.ofReal C₀ := by simpa only [one_mul] using mul_le_mul' hRk le_rfl
  have hsmall : (∑' i : small, ENNReal.ofReal (t i) ^ k) ≤
      ENNReal.ofReal ((N : ℝ) * C₀) := by
    calc
      _ = ∑' b : J, ∑' i : p ⁻¹' {b}, ENNReal.ofReal (t i.1) ^ k :=
        (ENNReal.tsum_fiberwise (fun i : small => ENNReal.ofReal (t i) ^ k) p).symm
      _ ≤ ∑' _b : J, ENNReal.ofReal C₀ := ENNReal.tsum_le_tsum hchart
      _ = (J.card : ℝ≥0∞) * ENNReal.ofReal C₀ := by rw [tsum_fintype]; simp
      _ = ENNReal.ofReal ((J.card : ℝ) * C₀) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((N : ℝ) * C₀) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ hC₀nonneg
        exact_mod_cast hcard
  have hlarge : (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) ≤ 1 := by
    have hcontains (i : ↥(smallᶜ)) : o ∈ ball (x i) (C * t i) := by
      have hti : R ≤ t i := le_of_not_gt i.property
      have htwo : 2 ≤ C * t i := by
        have hh := mul_le_mul hC40 hti hR.le hCnonneg
        norm_num [R] at hh
        exact hh
      have hi : dist (x i) o < 1 := (hx i).1
      change dist o (x i) < C * t i
      rw [dist_comm]
      linarith only [hi, htwo]
    have heq (i j : ↥(smallᶜ)) : i = j := by
      by_contra hij
      exact Set.disjoint_left.mp (hdisj (fun he => hij (Subtype.ext he)))
        (hcontains i) (hcontains j)
    by_cases hne : Nonempty ↥(smallᶜ)
    · let i₀ : ↥(smallᶜ) := Classical.choice hne
      rw [tsum_eq_single i₀ (fun i hi => (hi (heq i i₀)).elim)]
      have hh := pow_le_pow_left' (ENNReal.ofReal_le_ofReal (ht i₀).2.le) k
      simpa only [ENNReal.ofReal_one, one_pow] using hh
    · let : IsEmpty ↥(smallᶜ) := ⟨fun i => hne ⟨i⟩⟩
      simp
  have hsplit :
      (∑' i : small, ENNReal.ofReal (t i) ^ k) +
        (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) =
          ∑' i, ENNReal.ofReal (t i) ^ k :=
    ENNReal.summable.tsum_add_tsum_compl
      (f := fun i => ENNReal.ofReal (t i) ^ k) ENNReal.summable
  calc
    _ = (∑' i : small, ENNReal.ofReal (t i) ^ k) +
        (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) := hsplit.symm
    _ ≤ ENNReal.ofReal ((N : ℝ) * C₀) + 1 := add_le_add hsmall hlarge
    _ = ENNReal.ofReal ((N : ℝ) * C₀ + 1) := by
      rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hC₀nonneg) (by positivity),
        ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hCsum

end DeGiorgi
end

end

section
/-!
# Actual Minkowski volume of finite-cutoff strata on a two-ball source

The genuine B2 packing producer is called once. Every scale uses a finite
internal separated net in the SAME actual finite-cutoff stratum. Neither a
mass bound nor a local refinement conclusion is supplied as an input.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- Uniform open-neighborhood volume for the actual quantitative strata of a
stationary map on B2. The first inequality is literal inclusion of the all-scale
stratum in its finite-cutoff version, with the same witness and tolerance. -/
theorem exists_uniform_minkowski_volume_of_quantitativeStratumAtScale_ball_two
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ D > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 2)),
      IsDomainStationary hu →
      (∫ z in ball o 2, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ r : ℝ, 0 < r → r < 1 →
        volume (thickening r (quantitativeStratum hu (ball o 1) k ε)) ≤
          volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ∧
        volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ≤
          ENNReal.ofReal D * ENNReal.ofReal r ^ (d - k) := by
  classical
  obtain ⟨C, hC, hpacking⟩ :=
    exists_uniform_packing_of_quantitativeStratumAtScale_ball_two d hd hΛ hε
  let V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hcoeff : 0 < 2 * C + 1 := by linarith only [hC]
  let D : ℝ := (V + 1) * (2 * C + 1) ^ d * C
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro n o u hu hstat henergy k hkd r hr hr1
  let S := quantitativeStratumAtScale hu (ball o 1) k ε r
  have hSunit : S ⊆ ball o 1 := fun _ hx => hx.1
  have hS : TotallyBounded S :=
    (isCompact_closedBall o 1).totallyBounded.subset (hSunit.trans ball_subset_closedBall)
  have hpack (J : Finset (EuclideanSpace ℝ (Fin d)))
      (hJ : ∀ x ∈ J, x ∈ S)
      (hdj : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
        Disjoint (ball x (C * r)) (ball y (C * r))) :
      ∑ _x ∈ J, ENNReal.ofReal r ^ k ≤ ENNReal.ofReal C := by
    have hh := hpacking o hu hstat henergy k hkd
      (fun x : J => (x : EuclideanSpace ℝ (Fin d))) (fun _ => r)
      (fun _ => ⟨hr, hr1⟩) (fun x => hJ x x.2)
      (fun x y hxy => hdj x x.2 y y.2 (fun he => hxy (Subtype.ext he)))
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul] using hh
  have hvol := Measure.thickening_le_of_finite_inflated_ball_packing volume k
    (by simpa only [finrank_euclideanSpace_fin] using hkd.le) S hS hCpos hr
    (ENNReal.ofReal C) hpack
  have hunit : ENNReal.ofReal V =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have hbound : volume (thickening r S) ≤
      ENNReal.ofReal D * ENNReal.ofReal r ^ (d - k) := by
    have hcoef : V * (2 * C + 1) ^ d * C ≤ D := by
      dsimp only [D]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : V ≤ V + 1)
          (pow_nonneg hcoeff.le d)) hCpos.le
    have hh := hvol
    simp only [finrank_euclideanSpace_fin, ← hunit] at hh
    apply hh.trans
    apply mul_le_mul' _ le_rfl
    calc
      ENNReal.ofReal V * ENNReal.ofReal (2 * C + 1) ^ d * ENNReal.ofReal C =
          ENNReal.ofReal (V * (2 * C + 1) ^ d * C) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hV (pow_nonneg hcoeff.le d)),
          ENNReal.ofReal_mul hV, ENNReal.ofReal_pow hcoeff.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hcoef
  refine ⟨?_, hbound⟩
  apply measure_mono (thickening_subset_of_subset r ?_)
  intro x hx
  exact ⟨hx.1, fun s hs hs1 _hrs => hx.2 s hs hs1⟩

end DeGiorgi
end

end
