/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.RefinementResidual
import HarmonicMaps.Analysis.Sobolev.RegularizedBaseline
import HarmonicMaps.MeasureTheory.SphericalHausdorff
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.QuantitativeStratification.Strata
import HarmonicMaps.QuantitativeStratification.StratumRefinementForest
import HarmonicMaps.MeasureTheory.SphericalPacking

import Mathlib.Topology.Compactness.Lindelof

/-!
# Actual outer energy refinement of one fixed all-scale stratum

after ActualFixedParentForestClosureDraft and its dependencies.
The genuine inner F closure is called once per literal physical parent state.
Every outer E edge lowers the SAME original-map baseline by a uniform positive
amount. Nonnegative actual energies therefore bound the outer depth before the
map is chosen. Finite-depth packing allows the E-content factor to exceed one.
This concerns one fixed all-positive-scale target, not varying-cutoff strata.
-/

section

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

private theorem outerEnergy_generation_le {V : Type*}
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

private theorem outerEnergy_countable_generation {V : Type*}
    (children : V → Set V) (hc : ∀ v, (children v).Countable)
    (n : ℕ) (root : V) :
    (refinementMarkers children (id : V → V) (fun _ => ∅) n root).Countable := by
  induction n generalizing root with
  | zero =>
      simpa only [refinementMarkers, id_eq] using (countable_singleton root)
  | succ n ih =>
      simpa only [refinementMarkers, empty_union] using
        (hc root).biUnion (fun v _ => ih v)

/-- Actual stationary maps have uniform packing and an almost-everywhere global
Lipschitz-image cover for each fixed subset of their all-positive-scale stratum.
The local analytic refinement data are constructed, not assumed. The two
refinements have different roles: contracting F content closes an inner process,
whereas strict original-baseline descent terminates the outer E process. -/
theorem exists_uniform_packing_lipschitz_cover_of_quantitativeStratum
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ W : Set (EuclideanSpace ℝ (Fin d)),
      W ⊆ quantitativeStratum hu (ball o 1) k ε →
      (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
        (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
          (W \ ⋃ j, range (f j)) = 0) ∧
      ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
        Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
        (∀ i, ball (x i) (s i) ⊆ ball o 4) →
        (∀ i, (ball (x i) (s i / 2) ∩ W).Nonempty) →
        ∑' i, ENNReal.ofReal (s i) ^ k ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨ξ, hξ, χ, _hχ, _hχcap, CE, hCE, CP, hCP, hstep⟩ :=
    exists_actual_fixed_parent_stratum_cover d hd hΛ hε
  let a : ℝ := min ξ 1 / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  let B : ℝ := ‖(16 : ℝ) ^ (2 - (d : ℝ))‖ * Λ
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) hΛ
  obtain ⟨D, hD⟩ := exists_nat_gt (B / a)
  have hdepth : B < (D : ℝ) * a := (div_lt_iff₀ ha).mp hD
  let C : ℝ := (4 : ℝ) ^ d + (16 : ℝ) ^ d * max CP 1 *
    ∑ j ∈ Finset.range (D + 1), CE ^ j
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n o u hu hstat henergy k hkd W hW
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ := (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
  by_cases hWe : W = ∅
  · subst W
    refine ⟨⟨fun _ _ => 0, fun _ => ⟨0, LipschitzWith.const _⟩, by simp⟩, ?_⟩
    intro I x s _hdj _hw hm
    have hI : IsEmpty I := ⟨fun i => by simpa only [inter_empty, Set.not_nonempty_empty] using hm i⟩
    let : IsEmpty I := hI
    simp
  have hWne : W.Nonempty := Set.nonempty_iff_ne_empty.mpr hWe
  have hWunit : W ⊆ ball o 1 := fun z hz => (hW hz).1
  let V := {v : EuclideanSpace ℝ (Fin d) × ℝ //
    0 < v.2 ∧ (v.2 ≤ 1 / 32 ∨ (v.1 = o ∧ v.2 = 1)) ∧
      (ball v.1 v.2 ∩ W).Nonempty}
  let c : V → EuclideanSpace ℝ (Fin d) := fun v => v.1.1
  let r : V → ℝ := fun v => v.1.2
  have hrootMeet : (ball o 1 ∩ W).Nonempty := by
    obtain ⟨z, hz⟩ := hWne
    exact ⟨z, hWunit hz, hz⟩
  let root : V := ⟨(o, 1), zero_lt_one, Or.inr ⟨rfl, rfl⟩, hrootMeet⟩
  have hlocal (v : V) := hstep o hu hstat henergy k hkd W hW
    (c v) (r v) v.2.1 v.2.2.1 v.2.2.2
  choose U I hI x s hU hcover hrect hE hsum hpacking using hlocal
  have hrone (v : V) : r v ≤ 1 := by
    rcases v.2.2.1 with hv | ⟨_, hv⟩
    · linarith only [hv]
    · exact hv.le
  let next (v : V) (i : I v) : V :=
    ⟨(x v i, s v i), (hE v i).1,
      Or.inl (by have hh := (hE v i).2.1; have hh' := hrone v; linarith only [hh, hh']),
      by obtain ⟨z, hzball, hzW, _hzparent⟩ := (hE v i).2.2.2.1
         exact ⟨z, hzball, hzW⟩⟩
  let children : V → Set V := fun v => range (next v)
  let M : V → ℝ := fun v => sSup
    ((fun z => regularizedDirichletEnergy hu z (16 * r v)) '' ball (c v) (r v))
  have hb (v : V) : BddAbove
      ((fun z => regularizedDirichletEnergy hu z (16 * r v)) '' ball (c v) (r v)) := by
    refine ⟨‖(16 * r v) ^ (2 - (d : ℝ))‖ *
      (∫ z in ball o 20, weakEnergyDensity hu z), ?_⟩
    rintro t ⟨z, _hz, rfl⟩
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
    rintro t ⟨z, _hz, rfl⟩
    simp only [mul_one]
    have hzbound : regularizedDirichletEnergy hu z 16 ≤
        ‖(16 : ℝ) ^ (2 - (d : ℝ))‖ * (∫ z in ball o 20, weakEnergyDensity hu z) :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
        norm_regularizedDirichletEnergy_le hu z 16)
    exact hzbound.trans (mul_le_mul_of_nonneg_left henergy (norm_nonneg _))
  have hchild (v w : V) (hw : w ∈ children v) :
      dist (c w) (c v) < 2 * r v ∧ r w ≤ r v / 32 := by
    obtain ⟨i, rfl⟩ := hw
    have hsi : 0 < s v i := (hE v i).1
    exact ⟨(hE v i).2.2.1 (mem_ball_self (mul_pos (by norm_num) hsi)),
      (hE v i).2.1⟩
  have hgap (v w : V) (hw : w ∈ children v) : M w ≤ M v - a := by
    obtain ⟨i, rfl⟩ := hw
    exact (hE v i).2.2.2.2.le
  have hchildCount (v : V) : (children v).Countable := by
    let : Countable (I v) := hI v
    exact countable_range (next v)
  have hcontent (v : V) : (∑' w : children v, ENNReal.ofReal (r w) ^ k) ≤
      ENNReal.ofReal (CE * r v ^ k) := by
    let e : I v → children v := fun i => ⟨next v i, mem_range_self i⟩
    have he : Function.Surjective e := by
      intro w
      obtain ⟨i, hi⟩ := w.2
      exact ⟨i, Subtype.ext hi⟩
    have hh := ENNReal.tsum_le_tsum_comp_of_surjective he
      (fun w : children v => ENNReal.ofReal (r w) ^ k)
    apply hh.trans
    change (∑' i : I v, ENNReal.ofReal (s v i) ^ k) ≤
      ENNReal.ofReal (CE * r v ^ k)
    have hrv : 0 ≤ r v := v.2.1.le
    rw [ENNReal.ofReal_mul hCE.le, ENNReal.ofReal_pow hrv]
    exact hsum v
  let G (j : ℕ) (v : V) := refinementMarkers children (id : V → V) (fun _ => ∅) j v
  have hlevel (j : ℕ) (v : V) (hv : v ∈ G j root) : j < D := by
    have hj := outerEnergy_generation_le children M a hgap j root v hv
    have hn := hMnonneg v
    by_contra hnot
    have hDj : (D : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hnot)
    have hh := mul_le_mul_of_nonneg_right hDj ha.le
    linarith only [hj, hn, hh, hMroot, hdepth]
  let Reach : Set V := ⋃ j, G j root
  have hReach : Reach.Countable := countable_iUnion fun j =>
    outerEnergy_countable_generation children hchildCount j root
  let : Countable Reach := hReach
  have hcover' (v : V) : W ∩ ball (c v) (r v) ⊆
      U v ∪ ⋃ w ∈ children v, ball (c w) (r w) := by
    intro z hz
    rcases hcover v hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion₂.mpr ⟨next v i, mem_range_self i, hi⟩)
  have hWterminal : W ⊆ ⋃ v : Reach, U v := by
    intro z hzW
    by_contra hn
    have havoid : ∀ j v, v ∈ G j root → z ∉ U v := by
      intro j v hv hz
      exact hn (mem_iUnion.mpr ⟨⟨v, mem_iUnion.mpr ⟨j, hv⟩⟩, hz⟩)
    obtain ⟨v, hv, _hm, _hz, _hr⟩ := Metric.exists_descendant_ball_of_local_cover
      children c r U U W (q := (1 / 32 : ℝ)) (by norm_num)
      (fun v w hw => by simpa only [div_eq_mul_inv, one_mul, mul_comm] using
        (hchild v w hw).2) hcover' hzW havoid (hWunit hzW) D
    exact (Nat.lt_irrefl D) (hlevel D v hv)
  have hWmarkers : W ⊆ refinementMarkers children c U D root := by
    intro z hzW
    obtain ⟨v, hz⟩ := mem_iUnion.mp (hWterminal hzW)
    obtain ⟨j, hv⟩ := mem_iUnion.mp v.2
    have hj := hlevel j v hv
    have hh := Metric.mem_refinementMarkers_of_terminal_descendant
      children c U hv hz (D - (j + 1))
    simpa only [show D - (j + 1) + j + 1 = D by omega] using hh
  have hrectW : ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧ μ (W \ ⋃ j, range (f j)) = 0 := by
    apply Measure.exists_lipschitz_sequence_cover_ae_of_countable_pieces μ W
      (fun v : Reach => U v) ?_ (fun v => hrect v)
    have he : W \ ⋃ v : Reach, U v = ∅ := sdiff_eq_empty.mpr hWterminal
    rw [he, measure_empty]
  refine ⟨hrectW, ?_⟩
  intro J y t hdj hw hm
  have hlocalPack (v : V) (J' : Type) [Fintype J'] [DecidableEq J']
      (F : Finset J') (z : J' → EuclideanSpace ℝ (Fin d)) (b : J' → ℝ)
      (hbpos : ∀ i ∈ F, 0 < b i)
      (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
        Disjoint (ball (z i) (b i)) (ball (z j) (b j)))
      (hwindow : ∀ i ∈ F, ball (z i) (b i) ⊆ ball (c v) (4 * r v))
      (hmeet : ∀ i ∈ F, (ball (z i) (b i / 2) ∩
        (U v ∪ c '' children v)).Nonempty) :
      ∑ i ∈ F, b i ^ k ≤ CP * r v ^ k := by
    have hh := hpacking v (fun i : F => z i) (fun i : F => b i)
      (fun i j hij => hdis i i.2 j j.2 (fun he => hij (Subtype.ext he)))
      (fun i => hwindow i i.2) (fun i => by
        obtain ⟨w, hwball, hwm⟩ := hmeet i i.2
        refine ⟨w, hwball, ?_⟩
        rcases hwm with hwu | ⟨v', hv', heq⟩
        · exact Or.inl hwu
        · obtain ⟨l, hl⟩ := hv'
          exact Or.inr ⟨l, (congrArg c hl).trans heq⟩)
    have hfinite : (∑ i ∈ F, ENNReal.ofReal (b i) ^ k) ≤
        ENNReal.ofReal (CP * r v ^ k) := by
      have hrv : 0 ≤ r v := v.2.1.le
      rw [← Finset.tsum_subtype, ENNReal.ofReal_mul hCP.le, ENNReal.ofReal_pow hrv]
      exact hh
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCP.le (pow_nonneg v.2.1.le k))).mp
    calc
      ENNReal.ofReal (∑ i ∈ F, b i ^ k) = ∑ i ∈ F, ENNReal.ofReal (b i) ^ k := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => pow_nonneg (hbpos i hi).le k)]
        exact Finset.sum_congr rfl fun i hi => ENNReal.ofReal_pow (hbpos i hi).le k
      _ ≤ _ := hfinite
  have hp := Metric.tsum_pow_le_of_refinementForest_geom_sum
    children {root} c r U D k CP (fun v => v.2.1)
    (fun v z hz => ball_subset_ball (by linarith only [v.2.1]) (hU v hz).2)
    (fun v w hvw => (hchild v w hvw).1) (fun v w hvw => (hchild v w hvw).2)
    hCE.le hcontent (fun _ v _ => hlocalPack v)
    y t o (by norm_num : (0 : ℝ) ≤ 4) hw hdj
    (fun i => by
      obtain ⟨z, hzball, hzW⟩ := hm i
      exact ⟨z, hzball, mem_iUnion₂.mpr ⟨root, Finset.mem_singleton_self _, hWmarkers hzW⟩⟩)
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.sum_singleton,
    r, root, one_pow, mul_one]
  have h4 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd.le
  have h16 : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hkd.le
  exact add_le_add h4 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h16 (by positivity)) (by positivity))

end DeGiorgi
end

end

section
/-!
One actual outer producer call supplies both
the Lipschitz cover and genuine packing; finite spherical and raw Hausdorff
mass are derived from that packing, with constants uniform in proper rank.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

/-- Uniform finite raw Hausdorff mass and countable rectifiability for any fixed
subset of an actual all-positive-scale quantitative stratum. This is not the
varying-cutoff disjoint-ball conclusion. -/
theorem exists_uniform_hausdorff_mass_lipschitz_cover_of_quantitativeStratum
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ W : Set (EuclideanSpace ℝ (Fin d)),
      W ⊆ quantitativeStratum hu (ball o 1) k ε →
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))) W ≤
        ENNReal.ofReal C ∧
      ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
        (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (W \ ⋃ j, range (f j)) = 0 := by
  classical
  obtain ⟨C₀, hC₀, hmain⟩ :=
    exists_uniform_packing_lipschitz_cover_of_quantitativeStratum d hd hΛ hε
  refine ⟨(8 : ℝ) ^ d * C₀, by positivity, ?_⟩
  intro n o u hu hstat henergy k hkd W hW
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨⟨f, hf, hnull⟩, hpacking⟩ := hmain o hu hstat henergy k hkd W hW
  have hWunit : W ⊆ ball o 1 := fun z hz => (hW hz).1
  have htotal : TotallyBounded W :=
    TotallyBounded.subset (hWunit.trans ball_subset_closedBall)
      (isCompact_closedBall o 1).totallyBounded
  have hpack (J : Finset (EuclideanSpace ℝ (Fin d))) (hJ : ∀ x ∈ J, x ∈ W)
      (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
      (hdj : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (ball x t) (ball y t)) :
      ∑ x ∈ J, ENNReal.ofReal t ^ k ≤ ENNReal.ofReal C₀ := by
    have hw (x : J) : ball (x : EuclideanSpace ℝ (Fin d)) t ⊆ ball o 4 := by
      intro z hz
      have hx : dist (x : EuclideanSpace ℝ (Fin d)) o < 1 := hWunit (hJ x x.2)
      have hzx : dist z (x : EuclideanSpace ℝ (Fin d)) < t := hz
      change dist z o < 4
      have htri := dist_triangle z (x : EuclideanSpace ℝ (Fin d)) o
      linarith only [htri, hx, hzx, ht1]
    have hh := hpacking (fun x : J => (x : EuclideanSpace ℝ (Fin d))) (fun _ => t)
      (fun x y hxy => hdj x x.2 y y.2 (fun he => hxy (Subtype.ext he))) hw
      (fun x => ⟨x, mem_ball_self (by linarith only [ht]), hJ x x.2⟩)
    rw [← Finset.tsum_subtype]
    exact hh
  have hmass := Measure.sphericalHausdorffMeasure_le_of_finite_centered_packing
    k W htotal (r₀ := 1) zero_lt_one (ENNReal.ofReal C₀) hpack
  have hraw := Measure.hausdorffMeasure_le_two_pow_sphericalHausdorffMeasure
    (X := EuclideanSpace ℝ (Fin d)) k W
  simp only [Measure.smul_apply, smul_eq_mul] at hraw
  have hH : (Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))) W ≤ ENNReal.ofReal ((8 : ℝ) ^ d * C₀) := by
    calc
      _ ≤ (2 : ℝ≥0∞) ^ k *
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d))) W := hraw
      _ ≤ (2 : ℝ≥0∞) ^ k * ((4 : ℝ≥0∞) ^ k * ENNReal.ofReal C₀) :=
        mul_le_mul' le_rfl hmass
      _ = (8 : ℝ≥0∞) ^ k * ENNReal.ofReal C₀ := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ (8 : ℝ≥0∞) ^ d * ENNReal.ofReal C₀ :=
        mul_le_mul' (pow_le_pow_right₀ (by norm_num) hkd.le) le_rfl
      _ = ENNReal.ofReal ((8 : ℝ) ^ d * C₀) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
  exact ⟨hH, f, hf, (Measure.sphericalHausdorffMeasure_null_iff k _).mp hnull⟩

end DeGiorgi
end

end

section
/-!
# Returning actual stratum mass and rectifiability to the original B2 source

Fixed radius-1/20 charts retain the original
witness and one-way stratum failure. Their B20 source energy has one uniform
budget chosen before the map. Actual Hausdorff image estimates and a finite
cover then recover the original B1 target. No variable-cutoff claim is made.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

/-- Uniform finite raw Hausdorff mass and an almost-everywhere global Lipschitz
cover of the all-positive-scale quantitative stratum of an actual stationary
B2 map. Constants precede the map and proper rank. The affine charts and their
restricted witnesses are constructed from this original map. -/
theorem exists_uniform_hausdorff_mass_lipschitz_cover_of_quantitativeStratum_ball_two
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 2)),
      IsDomainStationary hu →
      (∫ z in ball o 2, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d →
      let W := quantitativeStratum hu (ball o 1) k ε
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))) W ≤
        ENNReal.ofReal C ∧
      ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
        (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (W \ ⋃ j, range (f j)) = 0 := by
  classical
  let R : ℝ := 1 / 20
  have hR : 0 < R := by norm_num [R]
  have hR1 : R ≤ 1 := by norm_num [R]
  let B : ℝ := (20 : ℝ) ^ ((d : ℝ) - 2) * Λ
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hΛ
  obtain ⟨C₀, hC₀, hmain⟩ :=
    exists_uniform_hausdorff_mass_lipschitz_cover_of_quantitativeStratum d hd hB hε
  obtain ⟨N, hroots⟩ := exists_uniform_finite_internal_relative_ball_cover
    (E := EuclideanSpace ℝ (Fin d)) R hR
  refine ⟨((N : ℝ) + 1) * C₀, by positivity, ?_⟩
  intro n o u hu hstat henergy k hkd
  let W := quantitativeStratum hu (ball o 1) k ε
  let μ := (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
  have hWunit : W ⊆ ball o 1 := fun z hz => hz.1
  obtain ⟨J, hJ, hcard, hrootCover⟩ := hroots o 1 zero_lt_one W hWunit
  let S (b : J) := W ∩ ball (b : EuclideanSpace ℝ (Fin d)) R
  have hcover : W ⊆ ⋃ b : J, S b := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (hrootCover hz)
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hz, by simpa only [mul_one] using hzb⟩
  have hchart (b : J) : μ (S b) ≤ ENNReal.ofReal C₀ ∧
      ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧ μ (S b \ ⋃ j, range (f j)) = 0 := by
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z => (b : EuclideanSpace ℝ (Fin d)) + R • z
    have hsource : ball (b : EuclideanSpace ℝ (Fin d)) 1 ⊆ ball o 2 := by
      intro z hz
      have hb : dist (b : EuclideanSpace ℝ (Fin d)) o < 1 := hWunit (hJ b b.2)
      have hz' : dist z (b : EuclideanSpace ℝ (Fin d)) < 1 := hz
      change dist z o < 2
      have ht := dist_triangle z (b : EuclideanSpace ℝ (Fin d)) o
      linarith only [ht, hb, hz']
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
    let Z := F ⁻¹' S b
    have hpreBall : F ⁻¹' ball (b : EuclideanSpace ℝ (Fin d)) R =
        ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa only [smul_zero, add_zero, mul_one] using
        preimage_add_smul_ball (b : EuclideanSpace ℝ (Fin d))
          (0 : EuclideanSpace ℝ (Fin d)) hR 1
    have hrestriction : F ⁻¹' W ⊆ quantitativeStratum hv (F ⁻¹' ball o 1) k ε := by
      simpa only [zero_div, quantitativeStratumAtScale_zero] using
        preimage_quantitativeStratumAtScale_subset_restrict_compAddSmul
          hu (ball o 1) k ε 0 (b : EuclideanSpace ℝ (Fin d)) hR hR1 isOpen_ball hpull
    have hZ : Z ⊆ quantitativeStratum hv (ball (0 : EuclideanSpace ℝ (Fin d)) 1) k ε := by
      intro z hz
      have hzball : z ∈ F ⁻¹' ball (b : EuclideanSpace ℝ (Fin d)) R := hz.2
      rw [hpreBall] at hzball
      exact ⟨hzball, (hrestriction hz.1).2⟩
    obtain ⟨hmass, g, hg, hnull⟩ := hmain 0 hv hvstat hvenergy k hkd Z hZ
    have hFsur : Function.Surjective F := by
      intro y
      refine ⟨R⁻¹ • (y - (b : EuclideanSpace ℝ (Fin d))), ?_⟩
      dsimp only [F]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      abel
    have himage : F '' Z = S b := Set.image_preimage_eq (S b) hFsur
    have hFLip : LipschitzWith 1 F := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      change ‖(b : EuclideanSpace ℝ (Fin d)) + R • z -
        ((b : EuclideanSpace ℝ (Fin d)) + R • w)‖ ≤ (1 : ℝ) * ‖z - w‖
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hR.le, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hR1
    have hmassPhysical : μ (S b) ≤ ENNReal.ofReal C₀ := by
      have hh := hFLip.hausdorffMeasure_image_le (Nat.cast_nonneg k) Z
      simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul, himage] at hh
      exact hh.trans hmass
    let f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
      fun j => F ∘ g j
    have hf : ∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j) := by
      intro j
      obtain ⟨K, hK⟩ := hg j
      refine ⟨K, ?_⟩
      simpa only [one_mul] using hFLip.comp hK
    have hphysicalNull : μ (S b \ ⋃ j, range (f j)) = 0 := by
      have hsub : S b \ ⋃ j, range (f j) ⊆ F '' (Z \ ⋃ j, range (g j)) := by
        rintro y ⟨hy, hn⟩
        obtain ⟨z, hz, rfl⟩ := (show y ∈ F '' Z from himage.symm ▸ hy)
        refine ⟨z, ⟨hz, ?_⟩, rfl⟩
        intro hzg
        obtain ⟨j, v, hvz⟩ := mem_iUnion.mp hzg
        apply hn
        exact mem_iUnion.mpr ⟨j, v, congrArg F hvz⟩
      apply measure_mono_null hsub
      apply le_antisymm _ zero_le
      have hh := hFLip.hausdorffMeasure_image_le (Nat.cast_nonneg k)
        (Z \ ⋃ j, range (g j))
      simpa only [hnull, mul_zero] using hh
    exact ⟨hmassPhysical, f, hf, hphysicalNull⟩
  have hmass : μ W ≤ ENNReal.ofReal (((N : ℝ) + 1) * C₀) := by
    calc
      μ W ≤ μ (⋃ b : J, S b) := measure_mono hcover
      _ ≤ ∑' b : J, μ (S b) := measure_iUnion_le _
      _ ≤ ∑' _b : J, ENNReal.ofReal C₀ := ENNReal.tsum_le_tsum fun b => (hchart b).1
      _ = (J.card : ℝ≥0∞) * ENNReal.ofReal C₀ := by rw [tsum_fintype]; simp
      _ = ENNReal.ofReal ((J.card : ℝ) * C₀) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N : ℝ) + 1) * C₀) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ hC₀.le
        have hc : (J.card : ℝ) ≤ N := by exact_mod_cast hcard
        linarith only [hc]
  refine ⟨hmass, ?_⟩
  apply Measure.exists_lipschitz_sequence_cover_ae_of_countable_pieces μ W S ?_
    (fun b => (hchart b).2)
  rw [sdiff_eq_empty.mpr hcover, measure_empty]

end DeGiorgi
end

end

section
/-!
# Local rectifiability of the actual classical tangent-pair stratum

The existing literal countable stratum identity and the actual B2 quantitative
mass/cover endpoint give one Lipschitz sequence on the SAME radius-one query
window. No finite mass of the full classical stratum is asserted.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

/-- A stationary map with a fixed closed bounded target has a countable
Lipschitz cover of its actual proper-rank classical stratum in the unit query
ball, modulo actual Hausdorff measure zero. The radius-two source and all
literal tangent pairs are unchanged. -/
theorem IsDomainStationary.exists_lipschitz_cover_classicalStratum_inter_unitBall
    {d n : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball p 2)}
    (h : IsDomainStationary hu) {k : ℕ} (hk : k < d)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict (ball p 2), u x ∈ K) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
        ((classicalStratum u (ball p 2) k ∩ ball p 1) \ ⋃ j, range (f j)) = 0 := by
  classical
  let Λ : ℝ := ∫ z in ball p 2, weakEnergyDensity hu z
  have hΛ : 0 ≤ Λ := integral_nonneg (weakEnergyDensity_nonneg hu)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j =>
    quantitativeStratum hu (ball p 1) k (1 / ((j : ℝ) + 1))
  have hunion : classicalStratum u (ball p 2) k ∩ ball p 1 = ⋃ j, S j :=
    classicalStratum_inter_unitBall_eq_iUnion_quantitativeStratum p h hK hKb himage k
  apply Measure.exists_lipschitz_sequence_cover_ae_of_countable_pieces
    (Measure.hausdorffMeasure (k : ℝ))
    (classicalStratum u (ball p 2) k ∩ ball p 1) S
  · rw [← hunion, sdiff_self, measure_empty]
  · intro j
    obtain ⟨C, _hC, hmain⟩ :=
      exists_uniform_hausdorff_mass_lipschitz_cover_of_quantitativeStratum_ball_two
        d (lt_of_le_of_lt (Nat.zero_le k) hk) hΛ
        (show 0 < 1 / ((j : ℝ) + 1) by positivity)
    obtain ⟨_hmass, f, hf, hnull⟩ := hmain p hu h (le_refl Λ) k hk
    exact ⟨f, hf, hnull⟩

end DeGiorgi
end

end

section
/-!
# Rectifiability on the whole open source

Actual contained affine charts and one-way quantitative failure pullback give
countable covers on an arbitrary open source. The reciprocal-tolerance identity
then covers the literal classical stratum of the SAME original map. No tangent
pair transport, global mass bound, or common-plane assertion is imposed.

Contained charts use actual source restriction and Hausdorff-image estimates.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi

private theorem IsDomainStationary.lipschitz_cover_quantitativeStratum_inter_ball
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω}
    (h : IsDomainStationary hu) (hΩ : IsOpen Ω)
    (A : Set (EuclideanSpace ℝ (Fin d))) {k : ℕ} (hk : k < d)
    {ε : ℝ} (hε : 0 < ε) (p : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hsource : ball p (2 * R) ⊆ Ω) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
        ((quantitativeStratum hu A k ε ∩ ball p R) \ ⋃ j, range (f j)) = 0 := by
  classical
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => p + R • z
  have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ F ⁻¹' Ω :=
    ball_subset_blowup_domain p hsource hR (le_of_eq (mul_comm R 2))
  let hv := fun j => ((hu j).compAddSmul p hR.ne').restrict isOpen_ball hpull
  have hvstat : IsDomainStationary hv :=
    (h.compAddSmul p hR.ne').restrict (hΩ.measurableSet.preimage (by fun_prop))
      isOpen_ball hpull
  let B : ℝ := ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 2, weakEnergyDensity hv z
  have hB : 0 ≤ B := integral_nonneg (weakEnergyDensity_nonneg hv)
  obtain ⟨C, _hC, hmain⟩ :=
    exists_uniform_hausdorff_mass_lipschitz_cover_of_quantitativeStratum_ball_two
      d (lt_of_le_of_lt (Nat.zero_le k) hk) hB hε
  obtain ⟨_hmass, g, hg, hnull⟩ := hmain 0 hv hvstat (le_refl B) k hk
  let S := quantitativeStratum hu A k ε ∩ ball p R
  let Z := F ⁻¹' S
  have hpreBall : F ⁻¹' ball p R = ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simpa only [smul_zero, add_zero, mul_one] using
      preimage_add_smul_ball p (0 : EuclideanSpace ℝ (Fin d)) hR 1
  have hrestriction : F ⁻¹' quantitativeStratum hu A k ε ⊆
      quantitativeStratum hv (F ⁻¹' A) k ε := by
    simpa only [zero_div, quantitativeStratumAtScale_zero] using
      preimage_quantitativeStratumAtScale_subset_restrict_compAddSmul
        hu A k ε 0 p hR hR1 isOpen_ball hpull
  have hZ : Z ⊆ quantitativeStratum hv (ball (0 : EuclideanSpace ℝ (Fin d)) 1) k ε := by
    intro z hz
    have hzball : z ∈ F ⁻¹' ball p R := hz.2
    rw [hpreBall] at hzball
    exact ⟨hzball, (hrestriction hz.1).2⟩
  have hnullZ : (Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))) (Z \ ⋃ j, range (g j)) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hZ) hnull
  have hFsur : Function.Surjective F := by
    intro y
    refine ⟨R⁻¹ • (y - p), ?_⟩
    dsimp only [F]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have himage : F '' Z = S := Set.image_preimage_eq S hFsur
  have hFLip : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    change ‖p + R • z - (p + R • w)‖ ≤ (1 : ℝ) * ‖z - w‖
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hR1
  let f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) :=
    fun j => F ∘ g j
  refine ⟨f, ?_, ?_⟩
  · intro j
    obtain ⟨L, hL⟩ := hg j
    exact ⟨L, by simpa only [one_mul] using hFLip.comp hL⟩
  · have hsub : S \ ⋃ j, range (f j) ⊆ F '' (Z \ ⋃ j, range (g j)) := by
      rintro y ⟨hy, hn⟩
      obtain ⟨z, hz, rfl⟩ := (show y ∈ F '' Z from himage.symm ▸ hy)
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      intro hzg
      obtain ⟨j, v, hvz⟩ := mem_iUnion.mp hzg
      exact hn (mem_iUnion.mpr ⟨j, v, congrArg F hvz⟩)
    apply measure_mono_null hsub
    apply le_antisymm _ zero_le
    have hh := hFLip.hausdorffMeasure_image_le (Nat.cast_nonneg k)
      (Z \ ⋃ j, range (g j))
    simpa only [hnullZ, mul_zero] using hh

/-- On the whole open source, the actual all-positive-scale proper-rank
quantitative stratum has a countable global Lipschitz cover modulo Hausdorff
measure zero. No uniform total mass on the source is asserted. -/
theorem IsDomainStationary.exists_lipschitz_cover_quantitativeStratum_on_open
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω}
    (h : IsDomainStationary hu) (hΩ : IsOpen Ω)
    {k : ℕ} (hk : k < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
        (quantitativeStratum hu Ω k ε \ ⋃ j, range (f j)) = 0 := by
  classical
  have hrad (p : Ω) : ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      ball (p : EuclideanSpace ℝ (Fin d)) (2 * R) ⊆ Ω := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ p p.2
    refine ⟨min 1 (ρ / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
    apply Subset.trans (ball_subset_ball ?_) hball
    have hh := min_le_right (1 : ℝ) (ρ / 2)
    linarith only [hh]
  choose R hR hR1 hsource using hrad
  let U (p : Ω) : Set (EuclideanSpace ℝ (Fin d)) := ball p (R p)
  have hcoverΩ : Ω ⊆ ⋃ p : Ω, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hR _)⟩
  obtain ⟨J, hJ, hJcover⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    U (fun _ => isOpen_ball) hcoverΩ
  let : Countable J := hJ.to_subtype
  let S (p : J) := quantitativeStratum hu Ω k ε ∩ U p.1
  have hcover : quantitativeStratum hu Ω k ε ⊆ ⋃ p : J, S p := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hJcover hx.1)
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hx, hxp⟩
  apply Measure.exists_lipschitz_sequence_cover_ae_of_countable_pieces
    (Measure.hausdorffMeasure (k : ℝ)) (quantitativeStratum hu Ω k ε) S
  · rw [sdiff_eq_empty.mpr hcover, measure_empty]
  · intro p
    exact h.lipschitz_cover_quantitativeStratum_inter_ball hΩ Ω hk hε p.1
      (hR p.1) (hR1 p.1) (hsource p.1)

/-- The literal classical tangent-pair stratum of a stationary map with a fixed
closed bounded target is countably Lipschitz covered on its ENTIRE open source,
modulo raw Hausdorff measure zero. Tangent pairs are those of the original map;
no common plane, finite total stratum mass, or manifold transport is asserted. -/
theorem IsDomainStationary.exists_lipschitz_cover_classicalStratum_on_open
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω}
    (h : IsDomainStationary hu) (hΩ : IsOpen Ω) {k : ℕ} (hk : k < d)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
        (classicalStratum u Ω k \ ⋃ j, range (f j)) = 0 := by
  classical
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j =>
    quantitativeStratum hu Ω k (1 / ((j : ℝ) + 1))
  have hA : ∀ x ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ Ω := Metric.isOpen_iff.mp hΩ
  have hunion : classicalStratum u Ω k = ⋃ j, S j :=
    classicalStratum_eq_iUnion_quantitativeStratum_reciprocal
      h hΩ Ω hA hK hKb himage k
  apply Measure.exists_lipschitz_sequence_cover_ae_of_countable_pieces
    (Measure.hausdorffMeasure (k : ℝ)) (classicalStratum u Ω k) S
  · rw [← hunion, sdiff_self, measure_empty]
  · intro j
    exact h.exists_lipschitz_cover_quantitativeStratum_on_open hΩ hk (by positivity)

end DeGiorgi
end

end
