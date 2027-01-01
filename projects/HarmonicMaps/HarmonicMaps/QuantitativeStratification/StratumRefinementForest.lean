/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.RefinementResidual
import HarmonicMaps.QuantitativeStratification.StratumRefinement
import HarmonicMaps.Analysis.Normed.RelativeBallCover
import HarmonicMaps.MeasureTheory.CountableLipschitzCover

/-!
# An actual F forest inside one fixed outer energy parent

after ActualFixedParentRefinementDraft and FiniteRelativeRootCoverDraft.
The local data are selected from the actual stationary-map producer. States are
literal physical center/radius pairs meeting the SAME fixed target. Duplicate
F labels may give one state; this only decreases their nonnegative content.
The existing center-free reachability recursion and actual residual theorem
are reused. No local cover, packing, or cumulative gap is supplied as an input.
-/

section

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

private theorem actualForest_countable_generation {V : Type*}
    (children : V → Set V) (hc : ∀ v, (children v).Countable)
    (n : ℕ) (root : V) :
    (refinementMarkers children (id : V → V) (fun _ => ∅) n root).Countable := by
  induction n generalizing root with
  | zero =>
      simpa only [refinementMarkers, id_eq] using (countable_singleton root)
  | succ n ih =>
      simpa only [refinementMarkers, empty_union] using
        (hc root).biUnion (fun v _ => ih v)

/-- A genuine countable-child F forest for one fixed original-map parent.
Every emitted E-ball retains its actual local query and gains a strict gap
from that fixed parent. The remaining uncovered subset of the actual target
is null; auxiliary centers are never inserted into that residual. -/
theorem exists_actual_fixed_parent_stratum_forest
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ ξ > (0 : ℝ), ∃ Cpack > (0 : ℝ), ∃ Ccontent > (0 : ℝ),
      ∃ χ > (0 : ℝ), χ ≤ 1 / 64 ∧ ∃ N : ℕ,
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ W : Set (EuclideanSpace ℝ (Fin d)),
      W ⊆ quantitativeStratum hu (ball o 1) k ε →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → (R ≤ 1 / 32 ∨ (p = o ∧ R = 1)) →
      (ball p R ∩ W).Nonempty →
      let S := W ∩ ball p R
      let V := {v : EuclideanSpace ℝ (Fin d) × ℝ //
        0 < v.2 ∧ v.2 ≤ χ * R ∧ (ball v.1 v.2 ∩ S).Nonempty}
      let c : V → EuclideanSpace ℝ (Fin d) := fun v => v.1.1
      let r : V → ℝ := fun v => v.1.2
      let Mparent := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ∃ (roots : Finset V) (children : V → Set V)
        (Z : V → Set (EuclideanSpace ℝ (Fin d))) (IE : V → Type),
        (∀ v, Countable (IE v)) ∧
        ∃ (xe : ∀ v, IE v → EuclideanSpace ℝ (Fin d)) (re : ∀ v, IE v → ℝ),
          roots.card ≤ N ∧
          (∀ v ∈ roots, c v ∈ S ∧ r v = χ * R) ∧
          S ⊆ ⋃ v ∈ roots, ball (c v) (r v) ∧
          (∀ v, ball (c v) (20 * r v) ⊆ ball o 20) ∧
          (∀ v, Z v ⊆ ball (c v) (r v) ∩ S) ∧
          (∀ v, ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (Z v \ ⋃ j, range (f j)) = 0) ∧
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
            ENNReal.ofReal ((1 / 4 : ℝ) * r v ^ k)) ∧
          (∀ v, S ∩ ball (c v) (r v) ⊆
            (Z v ∪ ⋃ i, ball (xe v i) (re v i)) ∪
              ⋃ w ∈ children v, ball (c w) (r w)) ∧
          (∀ v, ∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
            Pairwise (fun i j => Disjoint (ball (x i) (s i)) (ball (x j) (s j))) →
            (∀ i, ball (x i) (s i) ⊆ ball (c v) (4 * r v)) →
            (∀ i, (ball (x i) (s i / 2) ∩
              (Z v ∪ range (xe v) ∪ c '' children v)).Nonempty) →
            ∑' i, ENNReal.ofReal (s i) ^ k ≤
              ENNReal.ofReal Cpack * ENNReal.ofReal (r v) ^ k) ∧
          let G (m : ℕ) (root : V) :=
            refinementMarkers children (id : V → V) (fun _ => ∅) m root
          (∀ m root, (G m root).Countable) ∧
          (⋃ root ∈ roots, ⋃ m, G m root).Countable ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (S \ ⋃ root ∈ roots, ⋃ m, ⋃ v ∈ G m root,
              (Z v ∪ ⋃ i, ball (xe v i) (re v i))) = 0 := by
  classical
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, χ, hχ, hχcap, hstep⟩ :=
    exists_actual_stratum_fixed_parent_refinement_step d hd hΛ hε
      (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N, hroots⟩ := exists_uniform_finite_internal_relative_ball_cover
    (E := EuclideanSpace ℝ (Fin d)) χ hχ
  refine ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, χ, hχ, hχcap, N, ?_⟩
  intro n o u hu hstat henergy k hkd W hW p R hR hparent hparentMeet
  let S := W ∩ ball p R
  let V := {v : EuclideanSpace ℝ (Fin d) × ℝ //
    0 < v.2 ∧ v.2 ≤ χ * R ∧ (ball v.1 v.2 ∩ S).Nonempty}
  let c : V → EuclideanSpace ℝ (Fin d) := fun v => v.1.1
  let r : V → ℝ := fun v => v.1.2
  have hlocal (v : V) := hstep o hu hstat henergy k hkd W hW p R hR hparent
    hparentMeet (c v) (r v) v.2.1 v.2.2.1 v.2.2.2
  choose hsource Z IE IF hIE hIF xe re xf rf hZ hrect hE hF hFsum hEsum
    hEmeet hFmeet hcover hEparent hFstate hpacking using hlocal
  let next (v : V) (i : IF v) : V :=
    ⟨(xf v i, rf v i), (hF v i).2.1, hFstate v i, hFmeet v i⟩
  let children : V → Set V := fun v => range (next v)
  have hchildCount (v : V) : (children v).Countable := by
    let : Countable (IF v) := hIF v
    exact countable_range (next v)
  have hchild (v w : V) (hw : w ∈ children v) :
      dist (c w) (c v) < 2 * r v ∧ r w ≤ r v / 32 := by
    obtain ⟨i, rfl⟩ := hw
    exact ⟨(hF v i).1, (hF v i).2.2.1⟩
  have hcontent (v : V) : (∑' w : children v, ENNReal.ofReal (r w) ^ k) ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * r v ^ k) := by
    let e : IF v → children v := fun i => ⟨next v i, mem_range_self i⟩
    have he : Function.Surjective e := by
      intro w
      obtain ⟨i, hi⟩ := w.2
      exact ⟨i, Subtype.ext hi⟩
    have hs := ENNReal.tsum_le_tsum_comp_of_surjective he
      (fun w : children v => ENNReal.ofReal (r w) ^ k)
    have hf : (∑' i : IF v, ENNReal.ofReal (rf v i) ^ k) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * r v ^ k) := by
      have hrv : 0 ≤ r v := v.2.1.le
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ENNReal.ofReal_pow hrv] using (hFsum v).le
    exact hs.trans hf
  have hcover' (v : V) : S ∩ ball (c v) (r v) ⊆
      (Z v ∪ ⋃ i, ball (xe v i) (re v i)) ∪
        ⋃ w ∈ children v, ball (c w) (r w) := by
    intro z hz
    rcases hcover v hz with hterminal | htail
    · exact Or.inl hterminal
    · obtain ⟨i, hi⟩ := mem_iUnion.mp htail
      exact Or.inr (mem_iUnion₂.mpr ⟨next v i, mem_range_self i, hi⟩)
  have hpack' (v : V) {I : Type}
      (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ)
      (hdisjoint : Pairwise (fun i j =>
        Disjoint (ball (x i) (s i)) (ball (x j) (s j))))
      (hwindow : ∀ i, ball (x i) (s i) ⊆ ball (c v) (4 * r v))
      (hmeet : ∀ i, (ball (x i) (s i / 2) ∩
        (Z v ∪ range (xe v) ∪ c '' children v)).Nonempty) :
      ∑' i, ENNReal.ofReal (s i) ^ k ≤
        ENNReal.ofReal Cpack * ENNReal.ofReal (r v) ^ k := by
    apply hpacking v x s hdisjoint hwindow
    intro i
    obtain ⟨z, hzball, hz⟩ := hmeet i
    refine ⟨z, hzball, ?_⟩
    rcases hz with hz | ⟨w, hw, hwz⟩
    · exact Or.inl hz
    · obtain ⟨j, hj⟩ := hw
      exact Or.inr ⟨j, (congrArg c hj).trans hwz⟩
  obtain ⟨C, hC, hCcard, hCcover⟩ := hroots p R hR S (fun _ hz => hz.2)
  let rootOf (z : C) : V := ⟨(z, χ * R), mul_pos hχ hR, le_rfl,
    ⟨z, mem_ball_self (mul_pos hχ hR), hC z z.2⟩⟩
  let roots : Finset V := Finset.univ.image rootOf
  have hrootCard : roots.card ≤ N := by
    calc
      roots.card ≤ Fintype.card C := by
        simpa only [Finset.card_univ] using
          (Finset.card_image_le (s := Finset.univ) (f := rootOf))
      _ = C.card := Fintype.card_coe C
      _ ≤ N := hCcard
  have hrootData (v : V) (hv : v ∈ roots) : c v ∈ S ∧ r v = χ * R := by
    obtain ⟨z, _hz, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hC z z.2, rfl⟩
  have hrootCover : S ⊆ ⋃ v ∈ roots, ball (c v) (r v) := by
    intro z hz
    obtain ⟨a, haC, hza⟩ := mem_iUnion₂.mp (hCcover hz)
    refine mem_iUnion₂.mpr ⟨rootOf ⟨a, haC⟩, ?_, hza⟩
    exact Finset.mem_image.mpr ⟨⟨a, haC⟩, Finset.mem_univ _, rfl⟩
  have hEdata (v : V) (i : IE v) :
      xe v i ∈ ball (c v) (2 * r v) ∧ 0 < re v i ∧ re v i ≤ r v / 2 ∧
      dist (xe v i) (c v) + 17 * re v i ≤ 20 * r v ∧ re v i ≤ R / 32 ∧
      ball (xe v i) (20 * re v i) ⊆ ball p (2 * R) ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * re v i)) ''
        ball (xe v i) (re v i)) <
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) -
          min ξ 1 / 2 ∧ (ball (xe v i) (re v i) ∩ S).Nonempty := by
    exact ⟨(hE v i).1, (hE v i).2.1, (hE v i).2.2.1, (hE v i).2.2.2.1,
      (hEparent v i).1, (hEparent v i).2.1, (hEparent v i).2.2, hEmeet v i⟩
  have hgen (m : ℕ) (root : V) :
      (refinementMarkers children (id : V → V) (fun _ => ∅) m root).Countable :=
    actualForest_countable_generation children hchildCount m root
  have hreachable :
      (⋃ root ∈ roots, ⋃ m,
        refinementMarkers children (id : V → V) (fun _ => ∅) m root).Countable :=
    roots.countable_toSet.biUnion (fun root _ => countable_iUnion (fun m => hgen m root))
  have hnull := Measure.hausdorffMeasure_forest_residual_eq_zero children roots c r
    (fun v => Z v ∪ ⋃ i, ball (xe v i) (re v i)) S k (fun v => v.2.1)
    (q := (1 / 32 : ℝ)) (η := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v w hw => by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using (hchild v w hw).2)
    hcontent hcover' hrootCover
  refine ⟨roots, children, Z, IE, hIE, xe, re, hrootCard, hrootData, hrootCover,
    hsource, hZ, hrect, hEdata, hEsum, hchildCount, hchild, hcontent, hcover',
    hpack', hgen, hreachable, ?_⟩
  apply le_antisymm _ zero_le
  exact (Measure.sphericalHausdorffMeasure_le_hausdorffMeasure k _).trans_eq hnull

end DeGiorgi
end

end

section
/-!
# Closure of an actual fixed-parent F forest

after ActualFixedParentForestDraft, the public generation-content
replacement of RefinementResidual, and CountableLipschitzCoverAEDraft.
The actual forest is constructed once. This file removes its infinite F tail,
retains all emitted E labels, and combines the actual null residual with the
countable returned Z covers. The outer E-depth construction remains separate.
-/

open Set Metric MeasureTheory DeGiorgi
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

private theorem actualForest_total_reachable_weight_le {V : Type*}
    (children : V → Set V) (roots : Finset V) (f : V → ℝ≥0∞)
    (hc : ∀ v, ∑' w : children v, f w ≤ (1 / 4 : ℝ≥0∞) * f v) :
    (∑' v : ⋃ root ∈ roots, ⋃ m,
      refinementMarkers children (id : V → V) (fun _ => ∅) m root, f v) ≤
        (4 / 3 : ℝ≥0∞) * ∑' root : roots, f root := by
  let G (m : ℕ) (root : V) :=
    refinementMarkers children (id : V → V) (fun _ => ∅) m root
  calc
    (∑' v : ⋃ root ∈ roots, ⋃ m, G m root, f v) ≤
        ∑' root : roots, ∑' v : ⋃ m, G m root, f v :=
      ENNReal.tsum_biUnion_le_tsum f (roots : Set V) (fun root => ⋃ m, G m root)
    _ ≤ ∑' root : roots, ∑' m, ∑' v : G m root, f v :=
      ENNReal.tsum_le_tsum fun root => ENNReal.tsum_iUnion_le_tsum f (fun m => G m root)
    _ ≤ ∑' root : roots, ∑' m, (1 / 4 : ℝ≥0∞) ^ m * f root := by
      apply ENNReal.tsum_le_tsum
      intro root
      exact ENNReal.tsum_le_tsum fun m =>
        Metric.tsum_refinement_generation_weight_le children f (1 / 4) hc m root
    _ = (4 / 3 : ℝ≥0∞) * ∑' root : roots, f root := by
      have hg : (∑' m : ℕ, (1 / 4 : ℝ≥0∞) ^ m) = (4 / 3 : ℝ≥0∞) := by
        rw [ENNReal.tsum_geometric]
        calc
          (1 - (1 / 4 : ℝ≥0∞))⁻¹ = ENNReal.ofReal (((1 : ℝ) - 1 / 4)⁻¹) := by
            rw [ENNReal.ofReal_inv_of_pos (by norm_num),
              ENNReal.ofReal_sub 1 (by norm_num),
              ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
            norm_num
          _ = ENNReal.ofReal (4 / 3 : ℝ) := by congr 1; norm_num
          _ = (4 / 3 : ℝ≥0∞) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
            norm_num
      simp_rw [ENNReal.tsum_mul_right, hg]
      exact ENNReal.tsum_mul_left

/-- The actual all-positive-scale stratum in one fixed parent is covered by a
rectifiable remainder and countably many genuine E-balls. Every E gap is from
that SAME parent's original baseline. This closes the inner F refinement only. -/
theorem exists_actual_fixed_parent_stratum_cover
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ ξ > (0 : ℝ), ∃ χ > (0 : ℝ), χ ≤ 1 / 64 ∧
      ∃ CE > (0 : ℝ), ∃ CP > (0 : ℝ),
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
      IsDomainStationary hu →
      (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
      ∀ k : ℕ, k < d → ∀ W : Set (EuclideanSpace ℝ (Fin d)),
      W ⊆ quantitativeStratum hu (ball o 1) k ε →
      ∀ (p : EuclideanSpace ℝ (Fin d)) (R : ℝ),
      0 < R → (R ≤ 1 / 32 ∨ (p = o ∧ R = 1)) →
      (ball p R ∩ W).Nonempty →
      let S := W ∩ ball p R
      let M := sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R)
      ∃ (U : Set (EuclideanSpace ℝ (Fin d))) (I : Type), Countable I ∧
        ∃ (x : I → EuclideanSpace ℝ (Fin d)) (s : I → ℝ),
          U ⊆ S ∧ S ⊆ U ∪ ⋃ i, ball (x i) (s i) ∧
          (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
            (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
            (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
              (U \ ⋃ j, range (f j)) = 0) ∧
          (∀ i, 0 < s i ∧ s i ≤ R / 32 ∧
            ball (x i) (20 * s i) ⊆ ball p (2 * R) ∧
            (ball (x i) (s i) ∩ S).Nonempty ∧
            sSup ((fun z => regularizedDirichletEnergy hu z (16 * s i)) ''
              ball (x i) (s i)) < M - min ξ 1 / 2) ∧
          (∑' i, ENNReal.ofReal (s i) ^ k) ≤
            ENNReal.ofReal CE * ENNReal.ofReal R ^ k ∧
          ∀ {J : Type} (y : J → EuclideanSpace ℝ (Fin d)) (t : J → ℝ),
            Pairwise (fun i j => Disjoint (ball (y i) (t i)) (ball (y j) (t j))) →
            (∀ i, ball (y i) (t i) ⊆ ball p (4 * R)) →
            (∀ i, (ball (y i) (t i / 2) ∩ (U ∪ range x)).Nonempty) →
            ∑' i, ENNReal.ofReal (t i) ^ k ≤
              ENNReal.ofReal CP * ENNReal.ofReal R ^ k := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨ξ, hξ, Cpack, hCpack, Ccontent, hCcontent, χ, hχ, hχcap, N, hforest⟩ :=
    exists_actual_fixed_parent_stratum_forest d hd hΛ hε
  let CE : ℝ := (4 / 3) * Ccontent * ((N : ℝ) + 1)
  let CP : ℝ := ((N : ℝ) + 1) *
    ((4 : ℝ) ^ d + (4 / 3) * (16 : ℝ) ^ d * max Cpack 1)
  have hCE : 0 < CE := by dsimp only [CE]; positivity
  have hCP : 0 < CP := by dsimp only [CP]; positivity
  refine ⟨ξ, hξ, χ, hχ, hχcap, CE, hCE, CP, hCP, ?_⟩
  intro n o u hu hstat henergy k hkd W hW p R hR hparent hparentMeet
  let S := W ∩ ball p R
  let V := {v : EuclideanSpace ℝ (Fin d) × ℝ //
    0 < v.2 ∧ v.2 ≤ χ * R ∧ (ball v.1 v.2 ∩ S).Nonempty}
  let c : V → EuclideanSpace ℝ (Fin d) := fun v => v.1.1
  let r : V → ℝ := fun v => v.1.2
  obtain ⟨roots, children, Z, IE, hIE, xe, re, hcard, hrootData, hrootCover,
    _hsource, hZ, hrect, hE, hEsum, _hchildCount, hchild, hcontent, hcover,
    hpack, _hgenCount, hreachCount, hnull⟩ :=
    hforest o hu hstat henergy k hkd W hW p R hR hparent hparentMeet
  let G (m : ℕ) (root : V) :=
    refinementMarkers children (id : V → V) (fun _ => ∅) m root
  let Reach : Set V := ⋃ root ∈ roots, ⋃ m, G m root
  let : Countable Reach := hreachCount
  let : ∀ v : Reach, Countable (IE v) := fun v => hIE v
  let I := Σ v : Reach, IE v
  let x : I → EuclideanSpace ℝ (Fin d) := fun i => xe i.1 i.2
  let s : I → ℝ := fun i => re i.1 i.2
  let Term (v : V) := Z v ∪ ⋃ i, ball (xe v i) (re v i)
  let Res := S \ ⋃ root ∈ roots, ⋃ m, ⋃ v ∈ G m root, Term v
  let U := Res ∪ ⋃ v : Reach, Z v
  let μ := (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
  have hnullRes : μ Res = 0 := hnull
  have hU : U ⊆ S := by
    intro z hz
    rcases hz with hz | hz
    · exact hz.1
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hz
      exact (hZ v hv).2
  have hcov : S ⊆ U ∪ ⋃ i, ball (x i) (s i) := by
    intro z hzS
    by_cases hzRes : z ∈ Res
    · exact Or.inl (Or.inl hzRes)
    · have hzTerm : z ∈ ⋃ root ∈ roots, ⋃ m, ⋃ v ∈ G m root, Term v := by
        by_contra hn
        exact hzRes ⟨hzS, hn⟩
      obtain ⟨root, hroot, hmTerm⟩ := mem_iUnion₂.mp hzTerm
      obtain ⟨m, hvTerm⟩ := mem_iUnion.mp hmTerm
      obtain ⟨v, hv, hz⟩ := mem_iUnion₂.mp hvTerm
      have hvReach : v ∈ Reach := mem_iUnion₂.mpr
        ⟨root, hroot, mem_iUnion.mpr ⟨m, hv⟩⟩
      rcases hz with hz | hz
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨v, hvReach⟩, hz⟩))
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        exact Or.inr (mem_iUnion.mpr ⟨⟨⟨v, hvReach⟩, i⟩, hi⟩)
  have hrectU : ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧ μ (U \ ⋃ j, range (f j)) = 0 := by
    apply Measure.exists_lipschitz_sequence_cover_ae_of_countable_pieces μ U
      (fun v : Reach => Z v) ?_ (fun v => hrect v)
    apply measure_mono_null (t := Res) _ hnullRes
    rintro z ⟨hz, hn⟩
    exact hz.elim id (fun h => (hn h).elim)
  have hEdata (i : I) : 0 < s i ∧ s i ≤ R / 32 ∧
      ball (x i) (20 * s i) ⊆ ball p (2 * R) ∧
      (ball (x i) (s i) ∩ S).Nonempty ∧
      sSup ((fun z => regularizedDirichletEnergy hu z (16 * s i)) '' ball (x i) (s i)) <
        sSup ((fun z => regularizedDirichletEnergy hu z (16 * R)) '' ball p R) -
          min ξ 1 / 2 := by
    have he := hE i.1 i.2
    exact ⟨he.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      he.2.2.2.2.2.2.2, he.2.2.2.2.2.2.1⟩
  have hrootWeight : (∑ v ∈ roots, r v ^ k) ≤ (N : ℝ) * R ^ k := by
    calc
      (∑ v ∈ roots, r v ^ k) ≤ ∑ _v ∈ roots, R ^ k := by
        apply Finset.sum_le_sum
        intro v hv
        have hrv : 0 ≤ r v := v.2.1.le
        apply pow_le_pow_left₀ hrv
        have hroot : r v = χ * R := (hrootData v hv).2
        rw [hroot]
        have hc : χ ≤ 1 := hχcap.trans (by norm_num)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hR.le
      _ = (roots.card : ℝ) * R ^ k := by simp
      _ ≤ (N : ℝ) * R ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hR.le k)
  have hrootWeightE : (∑' v : roots, ENNReal.ofReal (r v) ^ k) ≤
      ENNReal.ofReal ((N : ℝ) * R ^ k) := by
    calc
      (∑' v : roots, ENNReal.ofReal (r v) ^ k) =
          ∑ v ∈ roots, ENNReal.ofReal (r v) ^ k :=
        Finset.tsum_subtype roots (fun v : V => ENNReal.ofReal (r v) ^ k)
      _ =
          ENNReal.ofReal (∑ v ∈ roots, r v ^ k) := by
        have hrv (v : V) : 0 ≤ r v := v.2.1.le
        rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => pow_nonneg (hrv v) k)]
        exact Finset.sum_congr rfl fun v _ => (ENNReal.ofReal_pow (hrv v) k).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hrootWeight
  have hweights : (∑' v : Reach, ENNReal.ofReal (r v) ^ k) ≤
      (4 / 3 : ℝ≥0∞) * ∑' root : roots, ENNReal.ofReal (r root) ^ k := by
    apply actualForest_total_reachable_weight_le children roots
      (fun v => ENNReal.ofReal (r v) ^ k)
    intro v
    have hc := hcontent v
    norm_num only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.ofReal_pow v.2.1.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hc
    exact hc
  have htotalE : (∑' i : I, ENNReal.ofReal (s i) ^ k) ≤
      ENNReal.ofReal CE * ENNReal.ofReal R ^ k := by
    have hcoefficient : Ccontent * (4 / 3) * (N : ℝ) ≤ CE := by
      dsimp only [CE]
      nlinarith only [hCcontent]
    calc
      (∑' i : I, ENNReal.ofReal (s i) ^ k) =
          ∑' v : Reach, ∑' i : IE v, ENNReal.ofReal (re v i) ^ k :=
        ENNReal.tsum_sigma' _
      _ ≤ ∑' v : Reach, ENNReal.ofReal Ccontent * ENNReal.ofReal (r v) ^ k :=
        ENNReal.tsum_le_tsum fun v => hEsum v
      _ = ENNReal.ofReal Ccontent * ∑' v : Reach, ENNReal.ofReal (r v) ^ k :=
        ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Ccontent *
          ((4 / 3 : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) * R ^ k)) := by
        exact mul_le_mul' le_rfl (hweights.trans (mul_le_mul' le_rfl hrootWeightE))
      _ = ENNReal.ofReal (Ccontent * (4 / 3) * (N : ℝ) * R ^ k) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCcontent.le (by norm_num))
          (Nat.cast_nonneg N)), ENNReal.ofReal_mul (mul_nonneg hCcontent.le (by norm_num)),
          ENNReal.ofReal_mul hCcontent.le, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        have hratio : ENNReal.ofReal (4 / 3 : ℝ) = (4 / 3 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
          norm_num
        rw [hratio]
        ring
      _ ≤ ENNReal.ofReal (CE * R ^ k) := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hcoefficient (pow_nonneg hR.le k))
      _ = _ := by rw [ENNReal.ofReal_mul hCE.le, ENNReal.ofReal_pow hR.le]
  refine ⟨U, I, inferInstance, x, s, hU, hcov, hrectU, hEdata, htotalE, ?_⟩
  intro J y t hdisjoint hwindow hmeet
  have hlocal (v : V) (J' : Type) [Fintype J'] [DecidableEq J']
      (F : Finset J') (z : J' → EuclideanSpace ℝ (Fin d)) (a : J' → ℝ)
      (ha : ∀ i ∈ F, 0 < a i)
      (hdj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
        Disjoint (ball (z i) (a i)) (ball (z j) (a j)))
      (hw : ∀ i ∈ F, ball (z i) (a i) ⊆ ball (c v) (4 * r v))
      (hm : ∀ i ∈ F, (ball (z i) (a i / 2) ∩
        ((Z v ∪ range (xe v)) ∪ c '' children v)).Nonempty) :
      ∑ i ∈ F, a i ^ k ≤ Cpack * r v ^ k := by
    have hp := hpack v (fun i : F => z i) (fun i : F => a i)
      (fun i j hij => hdj i i.2 j j.2 (fun he => hij (Subtype.ext he)))
      (fun i => hw i i.2) (fun i => hm i i.2)
    have hfinite : (∑ i ∈ F, ENNReal.ofReal (a i) ^ k) ≤
        ENNReal.ofReal (Cpack * r v ^ k) := by
      rw [← Finset.tsum_subtype]
      have hrv : 0 ≤ r v := v.2.1.le
      simpa only [ENNReal.ofReal_mul hCpack.le,
        ENNReal.ofReal_pow hrv] using hp
    apply (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCpack.le (pow_nonneg v.2.1.le k))).mp
    calc
      ENNReal.ofReal (∑ i ∈ F, a i ^ k) =
          ∑ i ∈ F, ENNReal.ofReal (a i) ^ k := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => pow_nonneg (ha i hi).le k)]
        exact Finset.sum_congr rfl fun i hi => ENNReal.ofReal_pow (ha i hi).le k
      _ ≤ _ := hfinite
  have hzmarker (v : V) : Z v ∪ range (xe v) ⊆ ball (c v) (2 * r v) := by
    intro z hz
    rcases hz with hz | ⟨i, rfl⟩
    · exact ball_subset_ball (by linarith only [v.2.1]) (hZ v hz).1
    · exact (hE v i).1
  have hmeeting (i : J) : ∃ z ∈ ball (y i) (t i / 2),
      ((z ∈ S ∧ (∃ v ∈ roots, z ∈ ball (c v) (r v)) ∧
        ∀ root ∈ roots, ∀ m v,
          v ∈ G m root → z ∉ Term v) ∨
        ∃ root ∈ roots, ∃ m v,
          v ∈ G m root ∧ z ∈ Z v ∪ range (xe v)) := by
    obtain ⟨z, hzi, hz⟩ := hmeet i
    refine ⟨z, hzi, ?_⟩
    rcases hz with (hres | hzero) | ⟨j, hj⟩
    · have hzroot : ∃ v ∈ roots, z ∈ ball (c v) (r v) := by
        obtain ⟨v, hv, hz⟩ := mem_iUnion₂.mp (hrootCover hres.1)
        exact ⟨v, hv, hz⟩
      refine Or.inl ⟨hres.1, hzroot, ?_⟩
      intro root hroot m v hv hzTerm
      exact hres.2 (mem_iUnion₂.mpr
        ⟨root, hroot, mem_iUnion.mpr ⟨m, mem_iUnion₂.mpr ⟨v, hv, hzTerm⟩⟩⟩)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hzero
      obtain ⟨root, hroot, hmReach⟩ := mem_iUnion₂.mp v.2
      obtain ⟨m, hm⟩ := mem_iUnion.mp hmReach
      exact Or.inr ⟨root, hroot, m, v, hm, Or.inl hv⟩
    · obtain ⟨root, hroot, hmReach⟩ := mem_iUnion₂.mp j.1.2
      obtain ⟨m, hm⟩ := mem_iUnion.mp hmReach
      exact Or.inr ⟨root, hroot, m, j.1, hm, Or.inr ⟨j.2, hj⟩⟩
  have hp := Metric.tsum_pow_le_of_refinement_residual children roots c r Term
    (fun v => Z v ∪ range (xe v)) S k Cpack (fun v => v.2.1) hzmarker
    (fun v w hw => (hchild v w hw).1) (fun v w hw => (hchild v w hw).2)
    (η := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hcontent hcover hlocal
    y t p (by positivity : (0 : ℝ) ≤ 4 * R) hwindow hdisjoint hmeeting
  apply hp.trans
  rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul hCP.le]
  apply ENNReal.ofReal_le_ofReal
  have h4 : (4 : ℝ) ^ k ≤ (4 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) hkd.le
  have h16 : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) hkd.le
  have hc : (roots.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hRk : 0 ≤ R ^ k := pow_nonneg hR.le k
  have hmax : 0 ≤ max Cpack 1 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  calc
    (roots.card : ℝ) * (4 * R) ^ k +
        16 ^ k * max Cpack 1 * (∑ v ∈ roots, r v ^ k) / (1 - 1 / 4) ≤
        (N : ℝ) * (4 * R) ^ k +
          16 ^ k * max Cpack 1 * ((N : ℝ) * R ^ k) / (1 - 1 / 4) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hc (pow_nonneg (by positivity) k))
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrootWeight (mul_nonneg (by positivity) hmax))
          (by norm_num))
    _ = ((N : ℝ) * ((4 : ℝ) ^ k + (4 / 3) * (16 : ℝ) ^ k * max Cpack 1)) * R ^ k := by
      rw [mul_pow]
      ring
    _ ≤ CP * R ^ k := by
      apply mul_le_mul_of_nonneg_right _ hRk
      dsimp only [CP]
      apply mul_le_mul (by linarith only [hN])
        (add_le_add h4 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h16 (by norm_num)) hmax))
        (by positivity) (by positivity)

end DeGiorgi
end

end
