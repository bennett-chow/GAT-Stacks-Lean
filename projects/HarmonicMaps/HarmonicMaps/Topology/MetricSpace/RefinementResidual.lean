/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.RefinementPacking
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite

/-!
# Residual points of actual local covers approach finite-stage markers

The existing marker recursion supplies actual reachable node labels and
finite-stage sets. The proof uses arbitrary child sets, genuine local covers and the SAME
residual
point at every depth. No nesting of child-ball unions, Hausdorff convergence or finite branching
is assumed. The local geometric and packing inputs remain actual hypotheses. The original
analytic map/source enters only when the local covers
are supplied by the actual case construction.

Source: Chow--Jiang--Naber, Chapter9, working v64,
`l:annular_decomp:uncovered_residual`; the analytic First Scale inputs remain open.
-/

open Set Filter
open scoped Topology ENNReal
namespace Metric
variable {X V : Type*} [PseudoMetricSpace X]

/-- A point avoided by every reachable terminal piece remains in an actual descendant
ball at each finite depth. Its center is a marker of that same refinement.
No compatibility of distinct choices at different depths is required. -/
theorem exists_descendant_ball_of_local_cover
    (children : V → Set V) (p : V → X) (r : V → ℝ)
    (A Z : V → Set X) (W : Set X) {q : ℝ} (hq : 0 ≤ q)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ q * r v)
    (hcover : ∀ v, W ∩ ball (p v) (r v) ⊆
      A v ∪ ⋃ w ∈ children v, ball (p w) (r w))
    {y : X} (hyW : y ∈ W) {v : V}
    (hyA : ∀ d w, w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d v →
      y ∉ A w)
    (hyv : y ∈ ball (p v) (r v)) (n : ℕ) :
    ∃ w, w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n v ∧
      p w ∈ refinementMarkers children p Z n v ∧ y ∈ ball (p w) (r w) ∧ r w ≤ q ^ n * r v := by
  induction n generalizing v with
  | zero =>
      exact ⟨v, by simp only [refinementMarkers, id_eq, mem_singleton_iff],
        by simp only [refinementMarkers, mem_singleton_iff], hyv,
        by simp only [pow_zero, one_mul, le_refl]⟩
  | succ n ih =>
      have hc := hcover v ⟨hyW, hyv⟩
      rcases hc with hc | hc
      · exact False.elim (hyA 0 v (by simp only [refinementMarkers,
          id_eq, mem_singleton_iff]) hc)
      · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hc
        have havoid : ∀ d z,
            z ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d w →
            y ∉ A z := by
          intro d z hz
          exact hyA (d + 1) z (Or.inr (mem_iUnion₂.mpr ⟨w, hw, hz⟩))
        obtain ⟨z, hzg, hzm, hyz, hrz⟩ := ih havoid hyw
        refine ⟨z, Or.inr (mem_iUnion₂.mpr ⟨w, hw, hzg⟩),
          Or.inr (mem_iUnion₂.mpr ⟨w, hw, hzm⟩), hyz, ?_⟩
        calc
          r z ≤ q ^ n * r w := hrz
          _ ≤ q ^ n * (q * r v) :=
            mul_le_mul_of_nonneg_left (hshrink v w hw) (pow_nonneg hq n)
          _ = q ^ (n + 1) * r v := by rw [pow_succ]; ring

/-- Every open neighborhood of an actually uncovered point eventually meets
finite-stage markers. This one-sided approximation is the part needed for
packing; a two-sided Hausdorff-limit assertion is unnecessary. -/
theorem eventually_inter_refinementMarkers_of_local_cover
    (children : V → Set V) (p : V → X) (r : V → ℝ)
    (A Z : V → Set X) (W : Set X) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ q * r v)
    (hcover : ∀ v, W ∩ ball (p v) (r v) ⊆
      A v ∪ ⋃ w ∈ children v, ball (p w) (r w))
    {y : X} (hyW : y ∈ W) {v : V}
    (hyA : ∀ d w, w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d v →
      y ∉ A w)
    (hyv : y ∈ ball (p v) (r v))
    {U : Set X} (hU : IsOpen U) (hyU : y ∈ U) :
    ∀ᶠ n in atTop, (U ∩ refinementMarkers children p Z n v).Nonempty := by
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp hU y hyU
  have hlim : Tendsto (fun n : ℕ => q ^ n * r v) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (r v)
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  obtain ⟨w, _, hwm, hyw, hrw⟩ := exists_descendant_ball_of_local_cover
    children p r A Z W hq hshrink hcover hyW hyA hyv n
  refine ⟨p w, hball ?_, hwm⟩
  change dist (p w) y < ε
  rw [dist_comm]
  exact ((show dist y (p w) < r w from hyw).trans_le hrw).trans hn

omit [PseudoMetricSpace X] in
/-- Terminal markers of a genuinely reachable node persist at every later
stage. Reachability is the original center-free marker recursion, so labels
shared by different branches are harmless. -/
theorem mem_refinementMarkers_of_terminal_descendant
    (children : V → Set V) (p : V → X) (Z : V → Set X)
    {root w : V} {d : ℕ}
    (hw : w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d root)
    {y : X} (hy : y ∈ Z w) (n : ℕ) :
    y ∈ refinementMarkers children p Z (n + d + 1) root := by
  induction d generalizing root with
  | zero =>
      have heq : w = root := by
        simpa only [refinementMarkers, id_eq, mem_singleton_iff] using hw
      subst root
      exact Or.inl hy
  | succ d ih =>
      rcases hw with hw | hw
      · exact False.elim hw
      · obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hw
        have hh := ih hwa
        rw [show n + (d + 1) + 1 = (n + d + 1) + 1 by omega]
        exact Or.inr (mem_iUnion₂.mpr ⟨a, ha, hh⟩)

omit [PseudoMetricSpace X] in
/-- A terminal marker at finite depth eventually belongs to every stage. -/
theorem eventually_mem_refinementMarkers_of_terminal_descendant
    (children : V → Set V) (p : V → X) (Z : V → Set X)
    {root w : V} {d : ℕ}
    (hw : w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d root)
    {y : X} (hy : y ∈ Z w) :
    ∀ᶠ n in atTop, y ∈ refinementMarkers children p Z n root := by
  filter_upwards [eventually_ge_atTop (d + 1)] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hidx : j + d + 1 = d + 1 + j := by omega
  simpa only [hidx] using
    mem_refinementMarkers_of_terminal_descendant children p Z hw hy j

omit [PseudoMetricSpace X] in
/-- Packing transfers through eventual intersection of every fixed test.
This is the precise limit mechanism used below; it assumes no global packing
of the residual set and makes no set-convergence claim. -/
private theorem tsum_le_of_eventual_intersection_bound
    {I J : Type*} {l : Filter J} [l.NeBot]
    (S : J → Set X) (U : I → Set X)
    (hmeet : ∀ i, ∀ᶠ j in l, (U i ∩ S j).Nonempty)
    (w : I → ℝ≥0∞) (C : ℝ≥0∞)
    (hbound : ∀ j (F : Finset I), (∀ i ∈ F, (U i ∩ S j).Nonempty) →
      ∑ i ∈ F, w i ≤ C) :
    ∑' i, w i ≤ C := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  have he : ∀ᶠ j in l, ∀ i ∈ F, (U i ∩ S j).Nonempty :=
    (eventually_all_finset F).mpr fun i _ => hmeet i
  obtain ⟨j, hj⟩ := he.exists
  exact hbound j F hj

/-- Actual local covers give the needed limit packing for the same uncovered
points. Uniform finite-stage bounds are supplied separately by the existing
ancestor theorem; the local-cover hypothesis is not a packing hypothesis. -/
private theorem tsum_le_of_local_cover_refinement
    {I : Type*} (children : V → Set V) (roots : Finset V)
    (p : V → X) (r : V → ℝ) (A Z : V → Set X) (W : Set X)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ q * r v)
    (hcover : ∀ v, W ∩ ball (p v) (r v) ⊆
      A v ∪ ⋃ w ∈ children v, ball (p w) (r w))
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hmeet : ∀ i, ∃ y ∈ U i,
      ((y ∈ W ∧ (∃ v ∈ roots, y ∈ ball (p v) (r v)) ∧
        ∀ root ∈ roots, ∀ d v,
          v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d root →
          y ∉ A v) ∨
        ∃ root ∈ roots, ∃ d v,
          v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d root ∧ y ∈ Z v))
    (w : I → ℝ≥0∞) (C : ℝ≥0∞)
    (hbound : ∀ n (F : Finset I),
      (∀ i ∈ F, (U i ∩ ⋃ v ∈ roots, refinementMarkers children p Z n v).Nonempty) →
      ∑ i ∈ F, w i ≤ C) :
    ∑' i, w i ≤ C := by
  apply tsum_le_of_eventual_intersection_bound (l := atTop)
    (fun n => ⋃ v ∈ roots, refinementMarkers children p Z n v) U ?_ w C hbound
  intro i
  obtain ⟨y, hyU, hy⟩ := hmeet i
  rcases hy with ⟨hyW, ⟨v, hv, hyv⟩, hyA⟩ | ⟨root, hroot, d, v, hv, hyZ⟩
  · filter_upwards [eventually_inter_refinementMarkers_of_local_cover
      children p r A Z W hq hq1 hshrink hcover hyW (hyA v hv) hyv (hU i) hyU] with n hn
    obtain ⟨z, hzU, hzm⟩ := hn
    exact ⟨z, hzU, mem_iUnion₂.mpr ⟨v, hv, hzm⟩⟩
  · filter_upwards [eventually_mem_refinementMarkers_of_terminal_descendant
      children p Z hv hyZ] with n hn
    exact ⟨y, hyU, mem_iUnion₂.mpr ⟨root, hroot, hn⟩⟩

universe u
section NormedResidual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Ancestor packing applies to the actual residual of local covers, together
with reachable terminal markers. The same uncovered points are used at every
depth; neither a selected Hausdorff limit nor finite branching is an input. -/
theorem tsum_pow_le_of_refinement_residual
    {I : Type u} (children : V → Set V) (roots : Finset V)
    (p : V → E) (r : V → ℝ) (A Z : V → Set E) (W : Set E)
    (k : ℕ) (C : ℝ) (hr : ∀ v, 0 < r v)
    (hZ : ∀ v, Z v ⊆ ball (p v) (2 * r v))
    (hchild : ∀ v w, w ∈ children v → dist (p w) (p v) < 2 * r v)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ r v / 32)
    {η : ℝ} (hη : 0 ≤ η) (hηone : η < 1)
    (hcontent : ∀ v, ∑' w : children v, ENNReal.ofReal (r w) ^ k ≤
      ENNReal.ofReal (η * r v ^ k))
    (hcover : ∀ v, W ∩ ball (p v) (r v) ⊆
      A v ∪ ⋃ w ∈ children v, ball (p w) (r w))
    (hlocal : ∀ v, ∀ (J : Type u) [Fintype J] [DecidableEq J]
      (F : Finset J) (z : J → E) (t : J → ℝ),
      (∀ i ∈ F, 0 < t i) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (ball (z i) (t i)) (ball (z j) (t j))) →
      (∀ i ∈ F, ball (z i) (t i) ⊆ ball (p v) (4 * r v)) →
      (∀ i ∈ F, (ball (z i) (t i / 2) ∩ (Z v ∪ p '' children v)).Nonempty) →
      ∑ i ∈ F, t i ^ k ≤ C * r v ^ k)
    (x : I → E) (s : I → ℝ) (o : E) {R : ℝ} (hR : 0 ≤ R)
    (hwindow : ∀ i, ball (x i) (s i) ⊆ ball o R)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (ball (x i) (s i)) (ball (x j) (s j)))
    (hmeet : ∀ i, ∃ y ∈ ball (x i) (s i / 2),
      ((y ∈ W ∧ (∃ v ∈ roots, y ∈ ball (p v) (r v)) ∧
        ∀ root ∈ roots, ∀ d v,
          v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d root →
          y ∉ A v) ∨
        ∃ root ∈ roots, ∃ d v,
          v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) d root ∧ y ∈ Z v)) :
    ∑' i, ENNReal.ofReal (s i) ^ k ≤
      ENNReal.ofReal ((roots.card : ℝ) * R ^ k +
        (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) / (1 - η)) := by
  classical
  have hs (i : I) : 0 < s i := by
    obtain ⟨y, hy, _⟩ := hmeet i
    have hh : dist y (x i) < s i / 2 := hy
    linarith only [hh, dist_nonneg (x := y) (y := x i)]
  apply tsum_le_of_local_cover_refinement children roots p r A Z W
    (q := (1 / 32 : ℝ)) (by norm_num) (by norm_num) ?_ hcover
    (fun i => ball (x i) (s i / 2)) (fun _ => isOpen_ball) hmeet
    (fun i => ENNReal.ofReal (s i) ^ k) _ ?_
  · intro v w hw
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hshrink v w hw
  · intro n F hF
    have hfinite := sum_pow_le_of_refinementForest (I := F) children roots p r Z n k C
      hr hZ hchild hshrink hη hηone hcontent
      (fun _ v _ => hlocal v F)
      (fun i => x (i : I)) (fun i => s (i : I)) o hR
      (fun i => hwindow i)
      (fun i j hij => hdisjoint i j (fun heq => hij (Subtype.ext heq)))
      (fun i => hF i i.property)
    have hsum : (∑ i ∈ F, s i ^ k) ≤ (roots.card : ℝ) * R ^ k +
        (16 : ℝ) ^ k * max C 1 * (∑ v ∈ roots, r v ^ k) / (1 - η) := by
      rw [← Finset.sum_coe_sort F (fun i => s i ^ k)]
      exact hfinite
    calc
      (∑ i ∈ F, ENNReal.ofReal (s i) ^ k) = ENNReal.ofReal (∑ i ∈ F, s i ^ k) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (hs i).le k)]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_pow (hs i).le k).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

end NormedResidual
end Metric
