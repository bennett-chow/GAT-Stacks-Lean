/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/

import HarmonicMaps.Analysis.Normed.FiniteCenterPacking
import HarmonicMaps.MeasureTheory.LocalMass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
/-!
# Small tests meeting finite parent marker inventories

Terminal assembly. A disjoint test selects a marker of one parent.
For tests bounded by that parent's radius, the actual finite inventory bounds
its fiber. Summing the fibers retains the parent content without assuming the
desired marker packing. Large tests require a separate carrier-mass argument.
-/

open Set Metric
open scoped ENNReal
noncomputable section
namespace Metric

/-- Disjoint tests with radius at most `C` times their assigned parent's radius
are charged to its finite marker inventory. The parent index is arbitrary. -/
theorem tsum_pow_le_of_tests_meet_finite_parent_markers
    {E P I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (y : P → E) (s : P → ℝ) (Q : P → Finset E) (N : ℕ)
    (hs : ∀ p, 0 < s p) (hQ : ∀ p, (Q p : Set E) ⊆ ball (y p) (s p))
    (hcard : ∀ p, (Q p).card ≤ N) {C : ℝ} (hC : 0 ≤ C)
    (p : I → P) (z : I → E) (t : I → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))))
    (hmeet : ∀ i, (ball (z i) (t i / 2) ∩ (Q (p i) : Set E)).Nonempty)
    (hsize : ∀ i, t i ≤ C * s (p i)) (k : ℕ) :
    ∑' i, ENNReal.ofReal (t i) ^ k ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (2 * C + 1) ^ k *
        ∑' j, ENNReal.ofReal (s j) ^ k := by
  classical
  have ht (i : I) : 0 < t i := by
    obtain ⟨q, hq, _⟩ := hmeet i
    have hh : dist q (z i) < t i / 2 := hq
    linarith only [hh, dist_nonneg (x := q) (y := z i)]
  have hfiber (j : P) :
      ∑' i : p ⁻¹' {j}, ENNReal.ofReal (t i) ^ k ≤
        (N : ℝ≥0∞) * ENNReal.ofReal (2 * C + 1) ^ k *
          ENNReal.ofReal (s j) ^ k := by
    have hp (i : p ⁻¹' {j}) : p i = j := i.property
    have hR : 0 ≤ (2 * C + 1) * s j :=
      mul_nonneg (by positivity) (hs j).le
    have hsub (i : p ⁻¹' {j}) :
        ball (z i) (t i) ⊆ ball (y j) ((2 * C + 1) * s j) := by
      obtain ⟨q, hq, hqQ⟩ := hmeet i
      have hqj : q ∈ ball (y j) (s j) := hQ j (by simpa only [hp i] using hqQ)
      have hsizej : t i ≤ C * s j := by simpa only [hp i] using hsize i
      intro w hw
      have hwz : dist w (z i) < t i := hw
      have hqz : dist q (z i) < t i / 2 := hq
      have hqy : dist q (y j) < s j := hqj
      have htri := (dist_triangle w (z i) (y j)).trans
        (add_le_add le_rfl (dist_triangle (z i) q (y j)))
      rw [dist_comm (z i) q] at htri
      change dist w (y j) < (2 * C + 1) * s j
      nlinarith only [hwz, hqz, hqy, htri, hsizej, ht i, hs j]
    have hh := tsum_pow_le_card_mul_of_disjoint_ball_meets_finset
      (Q j) (fun i : p ⁻¹' {j} => z i) (fun i => t i) (y j) hR
      (fun i l hil => hdisj (fun h => hil (Subtype.ext h)))
      (fun i => by simpa only [hp i] using hmeet i) hsub k
    have hn : ((Q j).card : ℝ≥0∞) ≤ N := by exact_mod_cast hcard j
    calc
      _ ≤ (Q j).card * ENNReal.ofReal ((2 * C + 1) * s j) ^ k := hh
      _ ≤ N * ENNReal.ofReal ((2 * C + 1) * s j) ^ k := mul_le_mul' hn le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * C + 1), mul_pow]
        simp only [mul_assoc]
  calc
    _ = ∑' j, ∑' i : p ⁻¹' {j}, ENNReal.ofReal (t i) ^ k :=
      (ENNReal.tsum_fiberwise (fun i => ENNReal.ofReal (t i) ^ k) p).symm
    _ ≤ ∑' j, (N : ℝ≥0∞) * ENNReal.ofReal (2 * C + 1) ^ k *
        ENNReal.ofReal (s j) ^ k := ENNReal.tsum_le_tsum hfiber
    _ = _ := ENNReal.tsum_mul_left

end Metric
end

/-!
# Large tests recentered at actual lower-mass witnesses

Terminal packing engine. Each test contains a small ball at its
actual carrier witness. The collar margin is explicit; no half-test intersection
with the carrier and no marker-packing bound are assumed. The application must
derive witness proximity by comparing test and parent radii.
-/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Metric

/-- Actual lower mass at nearby carrier witnesses controls disjoint tests.
The radius cap and collar margin ensure that every lower-mass witness ball
is measured by the same restricted measure. -/
theorem tsum_pow_le_of_tests_near_lower_mass_witnesses
    {E I : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) (K V : Set E) (k : ℕ) {β : ℝ} (hβ : 0 < β)
    (B : ℝ≥0∞) (hB : ν (K ∩ V) ≤ B)
    (hlower : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 / 256 → ball x r ⊆ V →
      ENNReal.ofReal (r / β) ^ k ≤ ν (K ∩ ball x r))
    (z x : I → E) (t : I → ℝ) (ht : ∀ i, 0 < t i) (hcap : ∀ i, t i ≤ 4)
    (hx : ∀ i, x i ∈ K) (hmargin : ∀ i, ball (x i) (1 / 256) ⊆ V)
    (hnear : ∀ i, dist (x i) (z i) ≤ 3 * t i / 4)
    (hdisj : Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j)))) :
    ∑' i, ENNReal.ofReal (t i) ^ k ≤ ENNReal.ofReal (1024 * β) ^ k * B := by
  let μ := ν.restrict (K ∩ V)
  have hpoint (i : I) : ENNReal.ofReal (t i) ^ k ≤
      ENNReal.ofReal (1024 * β) ^ k * μ (ball (z i) (t i)) := by
    have hsmall : ball (x i) (t i / 1024) ⊆ ball (z i) (t i) := by
      intro w hw
      have hh : dist w (x i) < t i / 1024 := hw
      change dist w (z i) < t i
      exact (dist_triangle w (x i) (z i)).trans_lt
        (by linarith only [hh, hnear i, ht i])
    have hr : t i / 1024 ≤ 1 / 256 := by linarith only [hcap i]
    have hcollar := (ball_subset_ball hr).trans (hmargin i)
    have hh := hlower (x i) (hx i) (t i / 1024) (div_pos (ht i) (by norm_num)) hr hcollar
    have hlow : ENNReal.ofReal (t i / (1024 * β)) ^ k ≤
        μ (ball (z i) (t i)) := by
      calc
        _ = ENNReal.ofReal ((t i / 1024) / β) ^ k := by
          congr 2
          ring
        _ ≤ ν (K ∩ ball (x i) (t i / 1024)) := hh
        _ ≤ μ (ball (z i) (t i)) := by
          rw [Measure.restrict_apply measurableSet_ball]
          exact measure_mono (fun _ hw => ⟨hsmall hw.2, hw.1, hcollar hw.2⟩)
    have hscale : t i = (1024 * β) * (t i / (1024 * β)) := by
      field_simp [hβ.ne']
    calc
      _ = ENNReal.ofReal (1024 * β) ^ k *
          ENNReal.ofReal (t i / (1024 * β)) ^ k := by
        rw [← mul_pow, ← ENNReal.ofReal_mul (by positivity)]
        exact congrArg (fun r : ℝ => ENNReal.ofReal r ^ k) hscale
      _ ≤ _ := mul_le_mul' le_rfl hlow
  have hsum : ∑' i, μ (ball (z i) (t i)) ≤ μ univ :=
    tsum_measure_le_measure_univ (fun _ => measurableSet_ball.nullMeasurableSet)
      (fun _ _ hij => (hdisj hij).aedisjoint)
  calc
    _ ≤ ∑' i, ENNReal.ofReal (1024 * β) ^ k * μ (ball (z i) (t i)) :=
      ENNReal.tsum_le_tsum hpoint
    _ = ENNReal.ofReal (1024 * β) ^ k * ∑' i, μ (ball (z i) (t i)) :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1024 * β) ^ k * μ univ := mul_le_mul' le_rfl hsum
    _ = ENNReal.ofReal (1024 * β) ^ k * ν (K ∩ V) := by
      rw [Measure.restrict_apply_univ]
    _ ≤ _ := mul_le_mul' le_rfl hB

end Metric
end

/-!
# Mixed tests meeting a union of finite parent marker inventories

Composition of the small- and large-test estimates. One parent and an actual marker are selected
for each half-test. The split uses the radius of that selected parent. No
marker packing or half-test intersection with the carrier is assumed.

The same-carrier application and zero-cutoff union are in LimitPacking.
-/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Metric

/-- A union of finite parent inventories has a packing bound from parent
content and genuine lower mass at the displaced carrier witnesses. The index
types are arbitrary and the class split is constructed in the proof. -/
theorem tsum_pow_le_of_tests_meet_parent_marker_union
    {E P I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) (K V : Set E) (k : ℕ) {β : ℝ} (hβ : 0 < β)
    (B : ℝ≥0∞) (hB : ν (K ∩ V) ≤ B)
    (hlower : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ 1 / 256 → ball x r ⊆ V →
      ENNReal.ofReal (r / β) ^ k ≤ ν (K ∩ ball x r))
    (y x : P → E) (s : P → ℝ) (Q : P → Finset E) (N : ℕ)
    (hs : ∀ p, 0 < s p) (hQ : ∀ p, (Q p : Set E) ⊆ ball (y p) (s p))
    (hcard : ∀ p, (Q p).card ≤ N) {D : ℝ} (hD : 0 ≤ D)
    (hoff : ∀ p, dist (y p) (x p) ≤ D * s p)
    (hx : ∀ p, x p ∈ K) (hmargin : ∀ p, ball (x p) (1 / 256) ⊆ V)
    (z : I → E) (t : I → ℝ) (hcap : ∀ i, t i ≤ 4)
    (hdisj : Pairwise (fun i j => Disjoint (ball (z i) (t i)) (ball (z j) (t j))))
    (hmeet : ∀ i, (ball (z i) (t i / 2) ∩ ⋃ p, (Q p : Set E)).Nonempty) :
    let lam := 16 * (D + 1)
    ∑' i, ENNReal.ofReal (t i) ^ k ≤
      ENNReal.ofReal (1024 * β) ^ k * B +
        (N : ℝ≥0∞) * ENNReal.ofReal (2 * lam + 1) ^ k *
          ∑' p, ENNReal.ofReal (s p) ^ k := by
  classical
  dsimp only
  let lam := 16 * (D + 1)
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity
  have hparent : ∀ i, ∃ p,
      (ball (z i) (t i / 2) ∩ (Q p : Set E)).Nonempty := by
    intro i
    obtain ⟨q, hq, hqunion⟩ := hmeet i
    obtain ⟨p, hqp⟩ := mem_iUnion.mp hqunion
    exact ⟨p, q, hq, hqp⟩
  choose p hp using hparent
  have ht (i : I) : 0 < t i := by
    obtain ⟨q, hq, _hqQ⟩ := hp i
    have hh : dist q (z i) < t i / 2 := hq
    linarith only [hh, dist_nonneg (x := q) (y := z i)]
  let small : Set I := {i | t i < lam * s (p i)}
  have hsmall : ∑' i : small, ENNReal.ofReal (t i) ^ k ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (2 * lam + 1) ^ k *
        ∑' j, ENNReal.ofReal (s j) ^ k := by
    exact tsum_pow_le_of_tests_meet_finite_parent_markers y s Q N hs hQ hcard
      hlam (fun i : small => p i) (fun i => z i) (fun i => t i)
      (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
      (fun i => hp i) (fun i => i.property.le) k
  have hnear (i : ↥(smallᶜ)) : dist (x (p i)) (z i) ≤ 3 * t i / 4 := by
    have hlarge : lam * s (p i) ≤ t i := le_of_not_gt i.property
    have hratio : (D + 1) * s (p i) ≤ t i / 16 := by
      dsimp only [lam] at hlarge
      linarith only [hlarge]
    obtain ⟨q, hq, hqQ⟩ := hp i
    have hqz : dist q (z i) < t i / 2 := hq
    have hqy : dist (y (p i)) q < s (p i) := by
      rw [dist_comm]
      exact hQ (p i) hqQ
    have hxy : dist (x (p i)) (y (p i)) ≤ D * s (p i) := by
      rw [dist_comm]
      exact hoff (p i)
    have htri := (dist_triangle (x (p i)) (y (p i)) (z i)).trans
      (add_le_add le_rfl (dist_triangle (y (p i)) q (z i)))
    nlinarith only [htri, hxy, hqy, hqz, hratio, ht i]
  have hlarge : ∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k ≤
      ENNReal.ofReal (1024 * β) ^ k * B := by
    exact tsum_pow_le_of_tests_near_lower_mass_witnesses ν K V k hβ B hB hlower
      (fun i : ↥(smallᶜ) => z i) (fun i => x (p i)) (fun i => t i)
      (fun i => ht i) (fun i => hcap i) (fun i => hx (p i))
      (fun i => hmargin (p i)) hnear
      (fun i j hij => hdisj (fun h => hij (Subtype.ext h)))
  have hsplit :
      (∑' i : small, ENNReal.ofReal (t i) ^ k) +
        (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) =
          ∑' i, ENNReal.ofReal (t i) ^ k :=
    ENNReal.summable.tsum_add_tsum_compl
      (f := fun i => ENNReal.ofReal (t i) ^ k) ENNReal.summable
  calc
    _ = (∑' i : ↥(smallᶜ), ENNReal.ofReal (t i) ^ k) +
        (∑' i : small, ENNReal.ofReal (t i) ^ k) := by rw [← hsplit, add_comm]
    _ ≤ _ := add_le_add hlarge hsmall

end Metric
end
