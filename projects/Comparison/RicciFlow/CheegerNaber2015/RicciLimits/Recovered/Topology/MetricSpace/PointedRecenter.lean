/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Actual bounded centers realizing arbitrary points of a pointed limit. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Recenter a finite pointed approximation with an explicit radius buffer and
correct its value at the new source basepoint. -/
theorem exists_pointed_approximation_recenter
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (o : X) (p q : Y) (L R η : ℝ) (hL : 0 < L) (hR : 0 < R) (hη : 0 < η)
    (hbuffer : R + dist q p + 4 * η < L)
    (f : ball o L → Y) (hfbase : f ⟨o, by simpa using hL⟩ = p)
    (hfdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ η)
    (hfdense : ∀ y, y ∈ ball p (L - η) → ∃ x, dist (f x) y ≤ η)
    (x : ball o L) (hx : dist (f x) q ≤ η) :
    dist (x : X) o ≤ dist q p + 2 * η ∧
      ∃ F : ball (x : X) R → Y,
        F ⟨x, by simpa using hR⟩ = q ∧
        (∀ a b, |dist (F a) (F b) - dist a b| ≤ 4 * η) ∧
        ∀ y, y ∈ ball q (R - 4 * η) → ∃ a, dist (F a) y ≤ 4 * η := by
  classical
  have hxo : dist (x : X) o ≤ dist q p + 2 * η := by
    have hh := (abs_le.mp (hfdist x ⟨o, by simpa using hL⟩)).1
    rw [hfbase] at hh
    change -η ≤ dist (f x) p - dist (x : X) o at hh
    have ht := dist_triangle (f x) q p
    linarith
  refine ⟨hxo, ?_⟩
  let inc : ball (x : X) R → ball o L := fun a => ⟨a, by
    have ha : dist (a : X) x < R := a.property
    have ht := dist_triangle (a : X) x o
    change dist (a : X) o < L
    linarith⟩
  let F : ball (x : X) R → Y := fun a => if (a : X) = x then q else f (inc a)
  have hnear (a : ball (x : X) R) : dist (F a) (f (inc a)) ≤ η := by
    dsimp [F]
    split_ifs with ha
    · have hax : inc a = x := Subtype.ext ha
      rw [hax, dist_comm]
      exact hx
    · simpa using hη.le
  refine ⟨F, by simp [F], ?_, ?_⟩
  · intro a b
    have h1 := hnear a
    have h2 := hnear b
    have hd := dist_dist_dist_le (F a) (F b) (f (inc a)) (f (inc b))
    rw [Real.dist_eq] at hd
    have h3 := abs_le.mp hd
    have hf := abs_le.mp (hfdist (inc a) (inc b))
    change -η ≤ dist (f (inc a)) (f (inc b)) - dist (a : X) b ∧
      dist (f (inc a)) (f (inc b)) - dist (a : X) b ≤ η at hf
    apply abs_le.mpr
    change -(4 * η) ≤ dist (F a) (F b) - dist (a : X) b ∧
      dist (F a) (F b) - dist (a : X) b ≤ 4 * η
    constructor <;> linarith
  · intro y hy
    have hy' : dist y q < R - 4 * η := hy
    have hyp := dist_triangle y q p
    have hyL : y ∈ ball p (L - η) := by change dist y p < _; linarith
    obtain ⟨a, ha⟩ := hfdense y hyL
    have hd := (abs_le.mp (hfdist a x)).1
    change -η ≤ dist (f a) (f x) - dist (a : X) x at hd
    have ht := dist_triangle4 (f a) y q (f x)
    rw [dist_comm q (f x)] at ht
    have haR : (a : X) ∈ ball (x : X) R := by change dist (a : X) x < R; linarith
    let aR : ball (x : X) R := ⟨a, haR⟩
    have hh := hnear aR
    change dist (F aR) (f a) ≤ η at hh
    have ht' := dist_triangle (F aR) (f a) y
    exact ⟨aR, by linarith⟩

/-- Every point of a pointed limit is realized by bounded source centers on
one subsequence, and those recentered spaces converge to the chosen point. -/
theorem TendstoPointedGromovHausdorff.exists_recentered_subsequence
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [PseudoMetricSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p) (q : Y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ∀ n, X (φ n),
      (∀ n, dist (x n) (o (φ n)) ≤ dist q p + 2) ∧
        @TendstoPointedGromovHausdorff (fun n => X (φ n))
          (fun n => mX (φ n)) x Y _ q := by
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let L : ℕ → ℝ := fun n => R n + dist q p + 5
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR : ∀ n, 0 < R n := fun n => by dsimp [R]; positivity
  have hL : ∀ n, 0 < L n := fun n => by dsimp [L]; positivity
  have hη : ∀ n, 0 < η n := fun n => by dsimp [η]; positivity
  have hη1 : ∀ n, η n ≤ 1 := by
    intro n
    change 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have he (k : ℕ) := h (L k) (hL k) (η k) (hη k)
  obtain ⟨φ, hφ, hφf⟩ := extraction_forall_of_eventually he
  choose f hfbase hfdist hfdense using hφf
  have hx (k : ℕ) : ∃ x, dist (f k x) q ≤ η k := by
    apply hfdense k q
    change dist q p < L k - η k
    dsimp [L]
    have := hη1 k
    have := hR k
    linarith
  choose x hx using hx
  have hcomp (k : ℕ) := exists_pointed_approximation_recenter (o (φ k)) p q
    (L k) (R k) (η k) (hL k) (hR k) (hη k)
    (by dsimp [L]; have := hη1 k; linarith)
    (f k) (hfbase k) (hfdist k) (hfdense k) (x k) (hx k)
  choose hbound F hbase hdist hdense using hcomp
  refine ⟨φ, hφ, fun n => (x n : X (φ n)), ?_, ?_⟩
  · intro n
    exact (hbound n).trans (by have := hη1 n; linarith)
  · have hRtop : Tendsto R atTop atTop := by
      apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      · intro n; dsimp [R]; linarith
      · exact tendsto_natCast_atTop_atTop
    have hηzero : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendstoPointedGromovHausdorff_of_expanding_approximations
      (fun n => X (φ n)) (fun n => (x n : X (φ n))) q R (fun n => 4 * η n) hR hRtop
      (by simpa using tendsto_const_nhds.mul hηzero) F hbase hdist hdense
end Metric
