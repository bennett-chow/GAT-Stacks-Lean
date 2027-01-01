/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! # Elementary steps of the common-seed (Skorokhod) construction

Source: Metric Geometry · Metric Measure Spaces, "How to put observations on one probability
space" (`metric-geometry/metric-measure-spaces/laws.html`: section `#weak` and its boxed
statement `#realize`; the cells of small diameter in `#partitions`; the same interval
construction is reused in `#conditional` and `#product`).

The page puts converging laws `μᵢ ⇒ μ` on the unit interval with one uniform seed. This file
proves the elementary real-variable steps of that argument; it does not prove the Skorokhod
representation theorem itself, weak convergence, or any statement about Polish spaces.

* **Open-set tests.** For an open set `G` of a pseudo-metric space with nonempty complement,
  `openTest G j x = min 1 (j · d(x, Gᶜ))` lies between `0` and the indicator `1_G(x)`, increases
  in `j : ℕ`, and tends to `1_G(x)` for every `x`. When `G` is the whole space, `Gᶜ = ∅` and
  Mathlib's junk value `Metric.infDist x ∅ = 0` makes every test `0`, so the tests do not tend to
  the indicator `1`; this is why the page handles the whole space separately
  (`not_tendsto_openTest_univ`).
* **Charged spheres.** For an s-finite (in particular a finite) Borel measure `μ` and a center
  `x`, only countably many radii `r` have `μ (sphere x r) > 0`; hence every nonempty open interval
  of radii contains a radius with `μ (sphere x r) = 0`. This is the step "choose the balls with
  boundary of `μ`-mass zero". That the sphere contains the boundary of the open ball is not
  proved here.
* **Interval allocation.** A parent interval starting at `p` is divided among children
  `i : Fin N` in the fixed order of `Fin N`; child `i` receives
  `seedCell p m i = [leftEnd p m i, leftEnd p m i + m i)` where
  `leftEnd p m i = p + ∑_{j < i} m j`. Consecutive cells abut, the last ends at `p + ∑ m`, the
  Lebesgue length of cell `i` is `m i`, and for nonnegative masses the cells are pairwise
  disjoint and partition `[p, p + ∑ m)`.
* **Eventual agreement.** If the parent left ends `pₙ → p` and the masses `mₙ n i → m i`, then
  every left and right end converges (finitely many siblings precede each cell). A seed `u` in
  the open cell `(leftEnd p m i, leftEnd p m i + m i)` lies in the `n`-th cell `i` for all large
  `n`; for nonnegative limit masses, every seed in `[p, p + ∑ m)` that is not a left end of the
  limit allocation has this property. Endpoints must be excluded: see the checks file for
  `m = (1/2, 1/2)`, `mₙ = (1/2 + 1/(n+1), 1/2 − 1/(n+1))`, `u = 1/2`.
* **Distance after agreement.** Two points in the closure of a bounded set of diameter at most
  `δ` are at distance at most `δ` (the page uses `δ = 2^{-k}` for level-`k` cells).

The page's nested induction over levels (parent intervals are the cells of the previous level)
is not formalized here; the offset `p` and the convergence `pₙ → p` are the interface for it.
-/

namespace RicciFlow.MeasureTheory.SeedIntervalAllocation

open _root_.MeasureTheory Filter Topology

/-! ## Open-set tests -/

/-- The open-set test `min(1, j · d(x, Gᶜ))` of the page, for `j : ℕ`. Here
`Metric.infDist x Gᶜ` is the distance from `x` to the complement of `G` (Mathlib sets it to `0`
when `Gᶜ` is empty). Its values lie in `[0, 1]` (`openTest_nonneg`, `openTest_le_indicator`);
its continuity in `x` is not proved here. -/
noncomputable def openTest {X : Type*} [PseudoMetricSpace X] (G : Set X) (j : ℕ) (x : X) : ℝ :=
  min 1 ((j : ℝ) * Metric.infDist x Gᶜ)

/-- The open-set tests are nonnegative. -/
theorem openTest_nonneg {X : Type*} [PseudoMetricSpace X] (G : Set X) (j : ℕ) (x : X) :
    0 ≤ openTest G j x :=
  le_min zero_le_one (mul_nonneg j.cast_nonneg Metric.infDist_nonneg)

/-- The open-set tests lie below the indicator `1_G`: on `G` they are at most `1`, and off `G`
the point lies in `Gᶜ`, so its distance to `Gᶜ` is `0`. No hypothesis on `G` is needed. -/
theorem openTest_le_indicator {X : Type*} [PseudoMetricSpace X] (G : Set X) (j : ℕ) (x : X) :
    openTest G j x ≤ G.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ G
  · rw [Set.indicator_of_mem hx]
    exact min_le_left _ _
  · rw [Set.indicator_of_notMem hx, openTest, Metric.infDist_zero_of_mem (Set.mem_compl hx),
      mul_zero, min_eq_right zero_le_one]

/-- The open-set tests increase with `j`, since `d(x, Gᶜ) ≥ 0`. -/
theorem monotone_openTest {X : Type*} [PseudoMetricSpace X] (G : Set X) (x : X) :
    Monotone fun j : ℕ => openTest G j x := by
  intro j k hjk
  exact min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) Metric.infDist_nonneg)

/-- For an open `G` with nonempty complement, the open-set tests tend to the indicator `1_G(x)`
at every point. On `G`, openness makes `Gᶜ` closed, and nonemptiness of `Gᶜ` makes
`d(x, Gᶜ) > 0` (`IsClosed.notMem_iff_infDist_pos`), so `j · d(x, Gᶜ) ≥ 1` for large `j`. Off `G`
every test is `0`. -/
theorem tendsto_openTest {X : Type*} [PseudoMetricSpace X] {G : Set X} (hG : IsOpen G)
    (hGc : Gᶜ.Nonempty) (x : X) :
    Tendsto (fun j : ℕ => openTest G j x) atTop (𝓝 (G.indicator (fun _ => (1 : ℝ)) x)) := by
  by_cases hx : x ∈ G
  · rw [Set.indicator_of_mem hx]
    have hd : 0 < Metric.infDist x Gᶜ :=
      (hG.isClosed_compl.notMem_iff_infDist_pos hGc).mp (fun h => h hx)
    obtain ⟨J, hJ⟩ := exists_nat_ge (1 / Metric.infDist x Gᶜ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨J, fun j hj => ?_⟩)
    have hjJ : (J : ℝ) ≤ j := Nat.cast_le.mpr hj
    have h1 : 1 ≤ (j : ℝ) * Metric.infDist x Gᶜ := by
      have := (div_le_iff₀ hd).mp (hJ.trans hjJ)
      linarith
    exact (min_eq_left h1).symm
  · rw [Set.indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    change (0 : ℝ) = openTest G j x
    rw [openTest, Metric.infDist_zero_of_mem (Set.mem_compl hx), mul_zero,
      min_eq_right zero_le_one]

/-- Junk case: for `G` the whole space, `Gᶜ = ∅` and `Metric.infDist x ∅ = 0`, so every test
vanishes. -/
theorem openTest_univ {X : Type*} [PseudoMetricSpace X] (j : ℕ) (x : X) :
    openTest (Set.univ : Set X) j x = 0 := by
  rw [openTest, Set.compl_univ, Metric.infDist_empty, mul_zero, min_eq_right zero_le_one]

/-- Junk case: for `G` the whole space the tests (all `0`) do not tend to the indicator, which
is `1`. This is why the page treats the whole space separately. -/
theorem not_tendsto_openTest_univ {X : Type*} [PseudoMetricSpace X] (x : X) :
    ¬ Tendsto (fun j : ℕ => openTest (Set.univ : Set X) j x) atTop
      (𝓝 ((Set.univ : Set X).indicator (fun _ => (1 : ℝ)) x)) := by
  intro h
  simp only [openTest_univ, Set.indicator_univ] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-! ## Spheres of positive mass -/

/-- For an s-finite measure (for example a finite law) on a pseudo-metric space whose open sets
are measurable, only countably many radii `r` give the sphere `{y | dist y x = r}` positive mass.
The spheres are disjoint level sets of the measurable function `y ↦ dist y x`. -/
theorem countable_setOf_sphere_measure_pos {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (x : X) :
    {r : ℝ | 0 < μ (Metric.sphere x r)}.Countable :=
  Measure.countable_meas_level_set_pos (g := fun y => dist y x)
    (continuous_id.dist continuous_const).measurable

/-- Every nonempty open interval `(a, b)` of radii contains a radius whose sphere has
`μ`-measure zero, because the charged radii form a countable set, whose complement in `ℝ` is
dense. -/
theorem exists_mem_Ioo_sphere_measure_eq_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (x : X) {a b : ℝ}
    (hab : a < b) : ∃ r ∈ Set.Ioo a b, μ (Metric.sphere x r) = 0 := by
  have hd : Dense {r : ℝ | 0 < μ (Metric.sphere x r)}ᶜ :=
    (countable_setOf_sphere_measure_pos μ x).dense_compl ℝ
  obtain ⟨r, hr, hrc⟩ := hd.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.mpr hab)
  exact ⟨r, hr, by simpa [pos_iff_ne_zero] using hrc⟩

/-! ## Allocation of an interval to children -/

/-- Left end of the cell of child `i` when the interval starting at `p` is divided among children
`Fin N` in their order, child `j` receiving length `m j`: `p + ∑_{j < i} m j`. -/
def leftEnd {N : ℕ} (p : ℝ) (m : Fin N → ℝ) (i : Fin N) : ℝ :=
  p + ∑ j ∈ Finset.Iio i, m j

/-- The cell `[leftEnd p m i, leftEnd p m i + m i)` of child `i`, of length `m i`. A uniform seed
in this cell selects child `i`. -/
def seedCell {N : ℕ} (p : ℝ) (m : Fin N → ℝ) (i : Fin N) : Set ℝ :=
  Set.Ico (leftEnd p m i) (leftEnd p m i + m i)

/-- The right end of cell `i` is `p + ∑_{j ≤ i} m j`. -/
theorem leftEnd_add_eq {N : ℕ} (p : ℝ) (m : Fin N → ℝ) (i : Fin N) :
    leftEnd p m i + m i = p + ∑ j ∈ Finset.Iic i, m j := by
  rw [leftEnd, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self]
  ring

/-- The first cell starts at the parent's left end `p`. -/
theorem leftEnd_zero {n : ℕ} (p : ℝ) (m : Fin (n + 1) → ℝ) : leftEnd p m 0 = p := by
  rw [leftEnd, ← bot_eq_zero, Finset.Iio_bot, Finset.sum_empty, add_zero]

/-- Consecutive cells abut: the right end of cell `i` is the left end of cell `i + 1`. -/
theorem leftEnd_castSucc_add {n : ℕ} (p : ℝ) (m : Fin (n + 1) → ℝ) (i : Fin n) :
    leftEnd p m i.castSucc + m i.castSucc = leftEnd p m i.succ := by
  rw [leftEnd_add_eq, leftEnd]
  congr 2

/-- The last cell ends at `p + ∑ m`, the right end of the parent interval. -/
theorem leftEnd_last_add {n : ℕ} (p : ℝ) (m : Fin (n + 1) → ℝ) :
    leftEnd p m (Fin.last n) + m (Fin.last n) = p + ∑ i, m i := by
  rw [leftEnd_add_eq, ← Fin.top_eq_last, Finset.Iic_top]

/-- The Lebesgue measure of cell `i` is `ENNReal.ofReal (m i)`: its length `m i`, or `0` if
`m i < 0`. For a uniform seed in `[0, 1)` and a cell inside `[0, 1)`, this is the probability that
the seed selects child `i`. -/
theorem volume_seedCell {N : ℕ} (p : ℝ) (m : Fin N → ℝ) (i : Fin N) :
    volume (seedCell p m i) = ENNReal.ofReal (m i) := by
  rw [seedCell, Real.volume_Ico, add_sub_cancel_left]

/-- For `i < k`, the right end of cell `i` is at most the left end of cell `k`, when masses are
nonnegative. -/
theorem leftEnd_add_le_leftEnd {N : ℕ} (p : ℝ) {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    {i k : Fin N} (hik : i < k) : leftEnd p m i + m i ≤ leftEnd p m k := by
  rw [leftEnd_add_eq, leftEnd]
  gcongr
  · exact fun j _ _ => hm j
  · intro j hj
    simp only [Finset.mem_Iic] at hj
    simpa using hj.trans_lt hik

/-- With nonnegative masses the cells are pairwise disjoint. -/
theorem pairwise_disjoint_seedCell {N : ℕ} (p : ℝ) {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i) :
    Pairwise (Function.onFun Disjoint (seedCell p m)) := by
  have key : ∀ i k : Fin N, i < k → Disjoint (seedCell p m i) (seedCell p m k) := by
    intro i k hik
    exact Set.Ico_disjoint_Ico_same.mono (Set.Ico_subset_Ico_right
      (leftEnd_add_le_leftEnd p hm hik)) (Set.Ico_subset_Ico_left le_rfl) |>.mono_left
      le_rfl
  intro i k hik
  rcases lt_or_gt_of_ne hik with h | h
  · exact key i k h
  · exact (key k i h).symm

/-- With nonnegative masses, every seed `u ∈ [p, p + ∑ m)` lies in exactly one cell. (The proof
takes the first `i` whose right end exceeds `u`; uniqueness is disjointness.) -/
theorem existsUnique_mem_seedCell {N : ℕ} {p : ℝ} {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i) {u : ℝ}
    (hu : u ∈ Set.Ico p (p + ∑ i, m i)) : ∃! i, u ∈ seedCell p m i := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter (fun i => u < leftEnd p m i + m i) with hS
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rcases N.eq_zero_or_pos with h0 | hpos
    · subst h0
      simp at hu
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      have hl : Fin.last n ∉ S := by simp [hne]
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
      rw [leftEnd_last_add] at hl
      linarith [hu.2]
  set i := S.min' hSne with hi
  have hiS : i ∈ S := S.min'_mem hSne
  have hiR : u < leftEnd p m i + m i := by
    simpa [hS] using hiS
  have hiL : leftEnd p m i ≤ u := by
    by_cases hemp : (Finset.Iio i).Nonempty
    · set k := (Finset.Iio i).max' hemp
      have hk : k < i := Finset.mem_Iio.mp ((Finset.Iio i).max'_mem hemp)
      have hkS : k ∉ S := fun h => (not_le.mpr hk) (S.min'_le k h)
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hkS
      have hIio : Finset.Iio i = Finset.Iic k := by
        ext j
        simp only [Finset.mem_Iio, Finset.mem_Iic]
        constructor
        · intro hj
          exact (Finset.Iio i).le_max' j (Finset.mem_Iio.mpr hj)
        · intro hj
          exact hj.trans_lt hk
      rw [leftEnd, hIio, ← leftEnd_add_eq]
      exact hkS
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [leftEnd, hemp, Finset.sum_empty, add_zero]
      exact hu.1
  refine ⟨i, ⟨hiL, hiR⟩, fun k hk => ?_⟩
  by_contra hki
  exact Set.disjoint_left.mp (pairwise_disjoint_seedCell p hm hki) hk ⟨hiL, hiR⟩

/-- With nonnegative masses, the cells partition `[p, p + ∑ m)`. -/
theorem iUnion_seedCell {N : ℕ} (p : ℝ) {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i) :
    (⋃ i, seedCell p m i) = Set.Ico p (p + ∑ i, m i) := by
  ext u
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hL, hR⟩
    have hp : p ≤ leftEnd p m i :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hm j)
    have hR' : leftEnd p m i + m i ≤ p + ∑ i, m i := by
      rw [leftEnd_add_eq]
      gcongr
      · exact fun j _ _ => hm j
      · exact Finset.subset_univ _
    exact ⟨hp.trans hL, hR.trans_le hR'⟩
  · intro hu
    obtain ⟨i, hi, -⟩ := existsUnique_mem_seedCell hm hu
    exact ⟨i, hi⟩

/-! ## Convergence of the allocation and eventual agreement -/

/-- If the parent left ends and all masses converge, so does each left end: it is `p` plus a
finite sum of masses. -/
theorem tendsto_leftEnd {N : ℕ} {p : ℝ} {m : Fin N → ℝ} {pₙ : ℕ → ℝ} {mₙ : ℕ → Fin N → ℝ}
    (hp : Tendsto pₙ atTop (𝓝 p)) (hm : ∀ i, Tendsto (fun n => mₙ n i) atTop (𝓝 (m i)))
    (i : Fin N) : Tendsto (fun n => leftEnd (pₙ n) (mₙ n) i) atTop (𝓝 (leftEnd p m i)) :=
  hp.add (tendsto_finsetSum _ fun j _ => hm j)

/-- If the parent left ends and all masses converge, so does each right end. -/
theorem tendsto_leftEnd_add {N : ℕ} {p : ℝ} {m : Fin N → ℝ} {pₙ : ℕ → ℝ} {mₙ : ℕ → Fin N → ℝ}
    (hp : Tendsto pₙ atTop (𝓝 p)) (hm : ∀ i, Tendsto (fun n => mₙ n i) atTop (𝓝 (m i)))
    (i : Fin N) :
    Tendsto (fun n => leftEnd (pₙ n) (mₙ n) i + mₙ n i) atTop (𝓝 (leftEnd p m i + m i)) :=
  (tendsto_leftEnd hp hm i).add (hm i)

/-- A seed strictly inside the limit cell `i` lies in the `n`-th cell `i` for all large `n`:
both ends converge, so eventually the `n`-th left end is below `u` and the `n`-th right end is
above `u`. -/
theorem eventually_mem_seedCell {N : ℕ} {p : ℝ} {m : Fin N → ℝ} {pₙ : ℕ → ℝ}
    {mₙ : ℕ → Fin N → ℝ} (hp : Tendsto pₙ atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun n => mₙ n i) atTop (𝓝 (m i))) {i : Fin N} {u : ℝ}
    (hu : u ∈ Set.Ioo (leftEnd p m i) (leftEnd p m i + m i)) :
    ∀ᶠ n in atTop, u ∈ seedCell (pₙ n) (mₙ n) i := by
  have hL := (tendsto_leftEnd hp hm i).eventually (gt_mem_nhds hu.1)
  have hR := (tendsto_leftEnd_add hp hm i).eventually (lt_mem_nhds hu.2)
  filter_upwards [hL, hR] with n hLn hRn
  exact ⟨hLn.le, hRn⟩

/-- Off the finitely many left ends of the limit allocation (nonnegative limit masses), a seed in
`[p, p + ∑ m)` has a limit cell `i`, and lies in the `n`-th cell `i` for all large `n`. The limit
masses are used for the partition; the approximating masses need no sign condition. -/
theorem exists_eventually_mem_seedCell {N : ℕ} {p : ℝ} {m : Fin N → ℝ} {pₙ : ℕ → ℝ}
    {mₙ : ℕ → Fin N → ℝ} (hp : Tendsto pₙ atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun n => mₙ n i) atTop (𝓝 (m i))) (hm0 : ∀ i, 0 ≤ m i) {u : ℝ}
    (hu : u ∈ Set.Ico p (p + ∑ i, m i)) (hend : ∀ i, u ≠ leftEnd p m i) :
    ∃ i, u ∈ seedCell p m i ∧ ∀ᶠ n in atTop, u ∈ seedCell (pₙ n) (mₙ n) i := by
  obtain ⟨i, hi, -⟩ := existsUnique_mem_seedCell hm0 hu
  refine ⟨i, hi, eventually_mem_seedCell hp hm ⟨lt_of_le_of_ne hi.1 (hend i).symm, hi.2⟩⟩

/-! ## Distance of points in a common cell closure -/

/-- Two points in the closure of a bounded set `C` with `diam C ≤ δ` are at distance at most
`δ`; closure does not increase the diameter. Boundedness is needed because Mathlib's
`Metric.diam` is `0` for unbounded sets. -/
theorem dist_le_of_mem_closure {X : Type*} [PseudoMetricSpace X] {C : Set X} {δ : ℝ}
    (hC : Bornology.IsBounded C) (hdiam : Metric.diam C ≤ δ) {x y : X} (hx : x ∈ closure C)
    (hy : y ∈ closure C) : dist x y ≤ δ :=
  (Metric.dist_le_diam_of_mem hC.closure hx hy).trans ((Metric.diam_closure C).le.trans hdiam)

end RicciFlow.MeasureTheory.SeedIntervalAllocation
