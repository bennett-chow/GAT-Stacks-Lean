/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.L2RadialTranslation
import CheegerColdingNaber.MeasureTheory.L2TranslationProduct
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Union
import Mathlib.MeasureTheory.Measure.Doubling

/-! Directional comparison forces product measure in the genuine L2 metric product.
The finite-shell proof uses explicit radial confinement, sharp equal-width model
ratios and disjoint Borel envelopes. It never assumes a polar disintegration of
the target measure. Positive-radius sphere-nullity and doubling are derived from
the same directional comparison. Source: Cheeger--Colding I, Proposition 1.35,
pp.419--420, (1.36)--(1.39), with the corrected Appendix A.2 comparison. -/

noncomputable section
namespace MeasureTheory.Measure
open Set Metric WithLp Filter Finset
open scoped Topology ENNReal



private theorem measure_le_sum_open_radial_shells
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (B : Set X) (A : ℕ → ℝ) (N : ℕ)
    (hcover : ∀ x ∈ B, A 0 < dist p x ∧ dist p x ≤ A N)
    (hnull : ∀ j ∈ range N, μ (sphere p (A (j + 1))) = 0) :
    μ B ≤ ∑ j ∈ range N, μ (B ∩ {x | A j < dist p x ∧ dist p x < A (j + 1)}) := by
  let H := fun j => B ∩ {x | A j < dist p x ∧ dist p x ≤ A (j + 1)}
  let U := fun j => B ∩ {x | A j < dist p x ∧ dist p x < A (j + 1)}
  have hcover' : B ⊆ ⋃ j ∈ range N, H j := by
    intro x hx
    have hh := Ioc_subset_biUnion_Ioc N A (hcover x hx)
    simp only [mem_iUnion, Set.mem_Ioc] at hh
    obtain ⟨j, hj, hrad⟩ := hh
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hx, hrad⟩⟩
  calc
    μ B ≤ μ (⋃ j ∈ range N, H j) := measure_mono hcover'
    _ ≤ ∑ j ∈ range N, μ (H j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ range N, μ (U j) := by
      apply sum_le_sum
      intro j hj
      have hsub : H j ⊆ U j ∪ sphere p (A (j + 1)) := by
        intro x hx
        by_cases he : dist p x < A (j + 1)
        · exact Or.inl ⟨hx.1, hx.2.1, he⟩
        · exact Or.inr (by simpa only [mem_sphere, dist_comm x p] using
            (le_antisymm hx.2.2 (le_of_not_gt he)))
      calc
        μ (H j) ≤ μ (U j ∪ sphere p (A (j + 1))) := measure_mono hsub
        _ ≤ μ (U j) + μ (sphere p (A (j + 1))) := measure_union_le _ _
        _ = μ (U j) := by rw [hnull j hj, add_zero]

private theorem sum_measure_radial_shell_envelopes_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (p : X) (B : Set X) (hB : MeasurableSet B)
    (A : ℕ → ℝ) (hA : Monotone A) (N : ℕ) :
    (∑ j ∈ range N, μ (B ∩ {x | A j < dist p x ∧ dist p x ≤ A (j + 1)})) ≤ μ B := by
  let V := fun j => B ∩ {x | A j < dist p x ∧ dist p x ≤ A (j + 1)}
  have hm (j : ℕ) : MeasurableSet (V j) :=
    hB.inter ((measurableSet_Ioc).preimage (continuous_const.dist continuous_id).measurable)
  have hd : PairwiseDisjoint (↑(range N) : Set ℕ) V := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hh := hA (Nat.succ_le_of_lt hlt)
      exact (not_lt_of_ge (hxi.2.2.trans hh)) hxj.2.1
    · have hh := hA (Nat.succ_le_of_lt hlt)
      exact (not_lt_of_ge (hxj.2.2.trans hh)) hxi.2.1
  rw [← measure_biUnion_finset hd (fun j _ => hm j)]
  apply measure_mono
  exact iUnion_subset (fun _ => iUnion_subset (fun _ => inter_subset_left))


private theorem tendsto_shift_div (a : ℝ) :
    Tendsto (fun s : ℝ => (s + a) / s) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
    (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop) :
      Tendsto (fun s : ℝ => a / s) atTop (𝓝 0))
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [add_div, div_self hs.ne']

private theorem sum_normalized_geom (n : ℕ) (a b s : ℝ) (hs : s ≠ 0) :
    (∑ i ∈ range (n + 1), ((s + a) / s) ^ i * ((s + b) / s) ^ (n - i)) * s ^ n =
    ∑ i ∈ range (n + 1), (s + a) ^ i * (s + b) ^ (n - i) := by
  rw [sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hi']
  exact div_mul_cancel₀ _ (pow_ne_zero _ hs)

private theorem tendsto_equal_width_annulus_ratio (n : ℕ) (a b h : ℝ) (hh : h ≠ 0) :
    Tendsto (fun s : ℝ => ((s + a + h) ^ (n + 1) - (s + a) ^ (n + 1)) /
      ((s + b + h) ^ (n + 1) - (s + b) ^ (n + 1))) atTop (𝓝 1) := by
  let S := fun c s : ℝ => ∑ i ∈ range (n + 1),
    ((s + (c + h)) / s) ^ i * ((s + c) / s) ^ (n - i)
  have hS (c : ℝ) : Tendsto (S c) atTop (𝓝 (n + 1 : ℝ)) := by
    have H := tendsto_finsetSum (range (n + 1)) (fun i _ =>
      ((tendsto_shift_div (c + h)).pow i).mul ((tendsto_shift_div c).pow (n - i)))
    simpa only [one_pow, mul_one, sum_const, card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] using H
  have H := (hS a).div (hS b) (by positivity : (n + 1 : ℝ) ≠ 0)
  rw [div_self (by positivity : (n + 1 : ℝ) ≠ 0)] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hpow (c : ℝ) : (s + c + h) ^ (n + 1) - (s + c) ^ (n + 1) =
      S c s * s ^ n * h := by
    rw [← geom_sum₂_mul (s + c + h) (s + c) (n + 1)]
    have he : s + c + h - (s + c) = h := by ring
    rw [he]
    congr 1
    simp only [S, Nat.add_sub_cancel]
    rw [sum_normalized_geom n (c + h) c s hs.ne']
    simp [add_assoc]
  rw [hpow a, hpow b]
  simp only [Pi.div_apply]
  field_simp


/-- Directional comparison makes every positive-radius sphere null for the same measure. -/
theorem sphere_null_of_directional_comparison
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : X) (a b c d : ℝ) (U : Set X),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (p : X) (r : ℝ) (hr : 0 < r) : μ (sphere p r) = 0 := by
  have hb : μ (closedBall p r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hs : μ (sphere p r) ≠ ⊤ := ne_top_of_le_ne_top hb (measure_mono sphere_subset_closedBall)
  have hleft : Tendsto (fun ε : ℝ => ENNReal.ofReal ((r - ε) ^ n)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (r ^ n))) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((continuousAt_const.sub continuousAt_id).pow n).tendsto :
        Tendsto (fun ε : ℝ => (r - ε) ^ n) (𝓝 0) (𝓝 ((r - 0) ^ n)))
    simpa only [Function.comp_def, Pi.pow_apply, Pi.sub_apply, id_eq, sub_zero] using
      H.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun ε : ℝ => ENNReal.ofReal ((r + ε) ^ n - (r - ε) ^ n))
      (𝓝[>] 0) (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((continuousAt_const.add continuousAt_id).pow n).sub
        ((continuousAt_const.sub continuousAt_id).pow n)).tendsto :
        Tendsto (fun ε : ℝ => (r + ε) ^ n - (r - ε) ^ n) (𝓝 0)
          (𝓝 ((r + 0) ^ n - (r - 0) ^ n)))
    simpa only [Function.comp_def, Pi.pow_apply, Pi.sub_apply, Pi.add_apply, id_eq,
      add_zero, sub_zero, sub_self, ENNReal.ofReal_zero] using
      H.mono_left nhdsWithin_le_nhds
  have H : μ (sphere p r) * ENNReal.ofReal (r ^ n) ≤ 0 := by
    have hl := ENNReal.Tendsto.const_mul hleft (Or.inr hs)
    have hu := ENNReal.Tendsto.mul_const hright (Or.inr hb)
    simp only [zero_mul] at hu
    apply le_of_tendsto_of_tendsto hl hu
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    let U := {x : X | r - ε < dist p x ∧ dist p x < r + ε}
    have hopen : IsOpen U :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
    have hcomp := hcmp p 0 (r - ε) (r - ε) (r + ε) U (by simp) (by linarith [hε.2])
      le_rfl (by linarith [hε.1]) hopen (fun _ hx => ⟨hx.1, hx.2.le⟩)
    rw [zero_pow hn.ne', sub_zero] at hcomp
    have hsub : sphere p r ⊆ U := by
      intro x hx
      have he : dist p x = r := by simpa only [mem_sphere, dist_comm x p] using hx
      change r - ε < dist p x ∧ dist p x < r + ε
      rw [he]
      constructor <;> linarith [hε.1]
    calc
      μ (sphere p r) * _ ≤ μ U * _ := mul_le_mul' (measure_mono hsub) le_rfl
      _ ≤ _ := hcomp
      _ ≤ _ := mul_le_mul' le_rfl (measure_mono (by
        intro x hx
        change dist x p ≤ r
        rw [dist_comm x p]
        linarith [hx.2.1, hε.1]))
  exact (mul_eq_zero.mp (le_zero_iff.mp H)).resolve_right
    ((ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne')

/-- Directional comparison gives the sharp scalar power-volume bound. -/
theorem closedBall_power_comparison_of_directional_comparison
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : X) (a b c d : ℝ) (U : Set X),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (p : X) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    μ (closedBall p R) ≤ ENNReal.ofReal ((R / r) ^ n) * μ (closedBall p r) := by
  let U := {x : X | r < dist p x ∧ dist p x < R}
  have hopen : IsOpen U := (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
  have hcomp := hcmp p 0 r r R U (by simp) hr.le le_rfl hrR hopen
    (fun _ hx => ⟨hx.1, hx.2.le⟩)
  rw [zero_pow hn.ne', sub_zero] at hcomp
  have hmass : μ (closedBall p R) ≤ μ (closedBall p r) + μ U := by
    have hsub : closedBall p R ⊆ (closedBall p r ∪ U) ∪ sphere p R := by
      intro x hx
      have hx' : dist p x ≤ R := by simpa only [mem_closedBall, dist_comm x p] using hx
      by_cases hi : dist p x ≤ r
      · exact Or.inl (Or.inl (by simpa only [mem_closedBall, dist_comm x p] using hi))
      · by_cases ho : dist p x < R
        · exact Or.inl (Or.inr ⟨lt_of_not_ge hi, ho⟩)
        · exact Or.inr (by simpa only [mem_sphere, dist_comm x p] using
            (le_antisymm hx' (le_of_not_gt ho)))
    calc
      μ (closedBall p R) ≤ μ ((closedBall p r ∪ U) ∪ sphere p R) := measure_mono hsub
      _ ≤ μ (closedBall p r ∪ U) + μ (sphere p R) := measure_union_le _ _
      _ = μ (closedBall p r ∪ U) := by rw [sphere_null_of_directional_comparison μ n hn hcmp p R
          (hr.trans_le hrR), add_zero]
      _ ≤ _ := measure_union_le _ _
  have hsh : μ {x | 0 < dist p x ∧ dist p x ≤ r ∧
      ∃ z ∈ U, dist p x + dist x z = dist p z} ≤ μ (closedBall p r) :=
    measure_mono (fun x hx => by simpa only [mem_closedBall, dist_comm x p] using hx.2.1)
  have hpow : r ^ n ≤ R ^ n := pow_le_pow_left₀ hr.le hrR n
  have hmodel : ENNReal.ofReal (R ^ n) = ENNReal.ofReal (r ^ n) +
      ENNReal.ofReal (R ^ n - r ^ n) := by
    rw [← ENNReal.ofReal_add (pow_nonneg hr.le n) (sub_nonneg.mpr hpow)]
    congr 1
    ring
  have H : μ (closedBall p R) * ENNReal.ofReal (r ^ n) ≤
      ENNReal.ofReal (R ^ n) * μ (closedBall p r) := by
    calc
      _ ≤ (μ (closedBall p r) + μ U) * ENNReal.ofReal (r ^ n) := mul_le_mul' hmass le_rfl
      _ = μ (closedBall p r) * ENNReal.ofReal (r ^ n) + μ U * ENNReal.ofReal (r ^ n) := add_mul ..
      _ ≤ μ (closedBall p r) * ENNReal.ofReal (r ^ n) +
          ENNReal.ofReal (R ^ n - r ^ n) * μ (closedBall p r) :=
        add_le_add le_rfl (hcomp.trans (mul_le_mul' le_rfl hsh))
      _ = _ := by rw [hmodel, add_mul]; ac_rfl
  have H' := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr H
  convert H' using 1
  rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos hr n), div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

private theorem isUnifLocDoublingMeasure_of_directional_comparison
    {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : X) (a b c d : ℝ) (U : Set X),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z}) : IsUnifLocDoublingMeasure μ := by
  refine ⟨⟨(2 ^ n : ℝ).toNNReal, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with r hr x
  change 0 < r at hr
  have H := closedBall_power_comparison_of_directional_comparison μ n hn hcmp x r (2 * r)
    hr (by linarith)
  have he : 2 * r / r = 2 := by field_simp [hr.ne']
  simpa only [he, ENNReal.ofNNReal_toNNReal] using H


private theorem finite_shell_translated_ball_bound
    {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace (WithLp 2 (ℝ × X))] [BorelSpace (WithLp 2 (ℝ × X))]
    (μ : Measure (WithLp 2 (ℝ × X))) (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × X)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × X))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (hnull : ∀ p : WithLp 2 (ℝ × X), ∀ ρ : ℝ, 0 < ρ → μ (sphere p ρ) = 0)
    (o : X) {t r h s C : ℝ} (ht : 0 < t) (hr : 0 < r) (hh : 0 < h)
    (hht : h ≤ 2 * t) (hs : 0 < s - t - r) (N : ℕ) (hN : (N : ℝ) * h = 2 * r)
    (hC : ∀ j ∈ range N,
      ((s + t - r + j * h + h) ^ n - (s + t - r + j * h) ^ n) /
        ((s - t - r + j * h + h) ^ n - (s - t - r + j * h) ^ n) ≤ C) :
    μ (ball (toLp 2 (-t, o)) r) ≤ ENNReal.ofReal C *
      μ (closedBall (toLp 2 (t, o)) (r + h + 2 * (2 * t + h) * r / (s + t - r))) := by
  let p := toLp 2 (s, o)
  let B := ball (toLp 2 (-t, o)) r
  let E := closedBall (toLp 2 (t, o)) (r + h + 2 * (2 * t + h) * r / (s + t - r))
  let A := fun j : ℕ => s + t - r + j * h
  let I := fun j : ℕ => s - t - r + j * h
  let U := fun j => B ∩ {z | A j < dist p z ∧ dist p z < A (j + 1)}
  let V := fun j => E ∩ {x | I j < dist p x ∧ dist p x ≤ I (j + 1)}
  have hA (j : ℕ) : 0 < A j := by
    dsimp [A]
    have hb : 0 < s + t - r := by linarith
    exact add_pos_of_pos_of_nonneg hb (by positivity)
  have hI (j : ℕ) : 0 < I j := by dsimp [I]; positivity
  have hstepA (j : ℕ) : A (j + 1) = A j + h := by dsimp [A]; push_cast; ring
  have hstepI (j : ℕ) : I (j + 1) = I j + h := by dsimp [I]; push_cast; ring
  have hshift (j : ℕ) : I j = A j - 2 * t := by dsimp [I, A]; ring
  have hcent : dist p (toLp 2 (-t, o)) = s + t := by
    have he := prod_dist_sq_eq_of_L2 p (toLp 2 (-t, o))
    simp only [p, toLp_fst, toLp_snd, Real.dist_eq, sub_neg_eq_add, sq_abs,
      dist_self, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    have hp : 0 ≤ s + t := by linarith
    exact (sq_eq_sq₀ dist_nonneg hp).mp he
  have hcover : ∀ x ∈ B, A 0 < dist p x ∧ dist p x ≤ A N := by
    intro x hx
    have hx' : dist x (toLp 2 (-t, o)) < r := hx
    have htri := dist_triangle p x (toLp 2 (-t, o))
    rw [hcent] at htri
    have htri' := dist_triangle p (toLp 2 (-t, o)) x
    rw [hcent, dist_comm (toLp 2 (-t, o)) x] at htri'
    dsimp [A]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [hN]
    constructor <;> linarith
  have hsum := measure_le_sum_open_radial_shells μ p B A N hcover
    (fun j _ => hnull p _ (hA (j + 1)))
  have hUV (j : ℕ) (hj : j ∈ range N) : μ (U j) ≤ ENNReal.ofReal C * μ (V j) := by
    have hopen : IsOpen (U j) := isOpen_ball.inter
      ((isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
        (isOpen_lt (continuous_const.dist continuous_id) continuous_const))
    have hcomp := hcmp p (I j) (I (j + 1)) (A j) (A (j + 1)) (U j)
      (hI j).le (by rw [hstepI]; linarith)
      (by rw [hstepI, hshift]; linarith) (by rw [hstepA]; linarith) hopen
      (by intro z hz; exact ⟨hz.2.1, hz.2.2.le⟩)
    have hsub : {x | I j < dist p x ∧ dist p x ≤ I (j + 1) ∧
        ∃ z ∈ U j, dist p x + dist x z = dist p z} ⊆ V j := by
      intro x hx
      obtain ⟨z, hz, hseg⟩ := hx.2.2
      refine ⟨?_, hx.1, hx.2.1⟩
      apply prod_dist_near_center_le_of_radial_decrement o x z (by linarith)
        (le_of_lt hz.1) hseg
      apply abs_le.mpr
      have hzlo := hz.2.1
      have hzhi := hz.2.2
      have hxlo := hx.1
      have hxhi := hx.2.1
      rw [hstepA] at hzhi
      simp only [hstepI, hshift] at hxlo hxhi
      constructor <;> linarith
    have hden : 0 < I (j + 1) ^ n - I j ^ n := sub_pos.mpr
      (pow_lt_pow_left₀ (by rw [hstepI]; linarith) (hI j).le hn.ne')
    have hd0 : ENNReal.ofReal (I (j + 1) ^ n - I j ^ n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hden).ne'
    have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl hd0)
      (Or.inl ENNReal.ofReal_ne_top)).mpr hcomp
    have hratio : (A (j + 1) ^ n - A j ^ n) /
        (I (j + 1) ^ n - I j ^ n) ≤ C := by
      rw [hstepA, hstepI]
      exact hC j hj
    calc
      μ (U j) ≤ _ := hdiv
      _ = ENNReal.ofReal ((A (j + 1) ^ n - A j ^ n) /
          (I (j + 1) ^ n - I j ^ n)) *
          μ {x | I j < dist p x ∧ dist p x ≤ I (j + 1) ∧
            ∃ z ∈ U j, dist p x + dist x z = dist p z} := by
        rw [ENNReal.ofReal_div_of_pos hden, div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl
      _ ≤ ENNReal.ofReal C * μ (V j) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) (measure_mono hsub)
  calc
    μ B ≤ ∑ j ∈ range N, μ (U j) := hsum
    _ ≤ ∑ j ∈ range N, ENNReal.ofReal C * μ (V j) := sum_le_sum hUV
    _ = ENNReal.ofReal C * ∑ j ∈ range N, μ (V j) := (mul_sum ..).symm
    _ ≤ ENNReal.ofReal C * μ E := mul_le_mul' le_rfl
      (sum_measure_radial_shell_envelopes_le μ p E isClosed_closedBall.measurableSet I
        (by intro i j hij; dsimp [I]; gcongr) N)

private theorem open_ball_le_enlarged_translated_closedBall
    {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace (WithLp 2 (ℝ × X))] [BorelSpace (WithLp 2 (ℝ × X))]
    (μ : Measure (WithLp 2 (ℝ × X))) (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × X)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × X))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (hnull : ∀ p : WithLp 2 (ℝ × X), ∀ ρ : ℝ, 0 < ρ → μ (sphere p ρ) = 0)
    (o : X) {t r R C : ℝ} (ht : 0 < t) (hr : 0 < r) (hrR : r < R) (hC : 1 < C) :
    μ (ball (toLp 2 (-t, o)) r) ≤ ENNReal.ofReal C * μ (closedBall (toLp 2 (t, o)) R) := by
  have hm : 0 < min (2 * t) (R - r) := lt_min (by positivity) (sub_pos.mpr hrR)
  obtain ⟨N, hNbig⟩ := exists_nat_gt (2 * r / min (2 * t) (R - r))
  have hNpos : 0 < (N : ℝ) := (div_pos (by positivity) hm).trans hNbig
  let h := 2 * r / (N : ℝ)
  have hh : 0 < h := div_pos (by positivity) hNpos
  have hsmall : h < min (2 * t) (R - r) := by
    apply (div_lt_iff₀ hNpos).mpr
    have he := (div_lt_iff₀ hm).mp hNbig
    nlinarith
  have hN : (N : ℝ) * h = 2 * r := by dsimp [h]; field_simp
  have heps : 0 < R - r - h := by linarith [hsmall.trans_le (min_le_right _ _)]
  have herror : Tendsto (fun s : ℝ => 2 * (2 * t + h) * r / (s + t - r))
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right atTop (-r) (tendsto_atTop_add_const_right atTop t tendsto_id))
  have herr : ∀ᶠ s : ℝ in atTop, 2 * (2 * t + h) * r / (s + t - r) < R - r - h :=
    herror.eventually (Iio_mem_nhds heps)
  have hrat (j : ℕ) : ∀ᶠ s : ℝ in atTop,
      ((s + t - r + j * h + h) ^ n - (s + t - r + j * h) ^ n) /
        ((s - t - r + j * h + h) ^ n - (s - t - r + j * h) ^ n) ≤ C := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hl := tendsto_equal_width_annulus_ratio k (t - r + j * h)
      (-t - r + j * h) h hh.ne'
    have he := hl.eventually (Iio_mem_nhds hC)
    filter_upwards [he] with s hs
    simpa only [Nat.succ_eq_add_one,
      show s + (t - r + j * h) = s + t - r + j * h by ring,
      show s + (-t - r + j * h) = s - t - r + j * h by ring] using hs.le
  have hall : ∀ᶠ s : ℝ in atTop, ∀ j ∈ range N,
      ((s + t - r + j * h + h) ^ n - (s + t - r + j * h) ^ n) /
        ((s - t - r + j * h + h) ^ n - (s - t - r + j * h) ^ n) ≤ C :=
    (eventually_all_finite (range N).finite_toSet).mpr (fun j _ => hrat j)
  obtain ⟨s, hs, he, hratios⟩ := ((eventually_gt_atTop (t + r)).and (herr.and hall)).exists
  have H := finite_shell_translated_ball_bound μ n hn hcmp hnull o ht hr hh
    (hsmall.trans_le (min_le_left _ _)).le (by linarith) N hN hratios
  exact H.trans (mul_le_mul' le_rfl (measure_mono (closedBall_subset_closedBall (by linarith))))

private theorem open_ball_le_translated_closedBall
    {X : Type*} [PseudoMetricSpace X] [ProperSpace (WithLp 2 (ℝ × X))]
    [MeasurableSpace (WithLp 2 (ℝ × X))] [BorelSpace (WithLp 2 (ℝ × X))]
    (μ : Measure (WithLp 2 (ℝ × X))) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × X)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × X))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (hnull : ∀ p : WithLp 2 (ℝ × X), ∀ ρ : ℝ, 0 < ρ → μ (sphere p ρ) = 0)
    (o : X) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    μ (ball (toLp 2 (-t, o)) r) ≤ μ (closedBall (toLp 2 (t, o)) r) := by
  have hR (R : ℝ) (hrR : r < R) :
      μ (ball (toLp 2 (-t, o)) r) ≤ μ (closedBall (toLp 2 (t, o)) R) := by
    have hfac : Tendsto (fun C : ℝ => ENNReal.ofReal C) (𝓝[>] 1) (𝓝 1) := by
      simpa using (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlim := ENNReal.Tendsto.mul_const hfac
      (Or.inr (measure_closedBall_lt_top (μ := μ) (x := toLp 2 (t, o)) (r := R)).ne)
    simp only [one_mul] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with C hC
    exact open_ball_le_enlarged_translated_closedBall μ n hn hcmp hnull o ht hr hrR hC
  have hlim := tendsto_measure_biInter_gt (μ := μ) (a := r)
    (s := fun R => closedBall (toLp 2 (t, o)) R)
    (fun _ _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ _ h => closedBall_subset_closedBall h)
    ⟨r + 1, by linarith, measure_closedBall_lt_top.ne⟩
  rw [biInter_gt_closedBall] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with R hR'
  exact hR R hR'

private theorem directional_comparison_map_isometryEquiv
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (n : ℕ) (e : X ≃ᵢ Y)
    (hcmp : ∀ (p : X) (a b c d : ℝ) (U : Set X),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z}) :
    ∀ (p : Y) (a b c d : ℝ) (U : Set Y),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ.map e U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ.map e {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z} := by
  have hemb : MeasurableEmbedding (e : X → Y) := e.toHomeomorph.measurableEmbedding
  intro p a b c d U ha hab hbc hcd hU hrad
  have hd (x : X) : dist (e.symm p) x = dist p (e x) := by
    rw [← e.dist_eq, e.apply_symm_apply]
  have H := hcmp (e.symm p) a b c d (e ⁻¹' U) ha hab hbc hcd
    (hU.preimage e.continuous) (by intro z hz; simpa only [hd] using hrad (e z) hz)
  have hshadow : e ⁻¹' {x | a < dist p x ∧ dist p x ≤ b ∧
      ∃ z ∈ U, dist p x + dist x z = dist p z} =
      {x | a < dist (e.symm p) x ∧ dist (e.symm p) x ≤ b ∧
        ∃ z ∈ e ⁻¹' U, dist (e.symm p) x + dist x z = dist (e.symm p) z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hd]
    constructor
    · rintro ⟨hx, hx', z, hz, hseg⟩
      refine ⟨hx, hx', e.symm z, by simpa, ?_⟩
      simpa only [e.apply_symm_apply, ← e.dist_eq x (e.symm z)] using hseg
    · rintro ⟨hx, hx', z, hz, hseg⟩
      refine ⟨hx, hx', e z, hz, ?_⟩
      simpa only [e.dist_eq] using hseg
  rw [hemb.map_apply,
    hemb.map_apply, hshadow]
  exact H

private theorem closedBall_mass_eq_ball_of_null_sphere
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (r : ℝ) (hnull : μ (sphere p r) = 0) :
    μ (closedBall p r) = μ (ball p r) := by
  apply le_antisymm _ (measure_mono ball_subset_closedBall)
  rw [← ball_union_sphere]
  exact (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])

private theorem closed_ball_le_isometric_translated_closedBall
    {X : Type*} [PseudoMetricSpace X] [ProperSpace (WithLp 2 (ℝ × X))]
    [MeasurableSpace (WithLp 2 (ℝ × X))] [BorelSpace (WithLp 2 (ℝ × X))]
    (μ : Measure (WithLp 2 (ℝ × X))) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × X)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × X))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (hnull : ∀ p : WithLp 2 (ℝ × X), ∀ ρ : ℝ, 0 < ρ → μ (sphere p ρ) = 0)
    (e : WithLp 2 (ℝ × X) ≃ᵢ WithLp 2 (ℝ × X))
    (o : X) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    μ (closedBall (e.symm (toLp 2 (-t, o))) r) ≤
      μ (closedBall (e.symm (toLp 2 (t, o))) r) := by
  have hemb : MeasurableEmbedding (e : WithLp 2 (ℝ × X) → WithLp 2 (ℝ × X)) :=
    e.toHomeomorph.measurableEmbedding
  let ρ := μ.map e
  let : IsFiniteMeasureOnCompacts ρ := Measure.IsFiniteMeasureOnCompacts.map μ e.toHomeomorph
  let : IsLocallyFiniteMeasure ρ := inferInstance
  have hnull' (p : WithLp 2 (ℝ × X)) (r : ℝ) (hr : 0 < r) : ρ (sphere p r) = 0 := by
    dsimp [ρ]
    rw [hemb.map_apply, e.preimage_sphere]
    exact hnull _ _ hr
  have H := open_ball_le_translated_closedBall ρ n hn
    (directional_comparison_map_isometryEquiv μ n e hcmp) hnull' o ht hr
  dsimp [ρ] at H
  rw [hemb.map_apply,
    hemb.map_apply, e.preimage_ball, e.preimage_closedBall] at H
  rw [closedBall_mass_eq_ball_of_null_sphere μ _ r (hnull _ _ hr)]
  exact H

/-- Every horizontal translation preserves closed-ball mass in the genuine L2 product. -/
theorem measure_closedBall_horizontal_eq_of_directional_comparison
    {X : Type*} [PseudoMetricSpace X] [ProperSpace (WithLp 2 (ℝ × X))]
    [MeasurableSpace (WithLp 2 (ℝ × X))] [BorelSpace (WithLp 2 (ℝ × X))]
    (μ : Measure (WithLp 2 (ℝ × X))) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × X)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × X))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (o : X) (c d : ℝ) {r : ℝ} (hr : 0 < r) :
    μ (closedBall (toLp 2 (c, o)) r) = μ (closedBall (toLp 2 (d, o)) r) := by
  have hnull := sphere_null_of_directional_comparison μ n hn hcmp
  suffices H : ∀ c d : ℝ, c < d →
      μ (closedBall (toLp 2 (c, o)) r) = μ (closedBall (toLp 2 (d, o)) r) by
    rcases lt_trichotomy c d with h | h | h
    · exact H c d h
    · rw [h]
    · exact (H d c h).symm
  intro c d hcd
  let t := (d - c) / 2
  let m := (c + d) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  let e := (IsometryEquiv.vaddConst (-m)).withLpProdCongr 2 (IsometryEquiv.refl X)
  let f := (IsometryEquiv.constVSub m).withLpProdCongr 2 (IsometryEquiv.refl X)
  have heLo : e.symm (toLp 2 (-t, o)) = toLp 2 (c, o) := by
    change toLp 2 (-t - -m, o) = _
    congr 1
    dsimp [t, m]
    congr 1; ring
  have heHi : e.symm (toLp 2 (t, o)) = toLp 2 (d, o) := by
    change toLp 2 (t - -m, o) = _
    congr 1
    dsimp [t, m]
    congr 1; ring
  have hfLo : f.symm (toLp 2 (-t, o)) = toLp 2 (d, o) := by
    change toLp 2 (- -t + m, o) = _
    congr 1
    dsimp [t, m]
    congr 1; ring
  have hfHi : f.symm (toLp 2 (t, o)) = toLp 2 (c, o) := by
    change toLp 2 (-t + m, o) = _
    congr 1
    dsimp [t, m]
    congr 1; ring
  apply le_antisymm
  · simpa only [heLo, heHi] using
      closed_ball_le_isometric_translated_closedBall μ n hn hcmp hnull e o ht hr
  · simpa only [hfLo, hfHi] using
      closed_ball_le_isometric_translated_closedBall μ n hn hcmp hnull f o ht hr

/-- The same locally finite measure satisfying directional comparison is an actual Lebesgue
product. Sphere-nullity and uniform local doubling are derived, not additional hypotheses. -/
theorem l2Product_eq_volume_prod_of_directional_comparison
    {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (WithLp 2 (ℝ × X))] [BorelSpace (WithLp 2 (ℝ × X))]
    (μ : Measure (WithLp 2 (ℝ × X))) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × X)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × X))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z}) :
    ∃ ν : Measure X, μ.map (ofLp : WithLp 2 (ℝ × X) → ℝ × X) = volume.prod ν := by
  let : IsUnifLocDoublingMeasure μ := isUnifLocDoublingMeasure_of_directional_comparison μ n hn hcmp
  apply Measure.l2Product_eq_volume_prod_of_translated_closedBall μ
  intro t x r hr
  have H := measure_closedBall_horizontal_eq_of_directional_comparison μ n hn hcmp
    x.snd (x.fst + t) x.fst hr
  simpa only [WithLp.fst, WithLp.snd, Prod.mk.eta, toLp_ofLp] using H
end MeasureTheory.Measure
