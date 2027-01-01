/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality in transport of two heat laws

The formal results concern the supporting costs, ordered tails and changes of
threshold in the proof. Existence of the couplings, the heat inequalities and
the identification of the Euclidean factor are in the text.
-/

namespace RicciFlow.Bamler.HeatEquality

open Set Filter Topology

/-- The cost along a chain of labels bounds the total potential difference. -/
-- BEGIN READER chain
theorem chain (u c : ℕ → ℝ) (n : ℕ) (h : ∀ i, u (i + 1) - u i ≤ c i) :
    u n - u 0 ≤ ∑ i ∈ Finset.range n, c i := by
  rw [← Finset.sum_range_sub u]
  exact Finset.sum_le_sum fun i _ => h i
-- END READER chain

/-- A lower bound on the cost of every path follows by closing it with one edge. -/
-- BEGIN READER close
theorem close (S : Set ℝ) (h : S.Nonempty) (c : ℝ) (hp : ∀ a ∈ S, 0 ≤ a + c) :
    -c ≤ sInf S := by
  exact le_csInf h fun a ha => by linarith [hp a ha]
-- END READER close

/-- Appending an edge compares two infima even when neither is attained. -/
-- BEGIN READER append_edge
theorem append_edge (A B : Set ℝ) (h : A.Nonempty) (hb : BddBelow B) (c : ℝ)
    (hp : ∀ a ∈ A, a + c ∈ B) : sInf B ≤ sInf A + c := by
  have ha : sInf B - c ≤ sInf A := le_csInf h fun a h' =>
    sub_le_iff_le_add.mpr (csInf_le hb (hp a h'))
  linarith
-- END READER append_edge

/-- The two cross inequalities imply a common modulus for the labels. -/
-- BEGIN READER modulus
theorem modulus (a b D r p q : ℝ) (f : ℝ → ℝ) (hf : Monotone f)
    (hp : p ≤ D + r) (hq : q ≤ D + r) (ha : a - b ≤ f p - f D)
    (hb : b - a ≤ f q - f D) : |a - b| ≤ f (D + r) - f D := by
  exact abs_sub_le_iff.mpr ⟨by linarith [hf hp], by linarith [hf hq]⟩
-- END READER modulus

/-- A cross bound separates the two indicated threshold sets. -/
-- BEGIN READER separation
theorem separation (a b D d c : ℝ) (f : ℝ → ℝ) (hf : StrictMono f)
    (hab : a - b ≤ f d - f D) (ha : c ≤ a) (hb : b ≤ c) : D ≤ d := by
  exact hf.le_iff_le.mp (by linarith)
-- END READER separation

/-- The same cross bound gives an inclusion at an arbitrary radius. -/
-- BEGIN READER inclusion
theorem inclusion (a b D d c r : ℝ) (f : ℝ → ℝ) (hf : Monotone f)
    (hab : a - b ≤ f d - f D) (ha : c < a) (hd : d < r) :
    c + f D - f r < b := by
  linarith [hf hd.le]
-- END READER inclusion

/-- A strictly convex lower comparison forces uniqueness up to null sets of
a minimizing set of a given mass. This form uses the two excess masses. -/
-- BEGIN READER unique_mass
theorem unique_mass (C : ℝ → ℝ) (p d a b : ℝ) (hd : 0 ≤ d)
    (hs : 0 < d → 2 * C p < C (p - d) + C (p + d))
    (ha : C (p - d) ≤ a) (hb : C (p + d) ≤ b)
    (h : a + b = 2 * C p) : d = 0 := by
  by_contra hn
  linarith [hs (lt_of_le_of_ne hd (Ne.symm hn))]
-- END READER unique_mass

/-- Enlarge a threshold first on one side, then on the other. -/
-- BEGIN READER squeeze
theorem squeeze (U V r h k : ℝ) (h1 : r - h ≤ U)
    (h2 : U - k ≤ V) (h3 : V ≤ r - h - k) :
    U = r - h ∧ V = r - h - k := by
  constructor <;> linarith
-- END READER squeeze

/-- The two changes of threshold needed for the derivative argument. -/
-- BEGIN READER sandwich
theorem sandwich (u b : ℝ → ℝ) (c h : ℝ)
    (hf : u (c + h) ≤ u c + b h) (hr : u (c + h + -h) ≤ u (c + h) + b (-h)) :
    -b (-h) ≤ u (c + h) - u c ∧ u (c + h) - u c ≤ b h := by
  rw [add_neg_cancel_right] at hr
  constructor <;> linarith
-- END READER sandwich

/-- A common local upper bound on every increment forces a derivative.
The negative increment supplies the opposite inequality. -/
-- BEGIN READER forced_derivative
theorem forced_derivative (u b : ℝ → ℝ) (c a : ℝ) (hb : b 0 = 0)
    (hd : HasDerivAt b a 0) (hu : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x, u (x + h) ≤ u x + b h) :
    HasDerivAt u a c := by
  have hf : Tendsto (fun h : ℝ => h⁻¹ * b h) (𝓝[≠] 0) (𝓝 a) := by
    simpa [hb] using hd.tendsto_slope_zero
  have hg : Tendsto (fun h : ℝ => h⁻¹ * -b (-h)) (𝓝[≠] 0) (𝓝 a) := by
    have hn : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · exact (show Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) by
          have ht : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
          simpa using ht.neg).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    simpa [Function.comp_def] using hf.comp hn
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hi : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      min (h⁻¹ * b h) (h⁻¹ * -b (-h)) ≤ h⁻¹ • (u (c + h) - u c) ∧
      h⁻¹ • (u (c + h) - u c) ≤ max (h⁻¹ * b h) (h⁻¹ * -b (-h)) := by
    have hm : Tendsto (fun h : ℝ => -h) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).neg
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,
      (hm.eventually hu).filter_mono nhdsWithin_le_nhds] with h hp hn
    obtain ⟨hl, hr⟩ := sandwich u b c h (hp c) (hn (c + h))
    simp only [smul_eq_mul]
    rcases le_total 0 h⁻¹ with ht | ht
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_left hl ht),
        (mul_le_mul_of_nonneg_left hr ht).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left hr ht),
        (mul_le_mul_of_nonpos_left hl ht).trans (le_max_right _ _)⟩
  have lo := hf.min hg
  have up := hf.max hg
  rw [min_self] at lo
  rw [max_self] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2)
-- END READER forced_derivative

/-- A common derivative forces affine differences. -/
-- BEGIN READER affine
theorem affine (u : ℝ → ℝ) (a : ℝ) (h : ∀ x, HasDerivAt u a x) (x y : ℝ) :
    u y - u x = a * (y - x) := by
  let v := fun t => u t - a * t
  have hv (t : ℝ) : HasDerivAt v 0 t := by
    have ht := (h t).sub ((hasDerivAt_id' t).const_mul a)
    rw [mul_one, sub_self] at ht
    exact ht
  have he : v y = v x := is_const_of_deriv_eq_zero
    (fun t => (hv t).differentiableAt) (fun t => (hv t).deriv) y x
  dsimp [v] at he
  linarith
-- END READER affine

/-- A local metric bound telescopes along a sufficiently fine chain. -/
-- BEGIN READER length
theorem length (x d : ℕ → ℝ) (n : ℕ) (h : ∀ i, |x (i + 1) - x i| ≤ d i) :
    |x n - x 0| ≤ ∑ i ∈ Finset.range n, d i := by
  rw [← Finset.sum_range_sub x]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
-- END READER length

/-- The tangent estimate in terms of the normalized difference of labels. -/
-- BEGIN READER tangent
theorem tangent (a b A K D c : ℝ) (h : a - b ≤ c - K)
    (x y u : ℝ) (hx : a = u + A * x) (hy : b = u + A * (y + D)) :
    K + A * (x - y - D) ≤ c := by
  rw [hx, hy] at h
  linarith
-- END READER tangent

/-- Integration of a supporting affine function gives the sharp lower bound. -/
-- BEGIN READER average
theorem average (u v a b D K c : ℝ) (hx : u - v = D)
    (h : K + a * (u - v - b) ≤ c) (hb : b = D) : K ≤ c := by
  simpa [hb, hx] using h
-- END READER average

/-- The concave metric transform is subadditive by comparison with the chord. -/
-- BEGIN READER subadd
theorem subadd (x y : ℝ) (f : ℝ → ℝ) (h : 0 < x + y)
    (hx : x * f (x + y) ≤ (x + y) * f x) (hy : y * f (x + y) ≤ (x + y) * f y) :
    f (x + y) ≤ f x + f y := by
  apply le_of_mul_le_mul_left _ h
  linarith
-- END READER subadd

/-- Cycling equal blocks strictly reduces the cost. -/
-- BEGIN READER swap
theorem swap (m b x y c N : ℝ) (hm : 0 < m) (h : x + N * y < (N + 1) * c) :
    b - (N + 1) * m * c + m * x + N * m * y < b := by
  linarith [mul_lt_mul_of_pos_left h hm]
-- END READER swap

end RicciFlow.Bamler.HeatEquality
