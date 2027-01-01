/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Ordinary gradient-excess mass across overlapping compact chart pieces

The weights on a closed row need only add up to one asymptotically on the
support of its nonnegative integrand. Convergence of the finite weighted
integrals then gives convergence of the whole integral, even if the total
volume of the rows is unbounded.
-/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- Recover unweighted mass on a sequence of measure spaces from an approximate
finite partition of unity on the moving support. The limiting pieces may overlap. -/
theorem closedSlice_integral_of_finite_chart_weights {X J : Type*} [MeasurableSpace X] [Fintype J]
    (μ : ℕ → Measure X) (u : ℕ → X → ℝ) (w : J → ℕ → X → ℝ) (L : J → ℝ)
    (pos : ∀ i x, 0 ≤ u i x) (int : ∀ᶠ i in atTop, Integrable (u i) (μ i))
    (pieces : ∀ j, ∀ᶠ i in atTop, Integrable (fun x => w j i x * u i x) (μ i))
    (conv : ∀ j, Tendsto (fun i => ∫ x, w j i x * u i x ∂μ i) atTop (𝓝 (L j)))
    (cover : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ support (u i),
      |(∑ j, w j i x) - 1| ≤ ε) :
    Tendsto (fun i => ∫ x, u i x ∂μ i) atTop (𝓝 (∑ j, L j)) := by
  classical
  let A i := ∫ x, u i x ∂μ i
  let B i := ∑ j, ∫ x, w j i x * u i x ∂μ i
  have nh : Tendsto B atTop (𝓝 (∑ j, L j)) := tendsto_finsetSum Finset.univ fun j _ => conv j
  have zero (i : ℕ) : 0 ≤ A i := integral_nonneg (pos i)
  have bounds (ε : ℝ) (hp : 0 < ε) :
      ∀ᶠ i in atTop, (1 - ε) * A i ≤ B i ∧ B i ≤ (1 + ε) * A i := by
    filter_upwards [cover ε hp,int,eventually_all.mpr pieces] with i hc hi hj
    let U x := ∑ j, w j i x * u i x
    have hU : Integrable U (μ i) := integrable_finsetSum _ fun j _ => hj j
    have mass : (∫ x, U x ∂μ i) = B i := integral_finsetSum _ fun j _ => hj j
    have bd (x : X) : (1 - ε) * u i x ≤ U x ∧ U x ≤ (1 + ε) * u i x := by
      change _ ≤ ∑ j, w j i x * u i x ∧ (∑ j, w j i x * u i x) ≤ _
      rw [← Finset.sum_mul]
      by_cases hx : u i x = 0
      · simp [hx]
      obtain ⟨lo,up⟩ := abs_le.mp (hc x hx)
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) (pos i x),
        mul_le_mul_of_nonneg_right (by linarith) (pos i x)⟩
    have lb := integral_mono (hi.const_mul (1 - ε)) hU (fun x => (bd x).1)
    have ub := integral_mono hU (hi.const_mul (1 + ε)) (fun x => (bd x).2)
    simpa only [mass,integral_const_mul,A] using And.intro lb ub
  let ratio i := if A i = 0 then 1 else B i / A i
  have near : Tendsto ratio atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [bounds (ε / 2) (half_pos hε)] with i hi
    rw [Real.dist_eq]
    by_cases hz : A i = 0
    · simpa only [ratio,ite_eq_left hz,sub_self,abs_zero] using hε
    have ai : 0 < A i := lt_of_le_of_ne (zero i) (Ne.symm hz)
    have lo := (le_div_iff₀ ai).mpr hi.1
    have up := (div_le_iff₀ ai).mpr hi.2
    rw [show ratio i = B i / A i from ite_eq_right hz,abs_lt]
    exact ⟨by linarith,by linarith⟩
  have quot := nh.div near one_ne_zero
  rw [div_one] at quot
  apply quot.congr'
  filter_upwards [near.eventually_ne one_ne_zero, bounds 1 zero_lt_one] with i nz hi
  change B i / ratio i = A i
  apply (div_eq_iff nz).mpr
  by_cases hz : A i = 0
  · rw [hz] at hi ⊢
    simp only [mul_zero,zero_mul] at hi ⊢
    exact le_antisymm hi.2 hi.1
  · rw [show ratio i = B i / A i from ite_eq_right hz]
    field_simp

end RicciFlow.VolumeDichotomy
