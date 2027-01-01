/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Comparing with the Bryant soliton at equal scalar curvature

Pointwise and one-variable steps in the presentation of the
Chan–Lai theorem. The geometric Bianchi formula, end estimates and positive mass
theorem are separate inputs to the argument in the book.
-/

noncomputable section

open Filter Topology

namespace RicciFlow.Geometry.BryantComparison

/-- At fixed potential, a larger shift gives a smaller scalar curvature.
This works at the tip as well. -/
theorem phase_lt_iff {F : ℝ → ℝ} (hF : StrictAntiOn F (Set.Ici 0))
    {s h c R : ℝ} (hh : 0 ≤ s + h) (hc : 0 ≤ s + c) (hR : F (s + h) = R) :
    h < c ↔ F (s + c) < R := by
  rw [← hR]
  exact (add_lt_add_iff_left s).symm.trans (hF.lt_iff_gt hc hh).symm

/-- Subtract the model's scalar contraction in an orthonormal frame.
The trace-free error is D, the comparison tensor is a I + k X ⊗ X,
and b is the derivative of the radial Ricci eigenvalue with respect to R. -/
theorem divergence_square {n : ℕ} (X : Fin n → ℝ) (D : Fin n → Fin n → ℝ)
    (a k b : ℝ) (ht : ∑ i, D i i = 0) :
    let V := ∑ i, ∑ j, D i j * X i * X j
    let S := fun i j => (if i = j then a else 0) + k * X i * X j
    let div := (∑ i, ∑ j, ((D i j + S i j) ^ 2 - S i j ^ 2)) + (2 * b - 1) * V
    div + (1 - 2 * k - 2 * b) * V = ∑ i, ∑ j, (D i j) ^ 2 := by
  intro V S div
  have row (i : Fin n) :
      (∑ j, ((D i j + S i j) ^ 2 - S i j ^ 2)) =
        (∑ j, (D i j) ^ 2) + 2 * a * D i i + 2 * k * ∑ j, D i j * X i * X j := by
    calc
      _ = ∑ j, ((D i j) ^ 2 + (if i = j then 2 * a * D i j else 0) +
          2 * k * (D i j * X i * X j)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [S]
        split <;> ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  dsimp only [div, V]
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ht]
  ring

/-- Along a curve with f' = x, R' = -2r and R = F(f + h), the component
of the comparison field equals the radial Ricci eigenvalue B times h'. -/
theorem phase_component {R F f h : ℝ → ℝ} {x r B w : ℝ}
    (hf : HasDerivAt f x 0) (hh : HasDerivAt h w 0)
    (hR : HasDerivAt R (-2 * r) 0) (hF : HasDerivAt F (-2 * B) (f 0 + h 0))
    (matchR : R =ᶠ[𝓝 0] fun t => F (f t + h t)) :
    r - B * x = B * w := by
  have hd := hR.unique ((hF.comp 0 (hf.fun_add hh)).congr_of_eventuallyEq matchR)
  linear_combination -hd / 2

/-- Differentiate the comparison field along normal geodesics. At parameter zero
the frame is orthonormal and parallel along each geodesic. The first index
selects a geodesic. The inputs are the soliton and contracted Bianchi identities. -/
theorem divergence_in_frame {n : ℕ} (P X : Fin n → Fin n → ℝ → ℝ)
    (R : Fin n → ℝ → ℝ) (B : ℝ → ℝ) (x : Fin n → ℝ)
    (T d : Fin n → Fin n → ℝ) (y b : ℝ)
    (hP : ∀ i j, HasDerivAt (P i j) (d i j) 0) (hT : ∀ i j, P i j 0 = T i j)
    (hX : ∀ i j, HasDerivAt (X i j) (T i j) 0) (hx : ∀ i j, X i j 0 = x j)
    (hr : ∀ i, R i 0 = y) (hB : HasDerivAt B b y)
    (hg : ∀ i, HasDerivAt (R i) (-2 * ∑ j, T i j * x j) 0)
    (hbi : ∀ j, ∑ i, d i j = -(∑ i, T j i * x i)) (ht : ∑ i, T i i = y) :
    let V := fun i t => (∑ j, P i j t * X i j t) - B (R i t) * X i i t
    ∑ i, deriv (V i) 0 = (∑ i, ∑ j, T i j ^ 2) - B y * y +
      (2 * b - 1) * ∑ i, ∑ j, T i j * x i * x j := by
  intro V
  have row (i : Fin n) : deriv (V i) 0 =
      (∑ j, d i j * x j) + (∑ j, T i j ^ 2) +
      2 * b * (∑ j, T i j * x i * x j) - B y * T i i := by
    have hp := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j t => P i j t * X i j t)
      (A' := fun j => d i j * X i j 0 + P i j 0 * T i j)
      (fun j _ => (hP i j).mul (hX i j))
    have hb := (hB.comp_of_eq 0 (hg i) (hr i).symm).mul (hX i i)
    have hd := (hp.sub hb).deriv
    dsimp [V]
    rw [show deriv (fun t => (∑ j, P i j t * X i j t) - B (R i t) * X i i t) 0 = _
      from hd]
    simp only [Function.comp_apply, hT, hx, hr, Finset.sum_add_distrib, sq]
    simp_rw [show ∀ j, T i j * x i * x j = T i j * x j * x i from fun j => by ring]
    rw [← Finset.sum_mul]
    ring
  have contraction : (∑ i, ∑ j, d i j * x j) = -(∑ i, ∑ j, T i j * x i * x j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hbi, neg_mul, Finset.sum_mul]
    rw [Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [row]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    contraction, ← Finset.mul_sum, ← Finset.mul_sum, ht]
  ring

/-- The differential square identity in a parallel orthonormal frame at a point.
The reference tensor has the same trace. Its scalar balance is the Bryant
profile equation at that trace. The gradient x is allowed to vanish. -/
theorem phase_divergence_in_frame {n : ℕ} (P X : Fin n → Fin n → ℝ → ℝ)
    (R : Fin n → ℝ → ℝ) (B : ℝ → ℝ) (x : Fin n → ℝ)
    (T d : Fin n → Fin n → ℝ) (y b : ℝ)
    (hP : ∀ i j, HasDerivAt (P i j) (d i j) 0) (hT : ∀ i j, P i j 0 = T i j)
    (hX : ∀ i j, HasDerivAt (X i j) (T i j) 0) (hx : ∀ i j, X i j 0 = x j)
    (hr : ∀ i, R i 0 = y) (hB : HasDerivAt B b y)
    (hg : ∀ i, HasDerivAt (R i) (-2 * ∑ j, T i j * x j) 0)
    (hbi : ∀ j, ∑ i, d i j = -(∑ i, T j i * x i)) (ht : ∑ i, T i i = y)
    (S : Fin n → Fin n → ℝ) (a k : ℝ)
    (hs : ∀ i j, S i j = (if i = j then a else 0) + k * x i * x j)
    (htrace : ∑ i, S i i = y) (hrad : ∀ i, ∑ j, S i j * x j = B y * x i)
    (model : (∑ i, ∑ j, S i j ^ 2) - B y * y +
      (2 * b - 1) * (∑ i, ∑ j, S i j * x i * x j) = 0) :
    let V := fun i t => (∑ j, P i j t * X i j t) - B (R i t) * X i i t
    (∑ i, deriv (V i) 0) + (1 - 2 * k - 2 * b) * (∑ i, V i 0 * x i) =
      ∑ i, ∑ j, (T i j - S i j) ^ 2 := by
  intro V
  let D := fun i j => T i j - S i j
  have hD : ∑ i, D i i = 0 := by
    simp only [D, Finset.sum_sub_distrib, ht, htrace, sub_self]
  have hv : (∑ i, V i 0 * x i) = ∑ i, ∑ j, D i j * x i * x j := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [V, hT, hx, hr, ← hrad]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [D]
    ring
  have diff : (∑ i, ∑ j, D i j * x i * x j) =
      (∑ i, ∑ j, T i j * x i * x j) - (∑ i, ∑ j, S i j * x i * x j) := by
    simp only [D, sub_mul, Finset.sum_sub_distrib]
  have hsquare := divergence_square x D a k b hD
  dsimp only at hsquare
  simp only [← hs, D, sub_add_cancel] at hsquare
  have hd := divergence_in_frame P X R B x T d y b hP hT hX hx hr hB hg hbi ht
  rw [hv, hd, ← hsquare]
  change _ = (∑ i, ∑ j, (T i j ^ 2 - S i j ^ 2)) +
    (2 * b - 1) * (∑ i, ∑ j, D i j * x i * x j) +
    (1 - 2 * k - 2 * b) * (∑ i, ∑ j, D i j * x i * x j)
  simp only [diff, Finset.sum_sub_distrib]
  linear_combination model

/-- The same factor rescales a tangent vector with radial component a
and angular speed q. In distance coordinates the radial derivative is ρ / b. -/
theorem flatten_norm (b ρ a q : ℝ) (hb : 0 < b) :
    (ρ / b * a) ^ 2 + ρ ^ 2 * q ^ 2 = (ρ / b) ^ 2 * (a ^ 2 + b ^ 2 * q ^ 2) := by
  field_simp

/-- A first-order equation with positive forcing and nonnegative damping
gives strict positivity after the initial zero. The coefficients need not
extend to zero. In the conformal comparison the damping is F / (1 - F). -/
theorem profile_coefficient_pos {J p u : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn J (Set.Icc 0 t)) (hz : J 0 = 0)
    (hp : ∀ x ∈ Set.Ioc 0 t, 0 ≤ p x) (hu : ∀ x ∈ Set.Ioc 0 t, 0 < u x)
    (he : ∀ x ∈ Set.Ioc 0 t, HasDerivAt J (u x - p x * J x) x) :
    0 < J t := by
  by_contra! h
  obtain ⟨z, zmem, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht.le) hc
  have ex : ∃ x ∈ Set.Ioc 0 t, IsMinOn J (Set.Icc 0 t) x := by
    rcases zmem.1.eq_or_lt with heq | hpos
    · refine ⟨t, ⟨ht, le_rfl⟩, fun y hy => ?_⟩
      exact (h.trans (by rw [← heq, hz])).trans (hmin hy)
    · exact ⟨z, ⟨hpos, zmem.2⟩, hmin⟩
  obtain ⟨x, hx, hm⟩ := ex
  have hj : J x ≤ 0 := (hm (show t ∈ Set.Icc 0 t from ⟨ht.le, le_rfl⟩)).trans h
  have hpos := sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (hp x hx) hj).trans_lt (hu x hx))
  have hs := (hasDerivAt_iff_tendsto_slope.mp (he x hx)).mono_left (nhdsLT_le_nhdsNE x)
  obtain ⟨y, hy, hslope⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.1)).and
    (hs.eventually (lt_mem_nhds hpos))).exists
  rw [slope_def_field] at hslope
  have hxy : J x ≤ J y := hm (show y ∈ Set.Icc 0 t from ⟨hy.1.le, hy.2.le.trans hx.2⟩)
  exact hslope.not_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy)
    (sub_nonpos.mpr hy.2.le))

/-- The dimension enters the cancellation only through the coefficient A
of the Laplacian in the conformal scalar curvature formula. -/
theorem conformal_factor_of_model (A R F J d : ℝ) (model : A * (1 - F) * d = F * J) :
    (1 - F) * (R * J - A * (1 - R) * d) = J * (R - F) := by
  linear_combination (R - 1) * model

/-- Cancellation of the second derivative in the two scalar curvature laws.
J denotes u - 6u' and d denotes u''. -/
theorem conformal_factor (R F J d : ℝ) (model : 6 * (1 - F) * d = F * J) :
    (1 - F) * (R * J - 6 * (1 - R) * d) = J * (R - F) := by
  exact conformal_factor_of_model 6 R F J d model

/-- The mass flux on a Euclidean coordinate sphere for v² δ.
Here dv is the radial derivative of v = 1 - ε (r⁻² + r⁻³). -/
theorem radial_flux (ε r : ℝ) (hr : 0 < r) :
    let v := 1 - ε * (1 / r ^ 2 + 1 / r ^ 3)
    let dv := ε * (2 / r ^ 3 + 3 / r ^ 4)
    (-(r ^ 3)) * v * dv = -ε * v * (2 + 3 / r) := by
  dsimp
  field_simp

/-- In reciprocal radius x the mass flux extends continuously to x = 0.
The cubic correction does not change the limiting mass. -/
theorem flux_limit (ε : ℝ) :
    Tendsto (fun x : ℝ => -ε * (1 - ε * (x ^ 2 + x ^ 3)) * (2 + 3 * x))
      (𝓝 0) (𝓝 (-2 * ε)) := by
  have hc : Continuous (fun x : ℝ => -ε * (1 - ε * (x ^ 2 + x ^ 3)) * (2 + 3 * x)) := by
    fun_prop
  simpa [mul_comm] using hc.tendsto 0

end RicciFlow.Geometry.BryantComparison
