/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Elementary inputs for minimizing boundary cones in `ℝ³`

Source: Differential Geometry Stacks Project, mean curvature flow, singularities, halfspace,
`cones.html` (sections `#saving`, `#angle`, `#geodesic`, `#link`).

The page shows that a minimizing boundary cone in `ℝ³` is flat. This file checks the
elementary steps of that argument.

* **Prism comparison.** Two rays from the origin of `ℝ²` at angle `β` meet the unit circle at
  `P₁ = (1, 0)` and `P₂ = (cos β, sin β)`. The chord has length `2 sin (β / 2)` and the triangle
  `0 P₁ P₂` has area `sin β / 2`. Replacing the two unit sides of the prism of length `L` by the
  chord saves the area `2 L (1 - sin (β / 2))` and costs the two triangular ends, area `sin β`.
  The net saving `2 L (1 - sin (β / 2)) - sin β` is positive exactly when
  `L > sin β / (2 (1 - sin (β / 2)))` if `0 < β < π`, and it is `0` for every `L` if `β = π`.
* **Sectors.** If finitely many (at least two) sector angles are each at least `π` and add up
  to `2π`, then there are exactly two sectors and each is a straight angle.
* **Great circle.** A curve with `γ' = T` and `T' = -γ` is `cos s • γ 0 + sin s • T 0`. If
  `γ 0` and `T 0` are orthonormal, it is a unit-speed great circle. A curve on the unit sphere
  has velocity orthogonal to position.
* **Two great circles meet.** Two `2`-dimensional subspaces of a `3`-dimensional inner product
  space share a unit vector.

That the area of the triangle `0 P₁ P₂` equals half the absolute determinant is the standard
formula; here only the determinant is computed (the measure statement is not proved here).
-/

namespace RicciFlow.MeanCurvatureFlow.ConeChordGreatCircle

open Real

/-- The net area saved by the prism comparison: the two unit sides of a prism of length `L`
have area `2 L`, the chord side has area `2 sin (β / 2) L`, and the two triangular ends have
total area `sin β`. The saving is `2 L (1 - sin (β / 2)) - sin β`. -/
noncomputable def prismSaving (L β : ℝ) : ℝ :=
  2 * L * (1 - Real.sin (β / 2)) - Real.sin β

/-- The chord between `P₁ = (1, 0)` and `P₂ = (cos β, sin β)` on the unit circle has length
`2 sin (β / 2)`. The hypothesis `0 ≤ β ≤ 2π` makes `sin (β / 2) ≥ 0`. -/
theorem dist_chord (β : ℝ) (h0 : 0 ≤ β) (h2 : β ≤ 2 * π) :
    dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[Real.cos β, Real.sin β] =
      2 * Real.sin (β / 2) := by
  have hs : 0 ≤ Real.sin (β / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    have h := Real.cos_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    linarith [Real.sin_sq_add_cos_sq (β / 2)]
  rw [← sq_eq_sq₀ dist_nonneg (by linarith), EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq β]

/-- The prism saving written from the geometry: `L` times the two unit sides, minus `L` times
the chord, minus the two triangular ends, each of area half the absolute determinant of
`P₁, P₂`. The hypothesis `0 ≤ β ≤ π` makes `sin β ≥ 0` and `sin (β / 2) ≥ 0`. -/
theorem prismSaving_eq (L β : ℝ) (h0 : 0 ≤ β) (hπ : β ≤ π) :
    prismSaving L β =
      L * (dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] +
          dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[Real.cos β, Real.sin β]) -
        L * dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[Real.cos β, Real.sin β] -
        2 * (|(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 *
                (!₂[Real.cos β, Real.sin β] : EuclideanSpace ℝ (Fin 2)) 1 -
              (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 *
                (!₂[Real.cos β, Real.sin β] : EuclideanSpace ℝ (Fin 2)) 0| / 2) := by
  have hs : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have h1 : dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have h2 : dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[Real.cos β, Real.sin β] = 1 := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hdet : |(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 *
        (!₂[Real.cos β, Real.sin β] : EuclideanSpace ℝ (Fin 2)) 1 -
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 1 *
        (!₂[Real.cos β, Real.sin β] : EuclideanSpace ℝ (Fin 2)) 0| = Real.sin β := by
    simp [abs_of_nonneg hs]
  rw [hdet, h1, h2, dist_chord β h0 (by linarith [Real.pi_pos])]
  unfold prismSaving
  ring

/-- For `0 < β < π` the prism comparison saves area exactly when the prism is longer than
`sin β / (2 (1 - sin (β / 2)))`. The hypotheses give `0 < β / 2 < π / 2`, hence
`sin (β / 2) < 1`, so the denominator is positive. -/
theorem prismSaving_pos_iff (L β : ℝ) (h0 : 0 < β) (hπ : β < π) :
    0 < prismSaving L β ↔ Real.sin β / (2 * (1 - Real.sin (β / 2))) < L := by
  have hs : Real.sin (β / 2) < 1 := by
    have hc : 0 < Real.cos (β / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    nlinarith [Real.sin_sq_add_cos_sq (β / 2), Real.sin_le_one (β / 2)]
  have hd : 0 < 2 * (1 - Real.sin (β / 2)) := by linarith
  rw [div_lt_iff₀ hd]
  unfold prismSaving
  constructor <;> intro h <;> linarith

/-- At a straight angle the chord is the diameter and the prism comparison saves nothing. -/
theorem prismSaving_pi (L : ℝ) : prismSaving L π = 0 := by
  simp [prismSaving]

/-- If finitely many sector angles, at least two, are each at least `π` and add up to `2π`,
then there are exactly two sectors and both are straight angles. The bound `π ≤ β i` gives
`card * π ≤ 2π`, hence `card ≤ 2`; equality in the sum then forces `β i = π`. -/
theorem sectors_straight {ι : Type*} [Fintype ι] (β : ι → ℝ) (hβ : ∀ i, π ≤ β i)
    (hsum : ∑ i, β i = 2 * π) (hcard : 2 ≤ Fintype.card ι) :
    Fintype.card ι = 2 ∧ ∀ i, β i = π := by
  have hle : (Fintype.card ι : ℝ) * π ≤ 2 * π := by
    rw [← hsum]
    have h := Finset.card_nsmul_le_sum (Finset.univ : Finset ι) β π (fun i _ => hβ i)
    simpa [nsmul_eq_mul] using h
  have hcard2 : Fintype.card ι = 2 := by
    have h2 : (Fintype.card ι : ℝ) ≤ 2 := le_of_mul_le_mul_right hle Real.pi_pos
    have h3 : Fintype.card ι ≤ 2 := by exact_mod_cast h2
    omega
  refine ⟨hcard2, ?_⟩
  have hz : ∑ i, (β i - π) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, hcard2, nsmul_eq_mul]
    push_cast
    ring
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hβ i))).mp hz
  intro i
  linarith [h i (Finset.mem_univ i)]

/-- Energy argument for `δ' = ε`, `ε' = -δ`: the energy `⟪δ, δ⟫ + ⟪ε, ε⟫` has derivative
`2 ⟪δ, ε⟫ - 2 ⟪ε, δ⟫ = 0`, so it keeps its initial value `0`, and then `δ s = 0`. -/
private lemma eq_zero_of_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ ε : ℝ → E) (hδ : ∀ t, HasDerivAt δ (ε t) t) (hε : ∀ t, HasDerivAt ε (-δ t) t)
    (h0 : δ 0 = 0) (h0' : ε 0 = 0) (s : ℝ) : δ s = 0 := by
  have hF : ∀ t, HasDerivAt (fun x => inner ℝ (δ x) (δ x) + inner ℝ (ε x) (ε x)) 0 t := by
    intro t
    have h := (HasDerivAt.inner ℝ (hδ t) (hδ t)).add (HasDerivAt.inner ℝ (hε t) (hε t))
    refine h.congr_deriv ?_
    rw [inner_neg_left, inner_neg_right]
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) s 0
  simp only [h0, h0', inner_zero_left, add_zero] at hc
  have h1 : 0 ≤ inner ℝ (δ s) (δ s) := real_inner_self_nonneg
  have h2 : 0 ≤ inner ℝ (ε s) (ε s) := real_inner_self_nonneg
  have h3 : inner ℝ (δ s) (δ s) = 0 := by linarith
  exact inner_self_eq_zero.mp h3

/-- A curve `γ` with velocity `T` and `T' = -γ` is `cos s • γ 0 + sin s • T 0`. The difference
`δ` from this solution and its derivative `δ'` have energy `‖δ‖² + ‖δ'‖²` with zero derivative,
and the energy vanishes at `s = 0`. -/
theorem eq_cos_smul_add_sin_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ T : ℝ → E) (hγ : ∀ s, HasDerivAt γ (T s) s) (hT : ∀ s, HasDerivAt T (-γ s) s)
    (s : ℝ) : γ s = Real.cos s • γ 0 + Real.sin s • T 0 := by
  have hδ : ∀ t, HasDerivAt (fun x => γ x - (Real.cos x • γ 0 + Real.sin x • T 0))
      (T t - (-Real.sin t • γ 0 + Real.cos t • T 0)) t := fun t =>
    (hγ t).sub (((Real.hasDerivAt_cos t).smul_const (γ 0)).add
      ((Real.hasDerivAt_sin t).smul_const (T 0)))
  have hε : ∀ t, HasDerivAt (fun x => T x - (-Real.sin x • γ 0 + Real.cos x • T 0))
      (-(γ t - (Real.cos t • γ 0 + Real.sin t • T 0))) t := fun t =>
    ((hT t).sub (((Real.hasDerivAt_sin t).neg.smul_const (γ 0)).add
      ((Real.hasDerivAt_cos t).smul_const (T 0)))).congr_deriv (by simp only [neg_smul]; abel)
  have h := eq_zero_of_energy _ _ hδ hε (by simp) (by simp) s
  exact sub_eq_zero.mp h

/-- If moreover `γ 0` and `T 0` are orthonormal, `γ` stays on the unit sphere and in the plane
spanned by `γ 0` and `T 0`: it is a great circle. Orthonormality is used for `‖γ s‖ = 1`. -/
theorem norm_eq_one_and_mem_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ T : ℝ → E) (hγ : ∀ s, HasDerivAt γ (T s) s) (hT : ∀ s, HasDerivAt T (-γ s) s)
    (h1 : ‖γ 0‖ = 1) (h2 : ‖T 0‖ = 1) (h3 : inner ℝ (γ 0) (T 0) = 0) (s : ℝ) :
    ‖γ s‖ = 1 ∧ γ s ∈ Submodule.span ℝ {γ 0, T 0} := by
  have ha : inner ℝ (γ 0) (γ 0) = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have hb : inner ℝ (T 0) (T 0) = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have hba : inner ℝ (T 0) (γ 0) = 0 := (real_inner_comm (γ 0) (T 0)).trans h3
  rw [eq_cos_smul_add_sin_smul γ T hγ hT s]
  refine ⟨?_, Submodule.mem_span_pair.mpr ⟨Real.cos s, Real.sin s, rfl⟩⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ha, hb, h3, hba]
  nlinarith [Real.sin_sq_add_cos_sq s]

/-- A differentiable curve on the unit sphere has velocity orthogonal to its position: the
derivative of `‖γ s‖² = 1` is `2 ⟪γ s, T s⟫ = 0`. -/
theorem inner_eq_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ T : ℝ → E) (hγ : ∀ s, HasDerivAt γ (T s) s)
    (hn : ∀ s, ‖γ s‖ = 1) (s : ℝ) : inner ℝ (γ s) (T s) = 0 := by
  have h := HasDerivAt.inner ℝ (hγ s) (hγ s)
  have hc : (fun t => inner ℝ (γ t) (γ t)) = fun _ => (1 : ℝ) := by
    funext t
    rw [real_inner_self_eq_norm_sq, hn t]
    norm_num
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const _ _)
  linarith [real_inner_comm (γ s) (T s)]

/-- Two great circles on the unit sphere of a `3`-dimensional inner product space meet: two
`2`-dimensional subspaces `P, Q` satisfy `dim (P ⊓ Q) ≥ 2 + 2 - 3 = 1`, so they share a unit
vector. The dimension `3` bounds `dim (P ⊔ Q)`. -/
theorem exists_unit_mem_inf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : Module.finrank ℝ E = 3) (P Q : Submodule ℝ E) (hP : Module.finrank ℝ P = 2)
    (hQ : Module.finrank ℝ Q = 2) : ∃ v ∈ P ⊓ Q, ‖v‖ = 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have hle := Submodule.finrank_le (P ⊔ Q)
  have hne : P ⊓ Q ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨(‖v‖⁻¹ : ℝ) • v, Submodule.smul_mem _ _ hv, norm_smul_inv_norm hv0⟩

end RicciFlow.MeanCurvatureFlow.ConeChordGreatCircle
