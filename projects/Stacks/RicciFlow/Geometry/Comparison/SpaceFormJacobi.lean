/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Comparison.ConstantCurvatureJacobi
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Jacobi fields in a space form: tangential and normal parts

Source: Differential Geometry Stacks Project (ricciflow.org), page
`threetheorems/riemannian-geometry/foundations/conjugate/` (conjugate points along geodesics),
with the Jacobi equation of `foundations/jacobi/` and the model functions of
`foundations/model-spaces/`.

Let `γ` be a unit-speed geodesic in a Riemannian manifold of constant sectional curvature `k`,
with curvature tensor `R(x, y)z = k (⟨y, z⟩ x - ⟨x, z⟩ y)`. A parallel orthonormal frame along
`γ` identifies every tangent space `T_{γ(t)} M` with one fixed inner product space `V`, and the
velocity `γ'` with one fixed unit vector `T ∈ V`. The Jacobi equation `J'' + R(J, γ') γ' = 0`
becomes `J'' = -R_T J`, where the **Jacobi operator** is
`R_T X = R(X, T) T = k (X - ⟨X, T⟩ T)`.
So `R_T` is `0` on the line `ℝ T` and `k · id` on the orthogonal complement `T^⊥`; it is
*not* `k · id` on all of `V`.

Let `S_k` be the model function: the solution of `S'' + k S = 0`, `S(0) = 0`, `S'(0) = 1`,
that is `sin(√k t)/√k`, `t` or `sinh(√(-k) t)/√(-k)` according as `k > 0`, `k = 0`, `k < 0`.

Main results, for a Jacobi field `J` with `J(0) = 0`, `w = J'(0)` and `a = ⟨w, T⟩`:

* `mem_jacobiSolutionsVanishingAt_zero_iff`: `J(t) = t a T + S_k(t) (w - a T)`. The tangential
  part grows linearly and the normal part follows the model function.
* `apply_eq_zero_iff_of_pos`: for `k > 0`, a nonzero such `J` vanishes at `t > 0` exactly when
  `a = 0` and `t = m π/√k` with `m ≥ 1`.
* `apply_ne_zero_of_nonpos`: for `k ≤ 0`, a nonzero such `J` never vanishes at `t > 0`.
* `finrank_conjugate`: for `k > 0` and `m ≥ 1`, the Jacobi fields vanishing at `0` and at
  `m π/√k` form a space of dimension `dim V - 1`. When `V` is the tangent space of the round
  `n`-sphere of curvature `k`, the conjugate point at arclength parameter `m π/√k` along the
  unit-speed geodesic has multiplicity `n - 1`: the tangential field `t ↦ t T` vanishes at `0`
  and nowhere else. (It is a parameter, not a distance: the geodesic returns to its start at
  `2π/√k`. A genuine conjugate point needs `n ≥ 2`. Identifying the geometric Jacobi equation
  with this one in a parallel frame is a geometric step not formalized here.)

Method. The field `F(t) = t a T + S_k(t) u`, with `u = w - a T ⟂ T`, solves the first-order
system `(F, F')' = (F', -R_T F)`: `⟨F(t), T⟩ = t a`, so `R_T F(t) = k S_k(t) u`, while
`F'' = S_k'' u = -k S_k u`. It has `F(0) = 0` and `F'(0) = a T + u = w`, so uniqueness for the
Jacobi equation (`eq_of_mem_jacobiSolutions`) gives `J = F`. The zeros follow by taking the
inner product of `J(t)` with `T`, which is `t a`, and then the zeros of `S_k`.
-/

open RicciFlow.Analysis.ModelSturm RicciFlow.Geometry.Comparison.JacobiIVP
open RicciFlow.Geometry.Comparison.ConstantCurvatureJacobi
open scoped InnerProductSpace

namespace RicciFlow.Geometry.Comparison.SpaceFormJacobi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The Jacobi operator of a space form.** For curvature `k` and a direction `T`,
`R_T X = k (X - ⟨X, T⟩ T)`. With the curvature tensor `R(x, y)z = k (⟨y, z⟩ x - ⟨x, z⟩ y)` of
constant sectional curvature `k`, this is `R(X, T) T` when `‖T‖ = 1`; the Jacobi equation along
a geodesic with unit velocity `T` is `J'' = -R_T J`. -/
noncomputable def jacobiOperator (k : ℝ) (T : V) : V →L[ℝ] V :=
  k • (ContinuousLinearMap.id ℝ V - (innerSL ℝ T).smulRight T)

/-- `R_T X = k (X - ⟨X, T⟩ T)`. -/
@[simp]
theorem jacobiOperator_apply (k : ℝ) (T X : V) :
    jacobiOperator k T X = k • (X - ⟪X, T⟫_ℝ • T) := by
  simp [jacobiOperator, real_inner_comm]

/-- **The model field.** Let `‖T‖ = 1`, `w ∈ V`, `a = ⟨w, T⟩` and `u = w - a T`. Then
`F(t) = t a T + S_k(t) u` solves `F'' = -R_T F` and has `F'(0) = w`. The unit length of `T`
gives `⟨u, T⟩ = 0` and `⟨F(t), T⟩ = t a`, so `R_T F(t) = k S_k(t) u`. -/
theorem model_mem_jacobiSolutions (k : ℝ) {T : V} (hT : ‖T‖ = 1) (w : V) :
    (fun t => (t * ⟪w, T⟫_ℝ) • T + S k t • (w - ⟪w, T⟫_ℝ • T)) ∈
        jacobiSolutions (fun _ : ℝ => jacobiOperator k T) ∧
      deriv (fun t => (t * ⟪w, T⟫_ℝ) • T + S k t • (w - ⟪w, T⟫_ℝ • T)) 0 = w := by
  set a := ⟪w, T⟫_ℝ
  set u := w - a • T
  have hTT : ⟪T, T⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have hu : ⟪u, T⟫_ℝ = 0 := by simp [u, a, inner_sub_left, inner_smul_left, hT]
  have hz : ∀ t, HasDerivAt (fun t => ((t * a) • T + S k t • u, a • T + C k t • u))
      (jacobiSystem (fun _ : ℝ => jacobiOperator k T) t
        ((t * a) • T + S k t • u, a • T + C k t • u)) t := by
    intro t
    rw [jacobiSystem_apply]
    have h1 : HasDerivAt (fun t => (t * a) • T + S k t • u) (a • T + C k t • u) t :=
      ((hasDerivAt_mul_const a).smul_const T).add ((hasDerivAt_S k t).smul_const u)
    have h2 : HasDerivAt (fun t => a • T + C k t • u) (-(k * S k t) • u) t := by
      simpa using ((hasDerivAt_C k t).smul_const u).const_add (a • T)
    convert h1.prodMk h2 using 1
    simp only [jacobiOperator_apply, inner_add_left, inner_smul_left, hu, hTT, Prod.mk.injEq]
    refine ⟨trivial, ?_⟩
    simp only [RCLike.conj_to_real, mul_one, mul_zero, add_zero, add_sub_cancel_left]
    rw [smul_smul, neg_smul]
  obtain ⟨hm, hd⟩ := mem_jacobiSolutions_of_hasDerivAt continuous_const hz
  refine ⟨hm, ?_⟩
  rw [hd]
  simp [C_zero, u]

/-- **Jacobi fields vanishing at `0` in a space form.** Let `‖T‖ = 1`. A map `J : ℝ → V` solves
`J'' = -R_T J` with `J(0) = 0` exactly when, with `w = J'(0)` and `a = ⟨w, T⟩`,
`J(t) = t a T + S_k(t) (w - a T)` for all `t`. The tangential part `t a T` is a Jacobi field
because `R_T T = 0` (this uses `‖T‖ = 1`); the normal part is a model field because
`R_T = k · id` on `T^⊥`. Uniqueness for the Jacobi equation (with `V` complete) gives the
forward direction. -/
theorem mem_jacobiSolutionsVanishingAt_zero_iff [CompleteSpace V] (k : ℝ) {T : V}
    (hT : ‖T‖ = 1) (J : ℝ → V) :
    J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) 0 ↔
      ∀ t, J t = (t * ⟪deriv J 0, T⟫_ℝ) • T + S k t • (deriv J 0 - ⟪deriv J 0, T⟫_ℝ • T) := by
  obtain ⟨hm, hd⟩ := model_mem_jacobiSolutions k hT (deriv J 0)
  rw [mem_jacobiSolutionsVanishingAt]
  constructor
  · rintro ⟨hJ, hJ0⟩
    have := eq_of_mem_jacobiSolutions continuous_const (t₀ := 0) hJ hm
      (by simp [hJ0, S_zero]) hd.symm
    exact fun t => congrFun this t
  · intro h
    have hJ : J = _ := funext h
    rw [hJ]
    exact ⟨hm, by simp [S_zero]⟩

/-- **Zeros split into tangential and normal parts.** Let `‖T‖ = 1`, `J` a Jacobi field for
`R_T` with `J(0) = 0`, and `t ≠ 0`. Then `J(t) = 0` exactly when `⟨J'(0), T⟩ = 0` and
`S_k(t) J'(0) = 0`. The inner product `⟨J(t), T⟩ = t ⟨J'(0), T⟩` must vanish, and `t ≠ 0`
forces the tangential coefficient to be `0`. -/
theorem apply_eq_zero_iff [CompleteSpace V] (k : ℝ) {T : V} (hT : ‖T‖ = 1) {J : ℝ → V}
    (hJ : J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) 0) {t : ℝ}
    (ht : t ≠ 0) :
    J t = 0 ↔ ⟪deriv J 0, T⟫_ℝ = 0 ∧ S k t • deriv J 0 = 0 := by
  have hTT : ⟪T, T⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  rw [(mem_jacobiSolutionsVanishingAt_zero_iff k hT J).1 hJ t]
  constructor
  · intro h0
    have hi := congrArg (fun x => ⟪x, T⟫_ℝ) h0
    simp only [inner_add_left, inner_smul_left, inner_sub_left, hTT, inner_zero_left,
      RCLike.conj_to_real] at hi
    have ha : ⟪deriv J 0, T⟫_ℝ = 0 := by
      have : t * ⟪deriv J 0, T⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left ht
    refine ⟨ha, ?_⟩
    simpa [ha] using h0
  · rintro ⟨ha, hS⟩
    simpa [ha] using hS

/-- A nonzero Jacobi field `J` for `R_T` with `J(0) = 0` has `J'(0) ≠ 0`: by the solution
formula, `J'(0) = 0` would give `J = 0`. -/
theorem deriv_ne_zero [CompleteSpace V] (k : ℝ) {T : V} (hT : ‖T‖ = 1) {J : ℝ → V}
    (hJ : J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) 0)
    (hJ0 : J ≠ 0) : deriv J 0 ≠ 0 := by
  intro hw
  apply hJ0
  funext t
  rw [(mem_jacobiSolutionsVanishingAt_zero_iff k hT J).1 hJ t, hw]
  simp

/-- **Conjugate times in positive curvature.** Let `k > 0`, `‖T‖ = 1` and `J ≠ 0` a Jacobi
field for `R_T` with `J(0) = 0`. For `t > 0`, `J(t) = 0` exactly when `J'(0) ⟂ T` and
`t = m π/√k` for some `m ≥ 1`. A field with a tangential component never vanishes again; a
normal field vanishes exactly at the zeros of `S_k(t) = sin(√k t)/√k`. -/
theorem apply_eq_zero_iff_of_pos [CompleteSpace V] {k : ℝ} (hk : 0 < k) {T : V}
    (hT : ‖T‖ = 1) {J : ℝ → V}
    (hJ : J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) 0)
    (hJ0 : J ≠ 0) {t : ℝ} (ht : 0 < t) :
    J t = 0 ↔ ⟪deriv J 0, T⟫_ℝ = 0 ∧ ∃ m : ℕ, 0 < m ∧ t = m * Real.pi / Real.sqrt k := by
  rw [apply_eq_zero_iff k hT hJ ht.ne', smul_eq_zero,
    or_iff_left (deriv_ne_zero k hT hJ hJ0), S_eq_zero_iff hk ht]

/-- **No conjugate times in nonpositive curvature.** Let `k ≤ 0`, `‖T‖ = 1` and `J ≠ 0` a
Jacobi field for `R_T` with `J(0) = 0`. Then `J(t) ≠ 0` for all `t > 0`, because
`S_k(t) > 0` for `t > 0` when `k ≤ 0` and `J'(0) ≠ 0`. -/
theorem apply_ne_zero_of_nonpos [CompleteSpace V] {k : ℝ} (hk : k ≤ 0) {T : V}
    (hT : ‖T‖ = 1) {J : ℝ → V}
    (hJ : J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) 0)
    (hJ0 : J ≠ 0) {t : ℝ} (ht : 0 < t) : J t ≠ 0 := by
  rw [Ne, apply_eq_zero_iff k hT hJ ht.ne', smul_eq_zero,
    or_iff_left (deriv_ne_zero k hT hJ hJ0)]
  have hS : 0 < S k t := S_pos k t ht fun hk' => absurd hk' (not_lt.2 hk)
  exact fun h => hS.ne' h.2

/-- **Multiplicity of the conjugate times: `dim V - 1`.** Let `V` be finite-dimensional,
`k > 0`, `‖T‖ = 1` and `m ≥ 1`. The Jacobi fields for `R_T` vanishing at `0` and at
`t_m = m π/√k` form a space of dimension `dim V - 1`. It is the image of `T^⊥` under the
injective linear map `w ↦ (t ↦ S_k(t) w)`: at `t_m` the normal part vanishes since
`S_k(t_m) = 0`, and the tangential part `t_m ⟨J'(0), T⟩ T` vanishes only if `J'(0) ⟂ T`
(here `m ≥ 1` gives `t_m ≠ 0`). On the round `n`-sphere this is the multiplicity `n - 1` of
the conjugate point at arclength parameter `t_m` along a unit-speed geodesic. -/
theorem finrank_conjugate [FiniteDimensional ℝ V] {k : ℝ} (hk : 0 < k) {T : V}
    (hT : ‖T‖ = 1) {m : ℕ} (hm : 0 < m) :
    Module.finrank ℝ
        ↥(jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) 0 ⊓
          jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T)
            (m * Real.pi / Real.sqrt k)) =
      Module.finrank ℝ V - 1 := by
  set tm : ℝ := m * Real.pi / Real.sqrt k
  have htm0 : 0 < tm := by positivity
  have hStm : S k tm = 0 := (S_eq_zero_iff hk htm0).2 ⟨m, hm, rfl⟩
  have hT0 : T ≠ 0 := by rintro rfl; simp at hT
  let Φ : (ℝ ∙ T)ᗮ →ₗ[ℝ] (ℝ → V) :=
    LinearMap.pi fun t => S k t • (ℝ ∙ T)ᗮ.subtype
  have hΦ : ∀ w, Φ w = fun t => S k t • (w : V) := fun w => rfl
  have hinj : Function.Injective Φ := by
    intro w₁ w₂ h
    rw [hΦ, hΦ] at h
    have h' := congrArg (fun f => deriv f 0) h
    simp only [(smul_mem_jacobiSolutions k (w₁ : V)).2,
      (smul_mem_jacobiSolutions k (w₂ : V)).2, C_zero, one_smul] at h'
    exact Subtype.ext h'
  have hrange : LinearMap.range Φ =
      jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) 0 ⊓
        jacobiSolutionsVanishingAt (fun _ : ℝ => jacobiOperator k T) tm := by
    ext J
    simp only [LinearMap.mem_range, Submodule.mem_inf]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : ⟪(w : V), T⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2
      obtain ⟨hm', -⟩ := model_mem_jacobiSolutions k hT (w : V)
      simp only [hw, mul_zero, zero_smul, zero_add, sub_zero] at hm'
      rw [hΦ]
      exact ⟨mem_jacobiSolutionsVanishingAt.2 ⟨hm', by simp [S_zero]⟩,
        mem_jacobiSolutionsVanishingAt.2 ⟨hm', by simp [hStm]⟩⟩
    · rintro ⟨h0, h1⟩
      have hJt := (apply_eq_zero_iff k hT h0 htm0.ne').1
        (mem_jacobiSolutionsVanishingAt.1 h1).2
      refine ⟨⟨deriv J 0, Submodule.mem_orthogonal_singleton_iff_inner_left.2 hJt.1⟩, ?_⟩
      rw [hΦ]
      funext t
      rw [(mem_jacobiSolutionsVanishingAt_zero_iff k hT J).1 h0 t]
      simp [hJt.1]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ T)
  rw [finrank_span_singleton hT0] at h1
  omega

end RicciFlow.Geometry.Comparison.SpaceFormJacobi
