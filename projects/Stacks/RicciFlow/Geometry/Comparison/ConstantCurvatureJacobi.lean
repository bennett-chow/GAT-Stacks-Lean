/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ModelSturm
import RicciFlow.Geometry.Comparison.JacobiIVP

/-! # Jacobi fields and conjugate times in constant curvature

Source: Differential Geometry Stacks Project (ricciflow.org), page
`threetheorems/riemannian-geometry/foundations/conjugate/` (conjugate points along geodesics),
using the Jacobi equation of `foundations/jacobi/` and the model functions of
`foundations/model-spaces/`.

Along a unit-speed geodesic in a space of constant sectional curvature `k`, after a parallel
orthonormal frame identifies the normal spaces with one fixed space `E`, the curvature operator
is `R(t) = k · id`. So a normal Jacobi field is a map `J : ℝ → E` with `J'' = -k J`. Let
`S_k` be the model function: the solution of `S'' + k S = 0`, `S(0) = 0`, `S'(0) = 1`, that is
`sin(√k t)/√k`, `t` or `sinh(√(-k) t)/√(-k)` according as `k > 0`, `k = 0` or `k < 0`.

Main results, for a Banach space `E` (in particular a finite-dimensional inner product space):

* `mem_jacobiSolutionsVanishingAt_zero_iff`: the solutions of `J'' = -k J` with `J(0) = 0` are
  exactly the maps `J(t) = S_k(t) J'(0)`.
* `S_eq_zero_iff`: for `k > 0` and `t > 0`, `S_k(t) = 0` exactly when `t = m π/√k` for a
  positive integer `m`.
* `apply_eq_zero_iff_of_pos`: hence, for `k > 0`, a nonzero such `J` vanishes at a time `t > 0`
  exactly when `t = m π/√k` with `m ≥ 1`. The first conjugate time is `π/√k`.
* `apply_ne_zero_of_nonpos`: for `k ≤ 0`, a nonzero such `J` never vanishes at `t > 0`: there
  are no conjugate times.
* `vanishingAt_conjugate`: for `k > 0` every solution with `J(0) = 0` also vanishes at
  `m π/√k`, so the space of solutions vanishing at both times has dimension `dim E`. When `E`
  is the normal space of a geodesic in an `n`-manifold, this is the multiplicity `n - 1` of the
  conjugate point `γ(π/√k)` on the round sphere of curvature `k`.

Method. `t ↦ S_k(t) v` solves the equation, with value `0` and derivative `v` at `0`, because
`S_k' = C_k` and `C_k' = -k S_k`. Uniqueness for the Jacobi equation (`eq_of_mem_jacobiSolutions`)
then gives `J = S_k · J'(0)`. For `k > 0`, `S_k(t) = sin(√k t)/√k` vanishes exactly when
`√k t ∈ π ℤ`. For `k ≤ 0`, `S_k(t) > 0` for `t > 0` (`S_pos`).

A comparison: the bound `κ (b - a)² < (π/2)²` excludes conjugate times only on `(0, π/(2√κ))`,
half of the exact first conjugate time `π/√κ` found here.
-/

open RicciFlow.Analysis.ModelSturm RicciFlow.Geometry.Comparison.JacobiIVP

namespace RicciFlow.Geometry.Comparison.ConstantCurvatureJacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The model Jacobi field.** For a vector `v ∈ E`, the map `t ↦ S_k(t) v` solves
`J'' = -k J`, and its derivative is `t ↦ C_k(t) v`. In first-order form, `z = (S_k v, C_k v)`
satisfies `z' = (C_k v, -k S_k v)` by `S_k' = C_k` and `C_k' = -k S_k`. -/
theorem smul_mem_jacobiSolutions (k : ℝ) (v : E) :
    (fun t => S k t • v) ∈ jacobiSolutions (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) ∧
      deriv (fun t => S k t • v) = fun t => C k t • v := by
  have hz : ∀ t, HasDerivAt (fun t => (S k t • v, C k t • v))
      (jacobiSystem (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) t (S k t • v, C k t • v)) t := by
    intro t
    rw [jacobiSystem_apply]
    convert ((hasDerivAt_S k t).smul_const v).prodMk ((hasDerivAt_C k t).smul_const v) using 1
    simp [smul_smul, mul_comm]
  exact mem_jacobiSolutions_of_hasDerivAt continuous_const hz

/-- **Jacobi fields vanishing at `0` in constant curvature.** Let `R(t) = k · id`, so the Jacobi
equation is `J'' = -k J`. A map `J : ℝ → E` is a solution with `J(0) = 0` exactly when
`J(t) = S_k(t) J'(0)` for all `t`. The model field `S_k · J'(0)` has the same value `0` and
the same derivative `C_k(0) J'(0) = J'(0)` at `0`, so uniqueness for the Jacobi equation gives
the forward direction. Completeness of `E` is used only through that uniqueness. -/
theorem mem_jacobiSolutionsVanishingAt_zero_iff [CompleteSpace E] (k : ℝ) (J : ℝ → E) :
    J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) 0 ↔
      J = fun t => S k t • deriv J 0 := by
  rw [mem_jacobiSolutionsVanishingAt]
  constructor
  · rintro ⟨hJ, hJ0⟩
    obtain ⟨hK, hKd⟩ := smul_mem_jacobiSolutions k (deriv J 0)
    refine eq_of_mem_jacobiSolutions continuous_const (t₀ := 0) hJ hK ?_ ?_
    · simp [hJ0, S_zero]
    · simp [hKd, C_zero]
  · intro h
    rw [h]
    exact ⟨(smul_mem_jacobiSolutions k _).1, by simp [S_zero]⟩

/-- **Zeros of `S_k` for `k > 0`.** If `k > 0` and `t > 0`, then `S_k(t) = sin(√k t)/√k`
vanishes exactly when `t = m π/√k` for a positive integer `m`. Positivity of `t` is what
forces `m ≥ 1`; at `t = 0` the value `m = 0` would also occur. -/
theorem S_eq_zero_iff {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    S k t = 0 ↔ ∃ m : ℕ, 0 < m ∧ t = m * Real.pi / Real.sqrt k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  rw [S_of_pos hk, div_eq_zero_iff, or_iff_left hs.ne', Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hn0 : (0 : ℝ) < n := by
      have : 0 < (n : ℝ) * Real.pi := by rw [hn]; positivity
      exact pos_of_mul_pos_left this Real.pi_pos.le
    have hn0' : 0 < n := by exact_mod_cast hn0
    refine ⟨n.toNat, by omega, ?_⟩
    have hc : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn0'.le
    rw [hc, hn]
    field_simp
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, by push_cast; field_simp⟩

/-- **Conjugate times for `k > 0`.** Let `k > 0` and let `J` be a nonzero solution of
`J'' = -k J` with `J(0) = 0`. For `t > 0`, `J(t) = 0` exactly when `t = m π/√k` with
`m ≥ 1`. Indeed `J = S_k · J'(0)` with `J'(0) ≠ 0` (as `J ≠ 0`), so `J(t) = 0` exactly when
`S_k(t) = 0`. In particular the first conjugate time is `π/√k`. -/
theorem apply_eq_zero_iff_of_pos [CompleteSpace E] {k : ℝ} (hk : 0 < k) {J : ℝ → E}
    (hJ : J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) 0)
    (hJ0 : J ≠ 0) {t : ℝ} (ht : 0 < t) :
    J t = 0 ↔ ∃ m : ℕ, 0 < m ∧ t = m * Real.pi / Real.sqrt k := by
  have h := (mem_jacobiSolutionsVanishingAt_zero_iff k J).1 hJ
  have hv : deriv J 0 ≠ 0 := by
    intro hv
    apply hJ0
    rw [h, hv]
    funext t
    simp
  rw [← S_eq_zero_iff hk ht, h, smul_eq_zero, or_iff_left hv]

/-- **No conjugate times for `k ≤ 0`.** Let `k ≤ 0` and let `J` be a nonzero solution of
`J'' = -k J` with `J(0) = 0`. Then `J(t) ≠ 0` for every `t > 0`. Indeed `J = S_k · J'(0)` with
`J'(0) ≠ 0`, and `S_k(t) > 0` for `t > 0` when `k ≤ 0` (it is `t` or a positive multiple of
`sinh(√(-k) t)`). -/
theorem apply_ne_zero_of_nonpos [CompleteSpace E] {k : ℝ} (hk : k ≤ 0) {J : ℝ → E}
    (hJ : J ∈ jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) 0)
    (hJ0 : J ≠ 0) {t : ℝ} (ht : 0 < t) : J t ≠ 0 := by
  have h := (mem_jacobiSolutionsVanishingAt_zero_iff k J).1 hJ
  have hv : deriv J 0 ≠ 0 := by
    intro hv
    apply hJ0
    rw [h, hv]
    funext t
    simp
  have hS : 0 < S k t := S_pos k t ht fun hk' => absurd hk' (not_lt.2 hk)
  rw [h]
  exact smul_ne_zero hS.ne' hv

/-- **Multiplicity of the conjugate times for `k > 0`.** Let `k > 0` and `m ∈ ℕ`. Every
solution of `J'' = -k J` with `J(0) = 0` also vanishes at `t_m = m π/√k`, since
`S_k(t_m) = sin(m π)/√k = 0`. Hence the solutions vanishing at both `0` and `t_m` are all
solutions vanishing at `0`, a space of dimension `dim E` (`finrank_jacobiSolutionsVanishingAt`).
On the round sphere of curvature `k` and dimension `n`, with `E` the normal space of dimension
`n - 1`, this says the conjugate point at distance `π/√k` has multiplicity `n - 1`. -/
theorem vanishingAt_conjugate [CompleteSpace E] {k : ℝ} (hk : 0 < k) (m : ℕ) :
    jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) 0 ≤
        jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E)
          (m * Real.pi / Real.sqrt k) ∧
      Module.finrank ℝ
          ↥(jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) 0 ⊓
            jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E)
              (m * Real.pi / Real.sqrt k)) =
        Module.finrank ℝ E := by
  have hle : jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E) 0 ≤
      jacobiSolutionsVanishingAt (fun _ : ℝ => k • ContinuousLinearMap.id ℝ E)
        (m * Real.pi / Real.sqrt k) := by
    intro J hJ
    have h := (mem_jacobiSolutionsVanishingAt_zero_iff k J).1 hJ
    refine mem_jacobiSolutionsVanishingAt.2 ⟨(mem_jacobiSolutionsVanishingAt.1 hJ).1, ?_⟩
    have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
    have hS : S k (m * Real.pi / Real.sqrt k) = 0 := by
      rw [S_of_pos hk]
      have : Real.sqrt k * (m * Real.pi / Real.sqrt k) = m * Real.pi := by field_simp
      simp only [this, Real.sin_nat_mul_pi, zero_div]
    rw [h]
    simp [hS]
  refine ⟨hle, ?_⟩
  rw [inf_eq_left.2 hle]
  exact finrank_jacobiSolutionsVanishingAt continuous_const 0

end RicciFlow.Geometry.Comparison.ConstantCurvatureJacobi
