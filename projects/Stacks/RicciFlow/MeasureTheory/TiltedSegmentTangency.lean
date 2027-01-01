/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The tilted segment and the tests behind tangency

Source: `/geometric-measure-theory/tangency.html` (items `#tilted`, `#normal-probe`, `#proof`,
`#small` and `#linear`). The page shows that a locally normal `k`-current is tangent to a
`C¹` graph `μ_T`-almost everywhere on it. This file checks the explicit calculations of that
page. Not formalized here: currents, mass and boundary mass, the cutoff `χ`, the theorem
`#result`, `#smooth`, the comass bound and dominated convergence in `#small`, the vanishing of
`(dh ∧ γ)(τ)` in `#proof`, the spanning of the annihilator by the `dh_i` and the coefficient
reading in `#linear`, and all of `#integer` (`#weight`, `#recover`, `#slope`, `#vertical`).

## The tilted segment (`#tilted`, `#normal-probe`)

On the segment `-1 ≤ x ≤ 1` of the horizontal axis the page integrates a one-form against the
tilted vector `e₁ + q e₂`: `T_q(α) = ∫₋₁¹ α_{(x,0)}(e₁ + q e₂) dx`. Its boundary is tested on
`f_m(x, y) = χ(x, y) sin(m y)`. The cutoff `χ` equals one near the segment, so on the segment
`df_m = d(sin(m y))`. We use `sineProbe m (x, y) = sin(m y)` directly (this replacement is not
formalized).

* `hasFDerivAt_sineProbe`, `fderiv_sineProbe_tilted`: the derivative of `sin(m y)` at `(x, 0)`
  is `m dy`, so its value on `e₁ + q e₂` is `q m`.
* `integral_fderiv_sineProbe_tilted`: `∫₋₁¹ d(sin(m y))(e₁ + q e₂) dx = 2 q m`, the integral
  behind the page's `∂T_q(f_m) = T_q(df_m) = 2qm` (the cutoff and `∂T_q` are not formalized).
* `abs_sineProbe_le_one`: the sine factors `sin(m y)` have absolute value at most one (the page's
  `f_m = χ sin(m y)` also needs `0 ≤ χ ≤ 1`).
* `exists_lt_abs_two_mul_mul`: for `q ≠ 0` the lower bounds `|2 q m|` are unbounded in `m` (the
  page's limit `|2qm| → ∞` as `m → ∞` is not stated separately). Together with the previous two
  items this is the page's reason why the boundary mass of `T_q` is infinite for `q ≠ 0`. The
  passage from these numbers to the boundary mass (the definition of mass as a supremum over tests)
  is not formalized here.
* `integral_norm_tilted`: `∫₋₁¹ |e₁ + q e₂| dx = 2 √(1 + q²)`, the Euclidean length integral
  that the mass representation identifies with the mass of `T_q` (that identification is
  not proved here).

At `q = 0` the value `2 q m` is `0` for every `m`: the sine tests do not see the two endpoints
(that the boundary of `T_0` has mass `2` is not proved here).

## The flattened test (`#proof`, `#small`)

For a defining function `h` and a profile `ψ` supported in `(-1, 1)` the page uses
`u_ε = ε ψ(h / ε)` (`flatTest ψ h ε`).

* `hasFDerivAt_flatTest`: for `ε ≠ 0`, `du_ε = ψ'(h / ε) dh` (the factor `ε` cancels).
* `abs_flatTest_le`: `|u_ε| ≤ ε C` when `|ψ| ≤ C` and `ε ≥ 0`, which gives `u_ε → 0` uniformly (not
  stated separately).
* `deriv_flat_eq_zero`: `ψ'(h(x) / ε) = 0` as soon as `0 < ε < |h(x)|`.
* `tendsto_deriv_flat`: as `ε → 0⁺`, `ψ'(h(x) / ε)` tends to `ψ'(0)` on the level `h = 0`
  and to `0` off it; this is the pointwise limit fed to dominated convergence on the page.

## The common kernel of the normal covectors (`#linear`)

For a graph `z = g(y)` the page uses `h_i(y, z) = z_i − g_i(y)` with
`dh_i(v, w) = w_i − Dg_i(y) v`. With `A = Dg(y)`:

* `graphCovector A (v, w) = w − A v`; its kernel is the graph `{(v, A v)}` of `A`
  (`ker_graphCovector`), it is surjective (`surjective_graphCovector`), so its kernel has
  dimension `dim V` (`finrank_ker_graphCovector`).
* In coordinates `W = ℝ^r`, the covectors `graphCoord A i (v, w) = w_i − (A v)_i` are linearly
  independent (`linearIndependent_graphCoord`, their vertical parts form the identity matrix)
  and their common kernel is the graph of `A` (`iInf_ker_graphCoord`), which the page identifies
  with the tangent plane (that identification is not formalized).
-/

namespace RicciFlow.MeasureTheory.TiltedSegmentTangency

open Filter Topology

/-! ### The tilted segment -/

/-- The sine probe `f_m(x, y) = sin(m y)` of frequency `m`, a function of the vertical
coordinate `y = p.2` only. On the page it is multiplied by a cutoff equal to one near the
segment, which does not change its derivative on the segment. -/
noncomputable def sineProbe (m : ℝ) (p : ℝ × ℝ) : ℝ := Real.sin (m * p.2)

/-- The derivative of the sine probe at `p = (x, y)` is `m cos(m y) dy`. -/
theorem hasFDerivAt_sineProbe (m : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (sineProbe m) ((m * Real.cos (m * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => m * p.2) (m • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.const_mul m
  have h2 := (Real.hasDerivAt_sin (m * p.2)).comp_hasFDerivAt p h1
  have h3 : (m * Real.cos (m * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ =
      Real.cos (m * p.2) • m • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    rw [smul_smul, mul_comm]
  rw [h3]
  exact h2

/-- On the segment (`y = 0`) the derivative of the sine probe, evaluated on the tilted vector
`e₁ + q e₂ = (1, q)`, equals `q m`: the horizontal derivative vanishes and the vertical one
is `m cos 0 = m`. -/
theorem fderiv_sineProbe_tilted (m q x : ℝ) :
    fderiv ℝ (sineProbe m) (x, 0) (1, q) = q * m := by
  rw [(hasFDerivAt_sineProbe m (x, 0)).fderiv]
  simp [mul_comm]

/-- The integral behind the page's `∂T_q(f_m) = 2 q m`, computed for `sin(m y)` (equal to `f_m` near
the segment; the cutoff and `∂T_q` are not formalized): `∫₋₁¹ d(sin(m y))(e₁ + q e₂) dx = 2 q m`. -/
theorem integral_fderiv_sineProbe_tilted (m q : ℝ) :
    (∫ x in (-1 : ℝ)..1, fderiv ℝ (sineProbe m) (x, 0) (1, q)) = 2 * q * m := by
  simp only [fderiv_sineProbe_tilted, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The sine probes are bounded by one in absolute value, for every frequency `m`. -/
theorem abs_sineProbe_le_one (m : ℝ) (p : ℝ × ℝ) : |sineProbe m p| ≤ 1 :=
  Real.abs_sin_le_one _

/-- For a nonzero tilt `q` the lower bounds `|2 q m|` exceed every real number `B` for a
suitable frequency `m`. The hypothesis `q ≠ 0` is needed: at `q = 0` all of them are zero. -/
theorem exists_lt_abs_two_mul_mul {q : ℝ} (hq : q ≠ 0) (B : ℝ) : ∃ m : ℝ, B < |2 * q * m| := by
  refine ⟨(|B| + 1) / (2 * q), ?_⟩
  have h : 2 * q * ((|B| + 1) / (2 * q)) = |B| + 1 := by field_simp
  rw [h, abs_of_pos (by positivity)]
  linarith [le_abs_self B]

/-- The integral over the segment of the Euclidean length of the tilted vector
`e₁ + q e₂ = (1, q)` is `2 √(1 + q²)`. By the mass representation this is the mass of `T_q`
(that identification is not proved here); it is finite for every `q`. -/
theorem integral_norm_tilted (q : ℝ) :
    (∫ _x in (-1 : ℝ)..1, ‖!₂[(1 : ℝ), q]‖) = 2 * Real.sqrt (1 + q ^ 2) := by
  have hn : ‖!₂[(1 : ℝ), q]‖ = Real.sqrt (1 + q ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [hn, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-! ### The flattened test -/

/-- The flattened test `u_ε(x) = ε ψ(h(x) / ε)` built from a profile `ψ` and a defining
function `h` of a level `h = 0`. (At `ε = 0` the leading factor gives `u_0 = 0`.) -/
noncomputable def flatTest {E : Type*} (ψ : ℝ → ℝ) (h : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ε * ψ (h x / ε)

/-- Chain rule for the flattened test: if `ε ≠ 0`, `ψ` is differentiable at `h(x) / ε` and `h`
has derivative `h'` at `x`, then `du_ε = ψ'(h(x) / ε) h'`; the factor `ε` in front cancels the
factor `1 / ε` from the inner derivative. -/
theorem hasFDerivAt_flatTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E} {ε : ℝ} (hε : ε ≠ 0)
    (hψ : DifferentiableAt ℝ ψ (h x / ε)) (hh : HasFDerivAt h h' x) :
    HasFDerivAt (flatTest ψ h ε) (deriv ψ (h x / ε) • h') x := by
  have h1 : HasFDerivAt (fun y => h y / ε) (ε⁻¹ • h') x := by
    simpa only [div_eq_inv_mul] using hh.const_mul ε⁻¹
  have h2 := (hψ.hasDerivAt.comp_hasFDerivAt x h1).const_mul ε
  have h3 : deriv ψ (h x / ε) • h' = ε • deriv ψ (h x / ε) • ε⁻¹ • h' := by
    rw [smul_smul, smul_smul, mul_comm ε, mul_assoc, mul_inv_cancel₀ hε, mul_one]
  rw [h3]
  exact h2

/-- Uniform smallness: if `|ψ| ≤ C` everywhere and `ε ≥ 0`, then `|u_ε| ≤ ε C` everywhere. -/
theorem abs_flatTest_le {E : Type*} {ψ : ℝ → ℝ} {h : E → ℝ} {ε C : ℝ} (hε : 0 ≤ ε)
    (hψ : ∀ t, |ψ t| ≤ C) (x : E) : |flatTest ψ h ε x| ≤ ε * C := by
  rw [flatTest, abs_mul, abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (hψ _) hε

/-- If the closed support of `ψ` lies in `(-1, 1)`, then the scalar factor `ψ'(h(x) / ε)`
vanishes as soon as `0 < ε < |h(x)|`, because then `|h(x) / ε| > 1` and `ψ` vanishes near
`h(x) / ε`. -/
theorem deriv_flat_eq_zero {E : Type*} {ψ : ℝ → ℝ} (hψ : tsupport ψ ⊆ Set.Ioo (-1) 1)
    {h : E → ℝ} {x : E} {ε : ℝ} (hε : 0 < ε) (hεh : ε < |h x|) :
    deriv ψ (h x / ε) = 0 := by
  apply deriv_of_notMem_tsupport
  intro hmem
  have h1 := hψ hmem
  have h2 : |h x / ε| < 1 := abs_lt.mpr ⟨h1.1, h1.2⟩
  rw [abs_div, abs_of_pos hε, div_lt_one hε] at h2
  linarith

/-- Pointwise limit of the scalar factor: if the closed support of `ψ` lies in `(-1, 1)`, then
as `ε → 0⁺` the factor `ψ'(h(x) / ε)` tends to `ψ'(0)` on the level `h(x) = 0` (where it is
constant) and to `0` off the level (where it is eventually `0`). -/
theorem tendsto_deriv_flat {E : Type*} {ψ : ℝ → ℝ} (hψ : tsupport ψ ⊆ Set.Ioo (-1) 1)
    (h : E → ℝ) (x : E) :
    Tendsto (fun ε : ℝ => deriv ψ (h x / ε)) (𝓝[>] 0)
      (𝓝 (if h x = 0 then deriv ψ 0 else 0)) := by
  by_cases hx : h x = 0
  · have he : (if h x = 0 then deriv ψ 0 else 0) = deriv ψ 0 := by simp [hx]
    rw [he]
    simp only [hx, zero_div]
    exact tendsto_const_nhds
  · have he : (if h x = 0 then deriv ψ 0 else 0) = 0 := by simp [hx]
    rw [he]
    apply tendsto_const_nhds.congr'
    have hpos : 0 < |h x| := abs_pos.mpr hx
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    exact (deriv_flat_eq_zero hψ hε.1 hε.2).symm

/-! ### The common kernel of the normal covectors -/

section Graph

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The vector of differentials `(v, w) ↦ w − A v` of the defining functions `z − g(y)` of a
graph, at a point where `Dg = A`; here `v` is a base vector and `w` a vertical vector. -/
def graphCovector (A : V →ₗ[ℝ] W) : V × W →ₗ[ℝ] W :=
  LinearMap.snd ℝ V W - A ∘ₗ LinearMap.fst ℝ V W

/-- `graphCovector A (v, w) = w − A v`. -/
theorem graphCovector_apply (A : V →ₗ[ℝ] W) (v : V) (w : W) :
    graphCovector A (v, w) = w - A v :=
  rfl

/-- The kernel of `(v, w) ↦ w − A v` is the graph `{(v, A v)}` of `A`, the tangent plane of
the graph `z = g(y)` when `A = Dg(y)`. -/
theorem ker_graphCovector (A : V →ₗ[ℝ] W) :
    LinearMap.ker (graphCovector A) = LinearMap.graph A := by
  ext ⟨v, w⟩
  rw [LinearMap.mem_ker, LinearMap.mem_graph_iff, graphCovector_apply, sub_eq_zero]

/-- The map `(v, w) ↦ w − A v` is onto, since `(0, w) ↦ w`. -/
theorem surjective_graphCovector (A : V →ₗ[ℝ] W) : Function.Surjective (graphCovector A) :=
  fun w => ⟨(0, w), by rw [graphCovector_apply, map_zero, sub_zero]⟩

/-- In finite dimensions the common kernel has dimension `dim V` (rank–nullity with the
surjectivity above): the tangent plane of a graph over a `k`-dimensional base is
`k`-dimensional. -/
theorem finrank_ker_graphCovector [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] W) :
    Module.finrank ℝ (LinearMap.ker (graphCovector A)) = Module.finrank ℝ V := by
  have h := LinearMap.finrank_range_add_finrank_ker (graphCovector A)
  rw [LinearMap.range_eq_top.mpr (surjective_graphCovector A), finrank_top,
    Module.finrank_prod] at h
  omega

end Graph

section Coordinates

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}

/-- The `i`-th normal covector `dh_i(v, w) = w_i − (A v)_i` of a graph with `r` vertical
coordinates, at a point where `Dg = A`. -/
def graphCoord (A : V →ₗ[ℝ] (Fin r → ℝ)) (i : Fin r) : Module.Dual ℝ (V × (Fin r → ℝ)) :=
  LinearMap.proj i ∘ₗ graphCovector A

/-- `dh_i(v, w) = w_i − (A v)_i`. -/
theorem graphCoord_apply (A : V →ₗ[ℝ] (Fin r → ℝ)) (i : Fin r) (v : V) (w : Fin r → ℝ) :
    graphCoord A i (v, w) = w i - A v i :=
  rfl

/-- The `r` normal covectors `dh_i` are linearly independent: their values on the vertical
vectors `(0, e_j)` form the identity matrix. -/
theorem linearIndependent_graphCoord (A : V →ₗ[ℝ] (Fin r → ℝ)) :
    LinearIndependent ℝ (graphCoord A) := by
  rw [linearIndependent_iff']
  intro s c hs j hj
  have h := LinearMap.congr_fun hs ((0 : V), Pi.single j (1 : ℝ))
  simpa [graphCoord_apply, Pi.single_apply, hj] using h

/-- The common kernel of the `r` normal covectors `dh_i` is the graph of `A`, i.e. the tangent
plane `{(v, A v)}`. -/
theorem iInf_ker_graphCoord (A : V →ₗ[ℝ] (Fin r → ℝ)) :
    (⨅ i, LinearMap.ker (graphCoord A i)) = LinearMap.graph A := by
  ext ⟨v, w⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, graphCoord_apply, sub_eq_zero,
    LinearMap.mem_graph_iff]
  exact ⟨fun hw => funext hw, fun hw i => congrFun hw i⟩

end Coordinates

end RicciFlow.MeasureTheory.TiltedSegmentTangency
