/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.GraphMeanCurvature
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The mean curvature of a graph in divergence form

Source: *The second fundamental form of a graph*, Mean Curvature Flow, Smooth flows,
ricciflow.org/threetheorems/mean-curvature-flow/curvature/graph.html, section "Theorem"
(the graph system `u_t = aⁱʲ uᵢⱼ`, which in codimension one reads `u_t = W div(∇u / W)`), and
continuation/translator.html (the grim reaper).

Let `D` be a finite-dimensional real inner product space and `u : D → ℝ` a function that is
`C²` near `z`. Write `∇u` for the gradient of `u` (the vector with `⟨∇u(y), v⟩ = Du(y) v`),
`W = √(1 + |∇u|²)` for the area factor of the graph `X(y) = (y, u y)`, and
`N = ∇u / W` for the normalized gradient. In an orthonormal basis `b` of `D` write
`uᵢ = Du(z) bᵢ` and `uᵢⱼ = D²u(z)(bᵢ, bⱼ)`. The divergence of `N` at `z` is the trace
`div N = Σᵢ ⟨DN(z) bᵢ, bᵢ⟩`. The file proves:

* `inner_fderiv_gradient`: the derivative of the gradient is the Hessian,
  `⟨D(∇u)(z) v, w⟩ = D²u(z)(v, w)`;
* `divergence_normalizedGradient`: `div(∇u / W) = Σᵢⱼ (δᵢⱼ - uᵢ uⱼ / W²) uᵢⱼ / W`,
  that is, `div(∇u / W) = (Δu - D²u(∇u, ∇u) / W²) / W`;
* `meanCurvatureVector_graph_eq_divergence_smul`: the mean curvature vector of the graph is
  `H = div(∇u / W) ν`, where `ν = (-∇u, 1) / W` is the upward unit normal and `H` is the trace
  of the second fundamental form, as in `GraphMeanCurvature.meanCurvatureVector_graph`;
* `normalPart_vertical_eq_meanCurvatureVector_iff`: a vertical velocity `(0, c)` has normal
  component `⟨(0, c), ν⟩ = c / W`, and its normal part equals `H` exactly when
  `c = W div(∇u / W)`. So a graph moving vertically with speed `u_t` moves by mean curvature,
  up to tangential motion, exactly when `u_t = W div(∇u / W)`;
* two one-variable instances: the grim reaper `u = -log cos x` on `|x| < π/2` has
  `div N = cos x` and `W div N = 1` (it translates upward with unit speed), and
  `u = x² / 2` has `div N = 2^{-3/2}` at `x = 1`, while its flat Laplacian there is `1`.

Derivation of the divergence formula. Put `s = 1 + |∇u|²`, so `W = √s`. Then
`Ds(v) = 2 ⟨∇u, D(∇u) v⟩ = 2 D²u(v, ∇u)`, hence `DW(v) = D²u(v, ∇u) / W` and
`DN(v) = W⁻¹ D(∇u) v - W⁻³ D²u(v, ∇u) ∇u`. Pairing with `bᵢ` and summing gives
`Σᵢ uᵢᵢ / W - Σᵢ D²u(bᵢ, ∇u) uᵢ / W³`, and `D²u(bᵢ, ∇u) = Σⱼ uⱼ uᵢⱼ` by expanding
`∇u = Σⱼ uⱼ bⱼ`. No symmetry of `D²u` is used. The sign: for a `C²` graph the matrix
`I - ∇u ⊗ ∇u / W²` is positive definite, so for convex `u` (positive semidefinite Hessian) the
divergence `W⁻¹ tr((I - ∇u ⊗ ∇u / W²) D²u)` is nonnegative, and strictly positive exactly where
the Hessian is nonzero. There `H` points along the upward normal and the graph moves up. A
constant graph has zero divergence and does not move, and strict convexity alone does not give
positivity: `u(x) = x⁴` has zero Hessian at `0`.
-/

namespace RicciFlow.MeanCurvatureFlow.GraphDivergenceForm

open RicciFlow.MeanCurvatureFlow.GraphMeanCurvature

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]

/-- The **area factor** `W(y) = √(1 + |∇u(y)|²)` of the graph `X(y) = (y, u y)` of
`u : D → ℝ`. It is the factor by which the graph stretches `D`-volume, and `W⁻¹` is the vertical
component of the upward unit normal `ν = (-∇u, 1) / W`. Always `W ≥ 1 > 0`. -/
noncomputable def areaFactor (u : D → ℝ) (y : D) : ℝ :=
  Real.sqrt (1 + ‖gradient u y‖ ^ 2)

/-- The **normalized gradient** `N(y) = ∇u(y) / W(y)` of `u : D → ℝ`, with `W` the area
factor. It is minus the horizontal part of the upward unit normal `ν = (-∇u, 1) / W`, and
`|N| < 1`. Its divergence is the scalar mean curvature of the graph. -/
noncomputable def normalizedGradient (u : D → ℝ) (y : D) : D :=
  (areaFactor u y)⁻¹ • gradient u y

/-- The area factor is positive: `W = √(1 + |∇u|²) ≥ 1`. -/
theorem areaFactor_pos (u : D → ℝ) (y : D) : 0 < areaFactor u y :=
  Real.sqrt_pos.mpr (by positivity)

/-- `W² = 1 + |∇u|²`, the square of the area factor. -/
theorem areaFactor_mul_self (u : D → ℝ) (y : D) :
    areaFactor u y * areaFactor u y = 1 + ‖gradient u y‖ ^ 2 :=
  Real.mul_self_sqrt (by positivity)

/-- The gradient in an orthonormal basis: `∇u(y) = Σᵢ Du(y)(bᵢ) bᵢ`, since
`⟨bᵢ, ∇u(y)⟩ = Du(y) bᵢ`. -/
theorem gradient_eq_sum {ι : Type*} [Fintype ι] (u : D → ℝ) (b : OrthonormalBasis ι ℝ D) :
    gradient u = fun y => ∑ i, fderiv ℝ u y (b i) • b i := by
  funext y
  conv_lhs => rw [← b.sum_repr' (gradient u y)]
  simp [inner_gradient_right]

/-- If `u` is `C²` at `z`, the gradient `∇u` is differentiable at `z`, with derivative
`v ↦ Σᵢ D²u(z)(v, bᵢ) bᵢ` in any orthonormal basis `b`. This differentiates the expansion
`gradient_eq_sum` term by term; the `C²` hypothesis makes `Du` differentiable at `z`. -/
theorem hasFDerivAt_gradient {ι : Type*} [Fintype ι] (u : D → ℝ) (z : D)
    (hu : ContDiffAt ℝ 2 u z) (b : OrthonormalBasis ι ℝ D) :
    HasFDerivAt (gradient u)
      (∑ i, ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp
        (fderiv ℝ (fderiv ℝ u) z)).smulRight (b i)) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [gradient_eq_sum u b]
  exact HasFDerivAt.fun_sum fun i _ =>
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp z hd.hasFDerivAt).smul_const (b i)

/-- **The derivative of the gradient is the Hessian.** If `u` is `C²` at `z`, then
`⟨D(∇u)(z) v, w⟩ = D²u(z)(v, w)` for all `v, w`. Proof: expand `w` in an orthonormal basis
and use `hasFDerivAt_gradient`. The `C²` hypothesis gives differentiability of `∇u` at `z`. -/
theorem inner_fderiv_gradient (u : D → ℝ) (z : D) (hu : ContDiffAt ℝ 2 u z) (v w : D) :
    inner ℝ (fderiv ℝ (gradient u) z v) w = fderiv ℝ (fderiv ℝ u) z v w := by
  rw [(hasFDerivAt_gradient u z hu (stdOrthonormalBasis ℝ D)).fderiv]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ D).sum_repr' w]
  simp [sum_inner, real_inner_smul_left, mul_comm]

/-- The derivative of the normalized gradient `N = ∇u / W`:
`DN(z) v = W⁻¹ D(∇u)(z) v - W⁻³ D²u(z)(v, ∇u) ∇u`. It comes from the product rule and
`DW(v) = D²u(v, ∇u) / W`, which is the chain rule for `W = √(1 + |∇u|²)` together with
`⟨∇u, D(∇u) v⟩ = D²u(v, ∇u)` (`inner_fderiv_gradient`). Here `W > 0` is used for `√` and `⁻¹`,
and `C²` for differentiability of `∇u` at `z`. -/
theorem fderiv_normalizedGradient_apply (u : D → ℝ) (z : D) (hu : ContDiffAt ℝ 2 u z)
    (v : D) :
    fderiv ℝ (normalizedGradient u) z v =
      (areaFactor u z)⁻¹ • fderiv ℝ (gradient u) z v -
        (fderiv ℝ (fderiv ℝ u) z v (gradient u z) / areaFactor u z ^ 3) • gradient u z := by
  have hg : HasFDerivAt (gradient u) (fderiv ℝ (gradient u) z) z :=
    (hasFDerivAt_gradient u z hu (stdOrthonormalBasis ℝ D)).differentiableAt.hasFDerivAt
  have hW := areaFactor_pos u z
  have hA : HasFDerivAt (areaFactor u) ((1 / (2 * areaFactor u z)) •
      (2 • (innerSL ℝ (gradient u z)).comp (fderiv ℝ (gradient u) z))) z :=
    (hg.norm_sq.const_add 1).sqrt (by positivity)
  have hI : HasFDerivAt (fun y => (areaFactor u y)⁻¹) ((-(areaFactor u z ^ 2)⁻¹) •
      ((1 / (2 * areaFactor u z)) •
        (2 • (innerSL ℝ (gradient u z)).comp (fderiv ℝ (gradient u) z)))) z :=
    (hasDerivAt_inv hW.ne').comp_hasFDerivAt z hA
  have hN : HasFDerivAt (normalizedGradient u)
      ((areaFactor u z)⁻¹ • fderiv ℝ (gradient u) z +
        ((-(areaFactor u z ^ 2)⁻¹) • ((1 / (2 * areaFactor u z)) •
          (2 • (innerSL ℝ (gradient u z)).comp (fderiv ℝ (gradient u) z)))).smulRight
          (gradient u z)) z :=
    hI.smul hg
  rw [hN.fderiv, add_apply, ContinuousLinearMap.smulRight_apply,
    sub_eq_add_neg, ← neg_smul]
  congr 2
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [real_inner_comm, inner_fderiv_gradient u z hu]
  field_simp

/-- The Hessian against the gradient in an orthonormal basis:
`D²u(z)(v, ∇u) = Σⱼ uⱼ D²u(z)(v, bⱼ)` with `uⱼ = Du(z) bⱼ`, by linearity in the second slot
and `∇u = Σⱼ uⱼ bⱼ`. -/
theorem fderiv_fderiv_apply_gradient {ι : Type*} [Fintype ι] (u : D → ℝ) (z : D)
    (b : OrthonormalBasis ι ℝ D) (v : D) :
    fderiv ℝ (fderiv ℝ u) z v (gradient u z) =
      ∑ j, fderiv ℝ u z (b j) * fderiv ℝ (fderiv ℝ u) z v (b j) := by
  conv_lhs => rw [← b.sum_repr' (gradient u z)]
  simp [map_sum, map_smul, inner_gradient_right]

/-- **Divergence form of the mean curvature of a graph.** If `u` is `C²` at `z` and `b` is an
orthonormal basis of `D`, then, with `uᵢ = Du(z) bᵢ`, `uᵢⱼ = D²u(z)(bᵢ, bⱼ)` and
`W = √(1 + |∇u(z)|²)`,
`div(∇u / W)(z) = Σᵢ ⟨DN(z) bᵢ, bᵢ⟩ = Σᵢⱼ (δᵢⱼ - uᵢ uⱼ / W²) uᵢⱼ / W`.
The right side is the scalar in `GraphMeanCurvature.meanCurvatureVector_graph`, so
`gⁱʲ uᵢⱼ / W = div(∇u / W)`. Proof: `fderiv_normalizedGradient_apply` gives the `i`-th term
`uᵢᵢ / W - D²u(bᵢ, ∇u) uᵢ / W³`, and `D²u(bᵢ, ∇u) = Σⱼ uⱼ uᵢⱼ`. Symmetry of `D²u` is not
used. -/
theorem divergence_normalizedGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : D → ℝ) (z : D) (hu : ContDiffAt ℝ 2 u z) (b : OrthonormalBasis ι ℝ D) :
    ∑ i, inner ℝ (fderiv ℝ (normalizedGradient u) z (b i)) (b i) =
      (∑ i, ∑ j, ((if i = j then 1 else 0) -
            fderiv ℝ u z (b i) * fderiv ℝ u z (b j) / (1 + ‖gradient u z‖ ^ 2)) *
          fderiv ℝ (fderiv ℝ u) z (b i) (b j)) / areaFactor u z := by
  have hW := areaFactor_pos u z
  rw [← areaFactor_mul_self, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_normalizedGradient_apply u z hu, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_fderiv_gradient u z hu, inner_gradient_left,
    fderiv_fderiv_apply_gradient u z b]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hfac : ∑ j, fderiv ℝ u z (b i) * fderiv ℝ u z (b j) /
      (areaFactor u z * areaFactor u z) * fderiv ℝ (fderiv ℝ u) z (b i) (b j) =
      fderiv ℝ u z (b i) / (areaFactor u z * areaFactor u z) *
        ∑ j, fderiv ℝ u z (b j) * fderiv ℝ (fderiv ℝ u) z (b i) (b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfac]
  field_simp

/-- **Mean curvature vector of a graph, divergence form.** If `u` is `C²` at `z`, the mean
curvature vector of the graph `X(y) = (y, u y)` in `D ⊕₂ ℝ` (the trace `Σᵢⱼ gⁱʲ A(bᵢ, bⱼ)`) is
`H = div(∇u / W) ν`, where `ν = W⁻¹ (-∇u(z), 1)` is the upward unit normal. This combines
`GraphMeanCurvature.meanCurvatureVector_graph` with `divergence_normalizedGradient`. -/
theorem meanCurvatureVector_graph_eq_divergence_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : D → ℝ) (z : D) (hu : ContDiffAt ℝ 2 u z) (b : OrthonormalBasis ι ℝ D) :
    meanCurvatureVector (fun y => WithLp.toLp 2 (y, u y)) z b =
      (∑ i, inner ℝ (fderiv ℝ (normalizedGradient u) z (b i)) (b i)) •
        ((areaFactor u z)⁻¹ • WithLp.toLp 2 (-gradient u z, (1 : ℝ))) := by
  rw [(meanCurvatureVector_graph u z hu b).2.2.2, divergence_normalizedGradient u z hu b]
  rfl

/-- **Graphical mean curvature flow.** Let `u` be `C²` at `z` and `c ∈ ℝ` a vertical speed.
The vertical velocity `(0, c)` has normal component `⟨(0, c), ν⟩ = c / W`, and its normal part
`⟨(0, c), ν⟩ ν` equals the mean curvature vector `H` exactly when `c = W div(∇u / W)`.
Thus a graph whose height moves with speed `u_t` moves by mean curvature up to tangential
motion exactly when `u_t = W div(∇u / W)`. The proof uses `ν ≠ 0` (its last component is
`W⁻¹ ≠ 0`) and `W > 0`. The identification of mean curvature flow modulo tangential motion
with this normal-velocity condition is the standard convention, not proved here. -/
theorem normalPart_vertical_eq_meanCurvatureVector_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : D → ℝ) (z : D) (hu : ContDiffAt ℝ 2 u z) (b : OrthonormalBasis ι ℝ D) (c : ℝ) :
    inner ℝ (WithLp.toLp 2 ((0 : D), c))
        ((areaFactor u z)⁻¹ • WithLp.toLp 2 (-gradient u z, (1 : ℝ))) = c / areaFactor u z ∧
    (inner ℝ (WithLp.toLp 2 ((0 : D), c))
          ((areaFactor u z)⁻¹ • WithLp.toLp 2 (-gradient u z, (1 : ℝ))) •
        ((areaFactor u z)⁻¹ • WithLp.toLp 2 (-gradient u z, (1 : ℝ))) =
      meanCurvatureVector (fun y => WithLp.toLp 2 (y, u y)) z b ↔
      c = areaFactor u z * ∑ i, inner ℝ (fderiv ℝ (normalizedGradient u) z (b i)) (b i)) := by
  have hW := areaFactor_pos u z
  have h1 : inner ℝ (WithLp.toLp 2 ((0 : D), c))
      ((areaFactor u z)⁻¹ • WithLp.toLp 2 (-gradient u z, (1 : ℝ))) = c / areaFactor u z := by
    rw [real_inner_smul_right, WithLp.prod_inner_apply]
    simp [div_eq_inv_mul]
  have hν : (areaFactor u z)⁻¹ • WithLp.toLp 2 (-gradient u z, (1 : ℝ)) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun p => (WithLp.ofLp p).2) h0
    simp [hW.ne'] at h2
  refine ⟨h1, ?_⟩
  rw [h1, meanCurvatureVector_graph_eq_divergence_smul u z hu b,
    (smul_left_injective ℝ hν).eq_iff]
  constructor
  · intro h
    rw [← h]
    field_simp
  · intro h
    rw [h]
    field_simp

/-- For the grim reaper `u(t) = -log cos t` on `|y| < π / 2`: `u'(y) = tan y`, so
`∇u(y) = sin y / cos y` and `W(y) = √(1 + tan² y) = 1 / cos y` (using `cos y > 0`). -/
theorem grimReaper_gradient_areaFactor (y : ℝ) (hy : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gradient (fun t : ℝ => -Real.log (Real.cos t)) y = Real.sin y / Real.cos y ∧
      areaFactor (fun t : ℝ => -Real.log (Real.cos t)) y = (Real.cos y)⁻¹ := by
  have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo hy
  have hd : HasDerivAt (fun t : ℝ => -Real.log (Real.cos t)) (-(-Real.sin y / Real.cos y)) y :=
    ((Real.hasDerivAt_cos y).log hc.ne').neg
  have hg : gradient (fun t : ℝ => -Real.log (Real.cos t)) y = Real.sin y / Real.cos y := by
    rw [gradient_eq_deriv', hd.deriv]
    ring
  refine ⟨hg, ?_⟩
  rw [areaFactor, hg, Real.norm_eq_abs, sq_abs]
  have h1 : 1 + (Real.sin y / Real.cos y) ^ 2 = ((Real.cos y)⁻¹) ^ 2 := by
    field_simp
    linarith [Real.sin_sq_add_cos_sq y]
  rw [h1, Real.sqrt_sq (inv_nonneg.mpr hc.le)]

/-- **The grim reaper.** For `u(t) = -log cos t` and `|x| < π / 2`, the normalized
gradient is `N = tan / sec = sin` near `x`, so `div N(x) = cos x`, and `W(x) div N(x) = 1`.
By `normalPart_vertical_eq_meanCurvatureVector_iff`, the graph moves by mean curvature with
vertical speed `1`: it translates upward with unit speed. The hypothesis `|x| < π / 2` gives
`cos > 0` on a neighbourhood of `x`. -/
theorem divergence_grimReaper (x : ℝ) (hx₁ : -(Real.pi / 2) < x) (hx₂ : x < Real.pi / 2) :
    ∑ i : Fin 1, inner ℝ
        (fderiv ℝ (normalizedGradient fun t : ℝ => -Real.log (Real.cos t)) x
          (OrthonormalBasis.singleton (Fin 1) ℝ i))
        (OrthonormalBasis.singleton (Fin 1) ℝ i) = Real.cos x ∧
    areaFactor (fun t : ℝ => -Real.log (Real.cos t)) x * Real.cos x = 1 := by
  have hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hx₁, hx₂⟩
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  have hN : (normalizedGradient fun t : ℝ => -Real.log (Real.cos t)) =ᶠ[nhds x] Real.sin := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo hy
    rw [normalizedGradient, (grimReaper_gradient_areaFactor y hy).1,
      (grimReaper_gradient_areaFactor y hy).2, inv_inv, smul_eq_mul]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [hN.fderiv_eq, (Real.hasDerivAt_sin x).hasFDerivAt.fderiv]
    simp
  · rw [(grimReaper_gradient_areaFactor x hx).2]
    field_simp

/-- **A contrast with the flat Laplacian.** For `u(t) = t² / 2` the normalized gradient is
`N(t) = t / √(1 + t²)`, and at `t = 1` its divergence is `N'(1) = (1 + 1)^{-3/2} = 1 / (2√2)`,
while the flat Laplacian is `u''(1) = 1`. -/
theorem divergence_halfSq_one :
    ∑ i : Fin 1, inner ℝ
        (fderiv ℝ (normalizedGradient fun t : ℝ => t ^ 2 / 2) 1
          (OrthonormalBasis.singleton (Fin 1) ℝ i))
        (OrthonormalBasis.singleton (Fin 1) ℝ i) = 1 / (2 * Real.sqrt 2) := by
  have hg : ∀ y : ℝ, gradient (fun t : ℝ => t ^ 2 / 2) y = y := by
    intro y
    have hd : HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y := by
      simpa using (hasDerivAt_pow 2 y).div_const 2
    rw [gradient_eq_deriv', hd.deriv]
  have hN : (normalizedGradient fun t : ℝ => t ^ 2 / 2) =
      fun y => (Real.sqrt (1 + y ^ 2))⁻¹ * y := by
    funext y
    rw [normalizedGradient, areaFactor, hg, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) 2 1 := by
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).const_add 1)
  have hd : HasDerivAt (fun y : ℝ => (Real.sqrt (1 + y ^ 2))⁻¹ * y)
      (-(2 / (2 * Real.sqrt (1 + 1 ^ 2))) / Real.sqrt (1 + 1 ^ 2) ^ 2 * 1 +
        (Real.sqrt (1 + 1 ^ 2))⁻¹ * 1) 1 :=
    ((hq.sqrt (by norm_num)).inv (by positivity)).mul (hasDerivAt_id 1)
  have hp : 0 < Real.sqrt 2 := by positivity
  rw [hN, hd.hasFDerivAt.fderiv]
  norm_num [Real.inner_apply]
  field_simp
  norm_num

end RicciFlow.MeanCurvatureFlow.GraphDivergenceForm
