/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A weighted straight line: tangential curvature and a jump atom

Source: Differential Geometry Stacks Project, *Geometric measure theory*, page
`weighted-line.html` (sections `#ramp`, `#jump`, `#integer`, `#lemma`, `#finish`).

Let `V` be the one-dimensional varifold carried by the `x`-axis in `ℝⁿ` with
multiplicity (weight) `θ(x) > 0`. For a compactly supported `C¹` vector field `X`, the
tangential divergence of `X` along the axis is `∂ₓX₁`, so the first variation is
`δV(X) = ∫ θ(x) ∂ₓX₁(x, 0) dx`. Writing `f(x) = X₁(x, 0)`, everything reduces to the
one-variable integral `∫ θ f′`.

* **Smooth weight** (`integral_weight_mul_deriv`). If `θ` is `C¹` and `f` is `C¹` with
  compact support, then `∫ θ f′ = −∫ θ′ f`. When `θ > 0` this reads
  `δV(X) = −∫ (θ′/θ) f · θ dx` (`integral_weight_mul_deriv_eq_curvature`), so the
  generalized mean curvature vector is `H = (θ′/θ) eₓ` with respect to the weight measure
  `θ dx`. It is *tangent* to the line: a straight line can have nonzero tangential mean
  curvature. For `θ(x) = e^{a x}` one gets `H = a eₓ` (`integral_exp_mul_deriv`).
* **Half lines** (`integral_Iic_exp_mul_deriv`, `integral_Ioi_exp_mul_deriv`). On
  `(−∞, 0]` and `(0, ∞)` the integration by parts leaves a boundary term `± (weight) · f(0)`.
* **Jump** (`jumpWeight`, `integral_jumpWeight_mul`). For `θ_c = e^{a x}` on `x < 0` and
  `c e^{a x}` on `x ≥ 0`, `integral_jumpWeight_mul` writes `∫ θ_c g` as
  `c ∫ e^{a x} g + (1 − c) ∫_{(−∞, 0]} e^{a x} g`. Combined with the two identities above this
  gives `∫ θ_c f′ = −a ∫ θ_c f + (1 − c) f(0)`; that combined identity is not proved in this
  file. It says `δV = −H θ_c dx + (1 − c) eₓ δ₀`: besides the
  absolutely continuous curvature `H = a eₓ` there is a singular part `(1 − c) eₓ δ₀`. With
  `a = 0`, `c = 2` the weight is integer valued (`1 | 2`), the distributed curvature vanishes
  and the singular part is the atom `−eₓ δ₀`: integrality alone does not remove it.
* **Pointwise integer lemma** (`hasDerivAt_eq_zero_of_eventually_int`). This is only the
  elementary one-variable shadow of the page's `#lemma`: a function which takes integer
  values near `x` and is differentiable at `x` has derivative `0` there. The page's
  statement about integral varifolds (that `H` is normal almost everywhere) is not proved
  here.
* **Tangential projection** (`tangentialProjection_spec`). For a matrix `F` whose columns
  `F_i` span the tangent plane, with Gram matrix `G = Fᵀ F` invertible, the matrix
  `P = F G⁻¹ Fᵀ` is the orthogonal projection onto the column space:
  `Fᵀ P = Fᵀ`, `P² = P`, `Pᵀ = P`. In coordinates, `λ^⊤ = Σ g^{ij} F_i (F_j · λ)` and its
  dot product with `F_k` is `F_k · λ`; this is the formula used in `#finish`.
-/

open MeasureTheory Filter Set Topology

namespace RicciFlow.MeasureTheory.WeightedLine

/-- The product of a continuous function with a continuous compactly supported function on
`ℝ` is integrable. The compact support comes from the second factor `h`. -/
theorem integrable_mul_of_hasCompactSupport {g h : ℝ → ℝ} (hg : Continuous g)
    (hh : Continuous h) (hhc : HasCompactSupport h) : Integrable (fun x => g x * h x) :=
  (hg.mul hh).integrable_of_hasCompactSupport (hhc.mul_left (f := g))

/-- The derivative of the exponential weight `x ↦ e^{a x}` is `a e^{a x}`. -/
theorem hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun y => Real.exp (a * y)) (a * Real.exp (a * x)) x := by
  have h := ((hasDerivAt_id x).const_mul a).exp
  simp only [id, mul_one] at h
  rwa [mul_comm] at h

/-- **First variation of a weighted line, smooth weight.** Let `θ` be a `C¹` weight on the
real line and `f` (the first component `X₁(x, 0)` of a test vector field) be `C¹` with
compact support. Then `∫ θ f′ = −∫ θ′ f`. The compact support of `f` makes every integrand
integrable and kills the boundary terms at `±∞`; no sign or positivity of `θ` is used. -/
theorem integral_weight_mul_deriv {θ f : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) : ∫ x, θ x * deriv f x = -∫ x, deriv θ x * f x := by
  have hθd : Differentiable ℝ θ := hθ.differentiable one_ne_zero
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hθ' : Continuous (deriv θ) := hθ.continuous_deriv le_rfl
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => (hθd x).hasDerivAt)
    (fun x _ => (hfd x).hasDerivAt)
    (integrable_mul_of_hasCompactSupport hθd.continuous hf' hfc.deriv)
    (integrable_mul_of_hasCompactSupport hθ' hfd.continuous hfc)
    (integrable_mul_of_hasCompactSupport hθd.continuous hfd.continuous hfc)

/-- **The mean curvature of a weighted line is `θ′/θ`.** For a positive `C¹` weight `θ`,
`∫ θ f′ = −∫ (θ′/θ) f · θ`: against the weight measure `θ dx` the first variation is
`−∫ H · X`, with `H = (θ′/θ) eₓ`, a vector tangent to the line. Positivity of `θ` is used
only to cancel `θ` in `(θ′/θ) · θ = θ′`. -/
theorem integral_weight_mul_deriv_eq_curvature {θ f : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hpos : ∀ x, 0 < θ x) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ x, θ x * deriv f x = -∫ x, deriv θ x / θ x * f x * θ x := by
  rw [integral_weight_mul_deriv hθ hf hfc]
  have h : ∀ x, deriv θ x / θ x * f x * θ x = deriv θ x * f x := fun x => by
    rw [mul_right_comm, div_mul_cancel₀ _ (hpos x).ne']
  simp only [h]

/-- **Exponential weight.** For `θ(x) = e^{a x}` and `f` `C¹` with compact support,
`∫ e^{a x} f′ = −a ∫ e^{a x} f`: the mean curvature is the constant tangent vector
`H = a eₓ`. -/
theorem integral_exp_mul_deriv (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    ∫ x, Real.exp (a * x) * deriv f x = -a * ∫ x, Real.exp (a * x) * f x := by
  have he : ContDiff ℝ 1 (fun x => Real.exp (a * x)) := by fun_prop
  rw [integral_weight_mul_deriv he hf hfc, neg_mul, ← integral_const_mul]
  have h : ∀ x, deriv (fun y => Real.exp (a * y)) x * f x = a * (Real.exp (a * x) * f x) :=
    fun x => by rw [(hasDerivAt_exp_mul a x).deriv, mul_assoc]
  simp only [h]

/-- **Left half line.** For `f` `C¹` with compact support,
`∫_{(−∞, 0]} e^{a x} f′ = f(0) − a ∫_{(−∞, 0]} e^{a x} f`. The boundary term `e^{a·0} f(0)`
comes from the endpoint `0`; the compact support of `f` removes the term at `−∞`. -/
theorem integral_Iic_exp_mul_deriv (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    ∫ x in Set.Iic 0, Real.exp (a * x) * deriv f x
      = f 0 - a * ∫ x in Set.Iic 0, Real.exp (a * x) * f x := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hec : Continuous fun x => Real.exp (a * x) := by fun_prop
  have h0 : Tendsto ((fun x => Real.exp (a * x)) * f) (𝓝[<] 0) (𝓝 (f 0)) := by
    have := ((hec.mul hfd.continuous).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
    simpa using this
  have hinf : Tendsto ((fun x => Real.exp (a * x)) * f) atBot (𝓝 0) :=
    (hfc.mul_left (f := fun x => Real.exp (a * x))).is_zero_at_infty.mono_left
      atBot_le_cocompact
  have key := integral_Iic_mul_deriv_eq_deriv_mul (a := 0) (u := fun x => Real.exp (a * x))
    (v := f) (u' := fun x => a * Real.exp (a * x)) (v' := deriv f) (a' := f 0) (b' := 0)
    (fun x _ => hasDerivAt_exp_mul a x) (fun x _ => (hfd x).hasDerivAt)
    (integrable_mul_of_hasCompactSupport hec hf' hfc.deriv).integrableOn
    (integrable_mul_of_hasCompactSupport (by fun_prop) hfd.continuous hfc).integrableOn
    h0 hinf
  rw [key, ← integral_const_mul]
  have h : ∀ x, a * Real.exp (a * x) * f x = a * (Real.exp (a * x) * f x) :=
    fun x => mul_assoc _ _ _
  simp only [h, sub_zero]

/-- **Right half line.** For `f` `C¹` with compact support and a constant `c`,
`∫_{(0, ∞)} c e^{a x} f′ = −c f(0) − a ∫_{(0, ∞)} c e^{a x} f`. The boundary term
`−c e^{a·0} f(0)` comes from the endpoint `0`; the compact support of `f` removes the term at
`+∞`. -/
theorem integral_Ioi_exp_mul_deriv (a c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    ∫ x in Set.Ioi 0, c * Real.exp (a * x) * deriv f x
      = -c * f 0 - a * ∫ x in Set.Ioi 0, c * Real.exp (a * x) * f x := by
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hec : Continuous fun x => c * Real.exp (a * x) := by fun_prop
  have h0 : Tendsto ((fun x => c * Real.exp (a * x)) * f) (𝓝[>] 0) (𝓝 (c * f 0)) := by
    have := ((hec.mul hfd.continuous).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hinf : Tendsto ((fun x => c * Real.exp (a * x)) * f) atTop (𝓝 0) :=
    (hfc.mul_left (f := fun x => c * Real.exp (a * x))).is_zero_at_infty.mono_left
      atTop_le_cocompact
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := fun x => c * Real.exp (a * x)) (v := f) (u' := fun x => c * (a * Real.exp (a * x)))
    (v' := deriv f) (a' := c * f 0) (b' := 0)
    (fun x _ => (hasDerivAt_exp_mul a x).const_mul c) (fun x _ => (hfd x).hasDerivAt)
    (integrable_mul_of_hasCompactSupport hec hf' hfc.deriv).integrableOn
    (integrable_mul_of_hasCompactSupport (by fun_prop) hfd.continuous hfc).integrableOn
    h0 hinf
  rw [key, ← integral_const_mul]
  have h : ∀ x, c * (a * Real.exp (a * x)) * f x = a * (c * Real.exp (a * x) * f x) :=
    fun x => by ring
  simp only [h]
  ring

/-- The jump weight `θ_c(x) = e^{a x}` for `x < 0` and `θ_c(x) = c e^{a x}` for `x ≥ 0`. Its
value at the single point `0` does not affect any integral below. With `a = 0`, `c = 2` it is
the integer multiplicity `1 | 2`. -/
noncomputable def jumpWeight (a c : ℝ) (x : ℝ) : ℝ :=
  if x < 0 then Real.exp (a * x) else c * Real.exp (a * x)

/-- Splitting an integral against the jump weight: for `e^{a x} g` integrable,
`∫ θ_c g = c ∫ e^{a x} g + (1 − c) ∫_{(−∞, 0]} e^{a x} g`. -/
theorem integral_jumpWeight_mul {a c : ℝ} {g : ℝ → ℝ}
    (hg : Integrable (fun x => Real.exp (a * x) * g x)) :
    ∫ x, jumpWeight a c x * g x
      = c * (∫ x, Real.exp (a * x) * g x)
        + (1 - c) * ∫ x in Set.Iic 0, Real.exp (a * x) * g x := by
  have hpt : ∀ x, jumpWeight a c x * g x = c * (Real.exp (a * x) * g x)
      + (1 - c) * (Set.Iio 0).indicator (fun x => Real.exp (a * x) * g x) x := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · simp only [jumpWeight, hx, ↓reduceIte, Set.indicator_of_mem (show x ∈ Set.Iio 0 from hx)]
      ring
    · have hx' : ¬ x < 0 := not_lt.2 hx
      simp only [jumpWeight, hx', ↓reduceIte,
        Set.indicator_of_notMem (show x ∉ Set.Iio 0 from hx'), mul_zero, add_zero]
      ring
  simp only [hpt]
  rw [integral_add (hg.const_mul c) ((hg.indicator measurableSet_Iio).const_mul (1 - c)),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Iio,
    ← integral_Iic_eq_integral_Iio]

/-- **Integer values force a zero derivative.** If `u` takes integer values on a neighbourhood
of `x` and has derivative `g` at `x`, then `g = 0`. Continuity at `x` (from
differentiability) and the gap `1` between distinct integers make `u` constant near `x`.
This is only the elementary pointwise shadow of the page's lemma on integral varifolds; the
integrality of `u` is needed near `x`, not only at `x`. -/
theorem hasDerivAt_eq_zero_of_eventually_int {u : ℝ → ℝ} {g x : ℝ}
    (hint : ∀ᶠ y in 𝓝 x, u y ∈ Set.range (Int.cast : ℤ → ℝ)) (hu : HasDerivAt u g x) :
    g = 0 := by
  obtain ⟨n, hn⟩ := hint.self_of_nhds
  have hball : ∀ᶠ y in 𝓝 x, u y ∈ Metric.ball (u x) 1 :=
    hu.continuousAt.eventually_mem (Metric.ball_mem_nhds _ one_pos)
  have hconst : u =ᶠ[𝓝 x] fun _ => u x := by
    filter_upwards [hint, hball] with y hy hyb
    obtain ⟨m, hm⟩ := hy
    rw [Metric.mem_ball, Real.dist_eq, ← hm, ← hn] at hyb
    show u y = u x
    rw [← hm, ← hn]
    have h1 : |m - n| < 1 := by exact_mod_cast hyb
    rw [Int.abs_lt_one_iff, sub_eq_zero] at h1
    rw [h1]
  exact hu.unique ((hasDerivAt_const x (u x)).congr_of_eventuallyEq hconst)

open Matrix in
/-- **Tangential projection.** Let `F` be a real matrix whose columns `F_i` span the tangent
plane, and suppose the Gram matrix `G = Fᵀ F` (entries `F_i · F_j`) is invertible. Then
`P = F G⁻¹ Fᵀ` satisfies `Fᵀ P = Fᵀ` (each `F_k · Pλ = F_k · λ`), `P² = P` and `Pᵀ = P`: it is
the orthogonal projection onto the tangent plane, `λ^⊤ = Σ g^{ij} F_i (F_j · λ)`. The
invertibility of `G` is used through `G G⁻¹ = 1` in the first two identities. -/
theorem tangentialProjection_spec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : Matrix ι κ ℝ) (hF : IsUnit (Fᵀ * F).det) :
    Fᵀ * (F * (Fᵀ * F)⁻¹ * Fᵀ) = Fᵀ ∧
    (F * (Fᵀ * F)⁻¹ * Fᵀ) * (F * (Fᵀ * F)⁻¹ * Fᵀ) = F * (Fᵀ * F)⁻¹ * Fᵀ ∧
    (F * (Fᵀ * F)⁻¹ * Fᵀ)ᵀ = F * (Fᵀ * F)⁻¹ * Fᵀ := by
  have hG : (Fᵀ * F) * (Fᵀ * F)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  refine ⟨?_, ?_, ?_⟩
  · calc Fᵀ * (F * (Fᵀ * F)⁻¹ * Fᵀ) = (Fᵀ * F) * (Fᵀ * F)⁻¹ * Fᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Fᵀ := by rw [hG, Matrix.one_mul]
  · calc (F * (Fᵀ * F)⁻¹ * Fᵀ) * (F * (Fᵀ * F)⁻¹ * Fᵀ)
          = F * (Fᵀ * F)⁻¹ * ((Fᵀ * F) * (Fᵀ * F)⁻¹) * Fᵀ := by
          simp only [Matrix.mul_assoc]
      _ = F * (Fᵀ * F)⁻¹ * Fᵀ := by rw [hG, Matrix.mul_one]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Matrix.mul_assoc]

end RicciFlow.MeasureTheory.WeightedLine
