/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import RicciFlow.Geometry.Riemannian.ConformalCurvatureVariation

/-! # The curvature variation of the metric, and the trace check on the round sphere

Let `g = e^{2w}(dx² + dy²)` on the plane, with Gauss curvature `K = -e^{-2w} Δ₀ w`, and let
`2 𝒦_g(b) = ∇ⁱ∇ʲ bᵢⱼ - Δ_g (tr_g b) - K tr_g b` be the curvature variation of a symmetric
2-tensor `b` (`curvatureVariation` in `ConformalCurvatureVariation`). We prove:

* `curvatureVariation_add`, `curvatureVariation_sum`: for smooth `w` and smooth tensors,
  `𝒦_g` is additive, also over finite sums.
* `curvatureVariation_conformalMetric`: `𝒦_g(g) = -K`. The double divergence of `g` vanishes
  because `∇g = 0`, and `tr_g g = 2` is constant, so only `-K tr_g g / 2 = -K` remains.
* The round unit sphere in stereographic coordinates, `w = log 2 - log (1 + |x|²)` and
  `u = (2x₀, 2x₁, |x|² - 1) / (1 + |x|²)`: `Σₐ duₐ ⊗ duₐ = g` (`sum_duTensor_sphereChart`),
  `K = 1` (`gaussCurvature_sphereFactor`), hence `Σₐ 𝒦_g(duₐ ⊗ duₐ) = -1`
  (`sum_curvatureVariation_sphereChart`) and, by `curvatureVariation_duTensor`,
  `Σₐ [det_g Hess_g uₐ - K |∇uₐ|²_g] = -1` (`sum_detHessian_sphereChart`).

This is the consistency check `𝒦_g(g) = -K` obtained by summing the identity for `du ⊗ du`
over the three coordinate functions of an isometric immersion. On the round sphere the
curvature term carries the sign: `Σₐ |∇uₐ|²_g = tr_g g = 2` and `Σₐ det_g Hess_g uₐ = 1`, so
`1 - 1 · 2 = -1`, while the flipped sign would give `1 + 2 = 3`. A flat chart cannot detect it.

Source: /threetheorems/riemannian-geometry/foundations/openness/#identity.
-/

namespace RicciFlow.Geometry.ConformalPlane

open scoped ContDiff

/-- The metric tensor `gᵢⱼ = e^{2w} δᵢⱼ` itself, as a symmetric 2-tensor. -/
noncomputable def conformalMetric (w : Plane → ℝ) : Fin 2 → Fin 2 → Plane → ℝ :=
  fun i j q => if i = j then Real.exp (2 * w q) else 0

/-! ### Smoothness and additivity of the pieces -/

section Additivity

variable {w : Plane → ℝ}

/-- `∂ᵢ` of a sum of functions, written with the pointwise sum `f + g`. -/
private theorem pd_add' {f g : Plane → ℝ} {i : Fin 2} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : pd i (f + g) = pd i f + pd i g :=
  pd_add hf hg

private theorem pd_zero {i : Fin 2} : pd i (0 : Plane → ℝ) = 0 := by
  funext q; simp [pd]

/-- The Christoffel symbols of a smooth conformal factor are smooth. -/
@[fun_prop]
theorem contDiff_christoffel (hw : ContDiff ℝ ∞ w) (k i j : Fin 2) :
    ContDiff ℝ ∞ (christoffel w k i j) := by
  unfold christoffel
  split_ifs <;> fun_prop

private theorem contDiff_divTensor {b : Fin 2 → Fin 2 → Plane → ℝ} (hw : ContDiff ℝ ∞ w)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (j : Fin 2) : ContDiff ℝ ∞ (divTensor w b j) := by
  have := hb 0 0; have := hb 0 1; have := hb 1 0; have := hb 1 1
  unfold divTensor
  simp only [Fin.sum_univ_two]
  fun_prop

private theorem contDiff_trace {b : Fin 2 → Fin 2 → Plane → ℝ} (hw : ContDiff ℝ ∞ w)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) : ContDiff ℝ ∞ (trace w b) := by
  have := hb 0 0; have := hb 1 1
  unfold trace
  simp only [Fin.sum_univ_two]
  fun_prop

private theorem divTensor_add {b₁ b₂ : Fin 2 → Fin 2 → Plane → ℝ}
    (hb₁ : ∀ i j, ContDiff ℝ ∞ (b₁ i j)) (hb₂ : ∀ i j, ContDiff ℝ ∞ (b₂ i j)) :
    divTensor w (b₁ + b₂) = divTensor w b₁ + divTensor w b₂ := by
  have h : ∀ i j l, pd l (b₁ i j + b₂ i j) = pd l (b₁ i j) + pd l (b₂ i j) :=
    fun i j _ => pd_add' (hb₁ i j) (hb₂ i j)
  funext j q
  simp only [divTensor, Pi.add_apply, h, Fin.sum_univ_two]
  ring

private theorem divForm_add {α₁ α₂ : Fin 2 → Plane → ℝ} (hα₁ : ∀ j, ContDiff ℝ ∞ (α₁ j))
    (hα₂ : ∀ j, ContDiff ℝ ∞ (α₂ j)) :
    divForm w (α₁ + α₂) = divForm w α₁ + divForm w α₂ := by
  have h : ∀ j l, pd l (α₁ j + α₂ j) = pd l (α₁ j) + pd l (α₂ j) :=
    fun j _ => pd_add' (hα₁ j) (hα₂ j)
  funext q
  simp only [divForm, Pi.add_apply, h, Fin.sum_univ_two]
  ring

private theorem laplacian_add {f g : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    laplacian w (f + g) = laplacian w f + laplacian w g := by
  unfold laplacian
  rw [show (fun j => pd j (f + g)) = (fun j => pd j f) + (fun j => pd j g) from
    funext fun j => pd_add' hf hg]
  exact divForm_add (fun _ => contDiff_pd hf) (fun _ => contDiff_pd hg)

private theorem trace_add (b₁ b₂ : Fin 2 → Fin 2 → Plane → ℝ) :
    trace w (b₁ + b₂) = trace w b₁ + trace w b₂ := by
  funext q
  simp only [trace, Pi.add_apply, Fin.sum_univ_two]
  ring

/-- **Additivity of `𝒦_g`.** For a smooth conformal factor `w` and smooth tensors `b₁, b₂`,
`𝒦_g(b₁ + b₂) = 𝒦_g(b₁) + 𝒦_g(b₂)`. Smoothness of the components is what makes each partial
derivative additive; smoothness of `w` makes the divergence `div b` smooth, so that the second
divergence is additive too. -/
theorem curvatureVariation_add {b₁ b₂ : Fin 2 → Fin 2 → Plane → ℝ}
    (hw : ContDiff ℝ ∞ w) (hb₁ : ∀ i j, ContDiff ℝ ∞ (b₁ i j))
    (hb₂ : ∀ i j, ContDiff ℝ ∞ (b₂ i j)) :
    curvatureVariation w (b₁ + b₂) = curvatureVariation w b₁ + curvatureVariation w b₂ := by
  have hD : divForm w (divTensor w (b₁ + b₂)) =
      divForm w (divTensor w b₁) + divForm w (divTensor w b₂) := by
    rw [divTensor_add hb₁ hb₂]
    exact divForm_add (contDiff_divTensor hw hb₁) (contDiff_divTensor hw hb₂)
  have hL : laplacian w (trace w (b₁ + b₂)) =
      laplacian w (trace w b₁) + laplacian w (trace w b₂) := by
    rw [trace_add]
    exact laplacian_add (contDiff_trace hw hb₁) (contDiff_trace hw hb₂)
  funext q
  simp only [curvatureVariation, Pi.add_apply]
  rw [hD, hL, trace_add]
  simp only [Pi.add_apply]
  ring

private theorem curvatureVariation_zero : curvatureVariation w 0 = 0 := by
  have hT : divTensor w 0 = 0 := by
    funext j q; simp [divTensor, pd_zero]
  have hTr : trace w 0 = 0 := by
    funext q; simp [trace]
  funext q
  simp [curvatureVariation, hT, hTr, divForm, laplacian, pd_zero]

/-- **Additivity of `𝒦_g` over a finite sum.** For a smooth conformal factor `w` and a finite
family of smooth tensors `bₐ`, `𝒦_g(∑ₐ bₐ) = ∑ₐ 𝒦_g(bₐ)`. -/
theorem curvatureVariation_sum {ι : Type*} {w : Plane → ℝ} (s : Finset ι)
    {b : ι → Fin 2 → Fin 2 → Plane → ℝ} (hw : ContDiff ℝ ∞ w)
    (hb : ∀ a ∈ s, ∀ i j, ContDiff ℝ ∞ (b a i j)) :
    curvatureVariation w (∑ a ∈ s, b a) = ∑ a ∈ s, curvatureVariation w (b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using curvatureVariation_zero
  | insert a s ha ih =>
    have hs : ∀ c ∈ s, ∀ i j, ContDiff ℝ ∞ (b c i j) :=
      fun c hc => hb c (Finset.mem_insert_of_mem hc)
    have hsum : ∀ i j, ContDiff ℝ ∞ ((∑ c ∈ s, b c) i j) := by
      intro i j
      have : (∑ c ∈ s, b c) i j = fun q => ∑ c ∈ s, b c i j q := by
        funext q; simp [Finset.sum_apply]
      rw [this]
      exact ContDiff.sum fun c hc => hs c hc i j
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      curvatureVariation_add hw (hb a (Finset.mem_insert_self a s)) hsum, ih hs]

end Additivity

/-! ### The metric itself -/

/-- **`𝒦_g(g) = -K`.** For a smooth conformal factor `w`, the curvature variation of the metric
tensor `gᵢⱼ = e^{2w} δᵢⱼ` is minus the Gauss curvature. The double divergence vanishes because
`∇g = 0` (in coordinates, `Σᵢ Γʲᵢᵢ = 0` and `Σᵢ Γⁱᵢⱼ = 2 ∂ⱼw` cancel against
`∂ⱼ e^{2w} = 2 e^{2w} ∂ⱼ w`); the trace `tr_g g = 2` is constant, so `Δ_g tr_g g = 0`; and the
remaining term is `-K tr_g g / 2 = -K`. -/
theorem curvatureVariation_conformalMetric {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w) :
    curvatureVariation w (conformalMetric w) = -gaussCurvature w := by
  have hd : ∀ i, conformalMetric w i i = fun q => Real.exp (2 * w q) := fun i => by
    funext q; simp [conformalMetric]
  have ho : conformalMetric w 0 1 = fun _ => 0 := by
    funext q; simp [conformalMetric]
  have ho' : conformalMetric w 1 0 = fun _ => 0 := by
    funext q; simp [conformalMetric]
  have hT : divTensor w (conformalMetric w) = fun _ _ => 0 := by
    funext j q
    fin_cases j <;>
    · simp only [divTensor, christoffel, Fin.sum_univ_two, Fin.isValue, hd, ho, ho',
        Fin.zero_eta, Fin.mk_one]
      simp (disch := fun_prop) only [pd_exp, pd_mul, pd_const, zero_ne_one, one_ne_zero,
        ↓reduceIte]
      ring
  have hTr : trace w (conformalMetric w) = fun _ => 2 := by
    funext q
    have h : Real.exp (-2 * w q) * Real.exp (2 * w q) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [trace, Fin.sum_univ_two, hd]
    linear_combination 2 * h
  funext q
  simp only [curvatureVariation, hT, hTr, laplacian, divForm, pd_const, Fin.sum_univ_two,
    Pi.neg_apply]
  ring

/-! ### The round sphere in stereographic coordinates -/

section Sphere

variable {f g : Plane → ℝ} {i : Fin 2}

/-- The conformal factor `w(x) = log 2 - log (1 + |x|²)` of the round unit sphere in
stereographic coordinates, whose metric is `e^{2w} |dx|² = 4 |dx|² / (1 + |x|²)²`. -/
noncomputable def sphereFactor : Plane → ℝ :=
  fun x => Real.log 2 - Real.log (1 + (x 0 ^ 2 + x 1 ^ 2))

/-- The three coordinate functions `u = (2x₀, 2x₁, |x|² - 1) / (1 + |x|²)` of inverse
stereographic projection onto the unit sphere in `ℝ³`. -/
noncomputable def sphereChart (a : Fin 3) : Plane → ℝ :=
  fun x => ![2 * x 0, 2 * x 1, x 0 ^ 2 + x 1 ^ 2 - 1] a / (1 + (x 0 ^ 2 + x 1 ^ 2))


private theorem pd_coord (i j : Fin 2) :
    pd i (fun q : Plane => q j) = fun _ => if j = i then 1 else 0 := by
  funext q
  simp only [pd]
  rw [(hasFDerivAt_apply (𝕜 := ℝ) j q).fderiv]
  simp [Pi.single_apply]

private theorem pd_sq (hf : ContDiff ℝ ∞ f) :
    pd i (fun q => f q ^ 2) = fun q => 2 * f q * pd i f q := by
  simp only [sq]
  rw [pd_mul hf hf]
  funext q; ring

private theorem pd_log (hf : ContDiff ℝ ∞ f) (h : ∀ q, f q ≠ 0) :
    pd i (fun q => Real.log (f q)) = fun q => pd i f q / f q := by
  funext q
  have hd : HasFDerivAt f (fderiv ℝ f q) q := ((hf.differentiable (by simp)) q).hasFDerivAt
  have hl : HasFDerivAt (fun q => Real.log (f q)) ((f q)⁻¹ • fderiv ℝ f q) q :=
    HasFDerivAt.log hd (h q)
  simp only [pd]
  rw [hl.fderiv]
  simp [div_eq_inv_mul]

private theorem pd_div (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ∀ q, g q ≠ 0) :
    pd i (fun q => f q / g q) = fun q => (pd i f q * g q - f q * pd i g q) / g q ^ 2 := by
  funext q
  have hfd := ((hf.differentiable (by simp)) q).hasFDerivAt
  have hgd := ((hg.differentiable (by simp)) q).hasFDerivAt
  have hinv : HasFDerivAt (fun q => (g q)⁻¹) (-(g q ^ 2)⁻¹ • fderiv ℝ g q) q :=
    (hasDerivAt_inv (h q)).comp_hasFDerivAt q hgd
  have e : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ := funext fun q => div_eq_mul_inv _ _
  have hm : HasFDerivAt (fun q => f q * (g q)⁻¹)
      (f q • (-(g q ^ 2)⁻¹ • fderiv ℝ g q) + (g q)⁻¹ • fderiv ℝ f q) q :=
    hfd.mul hinv
  simp only [pd]
  rw [e, hm.fderiv]
  have := h q
  simp
  field_simp
  ring

private theorem hD (i : Fin 2) :
    pd i (fun x : Plane => 1 + (x 0 ^ 2 + x 1 ^ 2)) = fun x => 2 * x i := by
  have h0 : ContDiff ℝ ∞ fun x : Plane => x 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun x : Plane => x 1 := by fun_prop
  simp (disch := fun_prop) only [pd_add, pd_const, pd_sq h0, pd_sq h1, pd_coord]
  funext x
  fin_cases i <;> simp

private theorem D_ne (q : Plane) : 1 + (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := by positivity

private theorem contDiff_D : ContDiff ℝ ∞ fun x : Plane => 1 + (x 0 ^ 2 + x 1 ^ 2) := by
  fun_prop

private theorem pd_sphereFactor (i : Fin 2) :
    pd i sphereFactor = fun x => -(2 * x i) / (1 + (x 0 ^ 2 + x 1 ^ 2)) := by
  unfold sphereFactor
  rw [pd_sub contDiff_const (ContDiff.log contDiff_D D_ne), pd_const, pd_log contDiff_D D_ne, hD]
  funext x; ring

private theorem contDiff_sphereFactor : ContDiff ℝ ∞ sphereFactor :=
  contDiff_const.sub (ContDiff.log contDiff_D D_ne)

private theorem exp_sphereFactor (q : Plane) :
    Real.exp (sphereFactor q) = 2 / (1 + (q 0 ^ 2 + q 1 ^ 2)) := by
  simp only [sphereFactor]
  rw [Real.exp_sub, Real.exp_log two_pos, Real.exp_log (by positivity)]

private theorem sphereChart_zero :
    sphereChart 0 = fun x => 2 * x 0 / (1 + (x 0 ^ 2 + x 1 ^ 2)) := by
  funext x; simp [sphereChart]

private theorem sphereChart_one :
    sphereChart 1 = fun x => 2 * x 1 / (1 + (x 0 ^ 2 + x 1 ^ 2)) := by
  funext x; simp [sphereChart]

private theorem sphereChart_two :
    sphereChart 2 = fun x => (x 0 ^ 2 + x 1 ^ 2 - 1) / (1 + (x 0 ^ 2 + x 1 ^ 2)) := by
  funext x; simp [sphereChart]

private theorem contDiff_sphereChart (a : Fin 3) : ContDiff ℝ ∞ (sphereChart a) := by
  fin_cases a
  · simp only [Fin.zero_eta, sphereChart_zero]
    exact ContDiff.div (by fun_prop) contDiff_D D_ne
  · simp only [Fin.mk_one, sphereChart_one]
    exact ContDiff.div (by fun_prop) contDiff_D D_ne
  · simp only [Fin.reduceFinMk, sphereChart_two]
    exact ContDiff.div (by fun_prop) contDiff_D D_ne

/-- **The round metric from the three coordinates.** For inverse stereographic projection
`u = (2x₀, 2x₁, |x|² - 1) / (1 + |x|²)`, `Σₐ ∂ᵢuₐ ∂ⱼuₐ = 4 δᵢⱼ / (1 + |x|²)² = e^{2w} δᵢⱼ` with
`w = log 2 - log (1 + |x|²)`: the sum of the tensors `duₐ ⊗ duₐ` is the conformal metric. -/
theorem sum_duTensor_sphereChart :
    ∑ a, duTensor (sphereChart a) = conformalMetric sphereFactor := by
  have h0 : ContDiff ℝ ∞ fun x : Plane => x 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun x : Plane => x 1 := by fun_prop
  funext i j q
  have hq := D_ne q
  have he : Real.exp (2 * sphereFactor q) = (2 / (1 + (q 0 ^ 2 + q 1 ^ 2))) ^ 2 := by
    rw [two_mul, Real.exp_add, exp_sphereFactor]
    ring
  simp only [Finset.sum_apply, Fin.sum_univ_three, duTensor, sphereChart_zero, sphereChart_one,
    sphereChart_two, conformalMetric, he]
  simp (disch := first | fun_prop | exact D_ne) only [pd_div, pd_mul, pd_sub, pd_add, pd_const,
    pd_sq h0, pd_sq h1, pd_coord]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- **The round sphere has curvature one.** For `w = log 2 - log (1 + |x|²)`,
`Δ₀ w = -4 / (1 + |x|²)²` and `e^{-2w} = (1 + |x|²)² / 4`, so `K = -e^{-2w} Δ₀ w = 1`. -/
theorem gaussCurvature_sphereFactor : gaussCurvature sphereFactor = fun _ => 1 := by
  funext q
  have hq := D_ne q
  have he : Real.exp (-2 * sphereFactor q) = ((1 + (q 0 ^ 2 + q 1 ^ 2)) / 2) ^ 2 := by
    rw [show -2 * sphereFactor q = -(sphereFactor q + sphereFactor q) by ring, Real.exp_neg,
      Real.exp_add, exp_sphereFactor]
    field_simp
  simp only [gaussCurvature, pd_sphereFactor, Fin.sum_univ_two, he]
  simp (disch := first | fun_prop | exact D_ne) only [pd_div, pd_neg, pd_mul, pd_const, pd_coord,
    hD]
  simp
  field_simp
  ring

/-- **`Σₐ 𝒦_g(duₐ ⊗ duₐ) = -1` on the round sphere.** By additivity the sum is `𝒦_g(g)`, which is
`-K = -1` by `curvatureVariation_conformalMetric` and `gaussCurvature_sphereFactor`. -/
theorem sum_curvatureVariation_sphereChart :
    ∑ a, curvatureVariation sphereFactor (duTensor (sphereChart a)) = fun _ => -1 := by
  have hs : ∀ a ∈ (Finset.univ : Finset (Fin 3)), ∀ i j,
      ContDiff ℝ ∞ (duTensor (sphereChart a) i j) := fun a _ i j =>
    (contDiff_pd (contDiff_sphereChart a)).mul (contDiff_pd (contDiff_sphereChart a))
  rw [← curvatureVariation_sum Finset.univ contDiff_sphereFactor hs, sum_duTensor_sphereChart,
    curvatureVariation_conformalMetric contDiff_sphereFactor, gaussCurvature_sphereFactor]
  funext q
  simp

/-- **The Hessian form of the trace check.** On the round sphere in stereographic coordinates,
`Σₐ [det_g Hess_g uₐ - K |∇uₐ|²_g] = -1` at every point. Each summand is `𝒦_g(duₐ ⊗ duₐ)` by
`curvatureVariation_duTensor`, and the sum of those is `-1`. -/
theorem sum_detHessian_sphereChart (q : Plane) :
    ∑ a, (detHessian sphereFactor (sphereChart a) q -
      gaussCurvature sphereFactor q * gradNormSq sphereFactor (sphereChart a) q) = -1 := by
  have h := congrFun sum_curvatureVariation_sphereChart q
  rw [Finset.sum_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ =>
    (curvatureVariation_duTensor (contDiff_sphereChart a) contDiff_sphereFactor q).symm
end Sphere

end RicciFlow.Geometry.ConformalPlane
