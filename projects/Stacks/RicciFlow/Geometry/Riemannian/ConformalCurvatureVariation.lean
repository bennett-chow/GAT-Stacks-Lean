/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The curvature variation of `du ⊗ du` in conformal coordinates

Let `g = e^{2w}(dx² + dy²)` on the plane, with Gauss curvature `K = -e^{-2w} Δ₀ w`. For a
symmetric 2-tensor `b` put

  `2 𝒦_g(b) = ∇ⁱ∇ʲ bᵢⱼ - Δ_g (tr_g b) - K tr_g b`.

We prove, for smooth `u` and `w`, the pointwise identity

  `𝒦_g(du ⊗ du) = det_g (Hess_g u) - K |∇u|²_g`.

Every operator is the actual covariant one, written in the coordinates `x⁰, x¹` from the
Christoffel symbols `Γᵏᵢⱼ = δᵏᵢ ∂ⱼw + δᵏⱼ ∂ᵢw - δᵢⱼ ∂ᵏw` of `g`, and every derivative is a
genuine Fréchet derivative. The identity uses the product rule, the symmetry of second and
third partial derivatives, and the sign of the curvature term from commuting derivatives; the
two `⟨∇Δu, ∇u⟩` terms cancel and the curvature terms add.

This is a coordinate calculation. The existence of isothermal coordinates, the identification
of `𝒦_g` with a derivative of the metric, and Hölder estimates are not part of it.
-/

namespace RicciFlow.Geometry.ConformalPlane

open Filter Set Metric
open scoped ContDiff Topology

/-- The coordinate plane. -/
abbrev Plane := Fin 2 → ℝ

/-- The coordinate partial derivative `∂ᵢ f`. -/
noncomputable def pd (i : Fin 2) (f : Plane → ℝ) : Plane → ℝ :=
  fun q => fderiv ℝ f q (Pi.single i 1)

/-- The Christoffel symbols `Γᵏᵢⱼ` of the conformal metric `e^{2w} δ`. -/
noncomputable def christoffel (w : Plane → ℝ) (k i j : Fin 2) : Plane → ℝ := fun q =>
  (if k = i then pd j w q else 0) + (if k = j then pd i w q else 0) -
    (if i = j then pd k w q else 0)

/-- The covariant divergence `(div b)ⱼ = gⁱᵏ ∇ₖ bᵢⱼ` of a 2-tensor with components `bᵢⱼ`,
where `∇ₖ bᵢⱼ = ∂ₖ bᵢⱼ - Γˡₖᵢ bₗⱼ - Γˡₖⱼ bᵢₗ` and `gⁱᵏ = e^{-2w} δⁱᵏ`. -/
noncomputable def divTensor (w : Plane → ℝ) (b : Fin 2 → Fin 2 → Plane → ℝ) (j : Fin 2) :
    Plane → ℝ := fun q =>
  Real.exp (-2 * w q) * ∑ i, (pd i (b i j) q - ∑ l, christoffel w l i i q * b l j q -
    ∑ l, christoffel w l i j q * b i l q)

/-- The covariant divergence `div α = gʲᵏ ∇ₖ αⱼ` of a 1-form with components `αⱼ`, where
`∇ₖ αⱼ = ∂ₖ αⱼ - Γˡₖⱼ αₗ`. -/
noncomputable def divForm (w : Plane → ℝ) (α : Fin 2 → Plane → ℝ) : Plane → ℝ := fun q =>
  Real.exp (-2 * w q) * ∑ j, (pd j (α j) q - ∑ l, christoffel w l j j q * α l q)

/-- The Laplace–Beltrami operator `Δ_g φ = div (dφ)`. -/
noncomputable def laplacian (w : Plane → ℝ) (φ : Plane → ℝ) : Plane → ℝ :=
  divForm w (fun j => pd j φ)

/-- The trace `tr_g b = gⁱʲ bᵢⱼ`. -/
noncomputable def trace (w : Plane → ℝ) (b : Fin 2 → Fin 2 → Plane → ℝ) : Plane → ℝ :=
  fun q => Real.exp (-2 * w q) * ∑ i, b i i q

/-- The Gauss curvature `K = -e^{-2w} Δ₀ w` of `e^{2w} δ`. -/
noncomputable def gaussCurvature (w : Plane → ℝ) : Plane → ℝ :=
  fun q => -(Real.exp (-2 * w q) * ∑ i, pd i (pd i w) q)

/-- The covariant Hessian `∇ᵢ∇ⱼ u = ∂ᵢ∂ⱼ u - Γᵏᵢⱼ ∂ₖ u`. -/
noncomputable def hessian (w u : Plane → ℝ) (i j : Fin 2) : Plane → ℝ := fun q =>
  pd i (pd j u) q - ∑ k, christoffel w k i j q * pd k u q

/-- `det_g (Hess_g u) = e^{-4w} det (∇ᵢ∇ⱼ u)`. -/
noncomputable def detHessian (w u : Plane → ℝ) : Plane → ℝ := fun q =>
  Real.exp (-4 * w q) * (hessian w u 0 0 q * hessian w u 1 1 q -
    hessian w u 0 1 q * hessian w u 1 0 q)

/-- `|∇u|²_g = gⁱʲ ∂ᵢu ∂ⱼu`. -/
noncomputable def gradNormSq (w u : Plane → ℝ) : Plane → ℝ :=
  fun q => Real.exp (-2 * w q) * ∑ i, pd i u q ^ 2

/-- The tensor `du ⊗ du`, with components `∂ᵢu ∂ⱼu`. -/
noncomputable def duTensor (u : Plane → ℝ) : Fin 2 → Fin 2 → Plane → ℝ :=
  fun i j q => pd i u q * pd j u q

/-- The operator `𝒦_g(b) = (∇ⁱ∇ʲ bᵢⱼ - Δ_g tr_g b - K tr_g b) / 2`. -/
noncomputable def curvatureVariation (w : Plane → ℝ) (b : Fin 2 → Fin 2 → Plane → ℝ) :
    Plane → ℝ := fun q =>
  (divForm w (divTensor w b) q - laplacian w (trace w b) q -
    gaussCurvature w q * trace w b q) / 2

/-! ### Calculus of coordinate partial derivatives -/

section Calculus

variable {f g : Plane → ℝ} {i j : Fin 2}

/-- Partial derivatives of smooth functions are smooth. -/
@[fun_prop]
theorem contDiff_pd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pd i f) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private theorem diff (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

/-- Sum rule for `∂ᵢ`. -/
theorem pd_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pd i (fun q => f q + g q) = fun q => pd i f q + pd i g q := by
  funext q
  simp only [pd]
  rw [show (fun q => f q + g q) = f + g from rfl,
    ((diff hf q).hasFDerivAt.add (diff hg q).hasFDerivAt).fderiv]
  simp

/-- Difference rule for `∂ᵢ`. -/
theorem pd_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pd i (fun q => f q - g q) = fun q => pd i f q - pd i g q := by
  funext q
  simp only [pd]
  rw [show (fun q => f q - g q) = f - g from rfl,
    ((diff hf q).hasFDerivAt.sub (diff hg q).hasFDerivAt).fderiv]
  simp

/-- `∂ᵢ` of a negative. -/
theorem pd_neg (hf : ContDiff ℝ ∞ f) :
    pd i (fun q => -f q) = fun q => -pd i f q := by
  funext q
  simp only [pd]
  rw [show (fun q => -f q) = -f from rfl,
    (diff hf q).hasFDerivAt.neg.fderiv]
  simp

/-- Product rule for `∂ᵢ`. -/
theorem pd_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pd i (fun q => f q * g q) = fun q => f q * pd i g q + pd i f q * g q := by
  funext q
  simp only [pd]
  rw [show (fun q => f q * g q) = f * g from rfl,
    ((diff hf q).hasFDerivAt.mul (diff hg q).hasFDerivAt).fderiv]
  simp
  ring

/-- `∂ᵢ` of a constant vanishes. -/
theorem pd_const (c : ℝ) : pd i (fun _ => c) = fun _ => 0 := by
  funext q; simp [pd]

/-- Chain rule for `∂ᵢ exp f`. -/
theorem pd_exp (hf : ContDiff ℝ ∞ f) :
    pd i (fun q => Real.exp (f q)) = fun q => Real.exp (f q) * pd i f q := by
  funext q; simp [pd, ((diff hf) q).hasFDerivAt.exp.fderiv]

/-- Symmetry of mixed partial derivatives. -/
theorem pd_comm (hf : ContDiff ℝ ∞ f) : pd i (pd j f) = pd j (pd i f) := by
  funext q
  have hs := (hf.contDiffAt (x := q)).isSymmSndFDerivAt (n := ∞) (by simp)
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) q :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) q
  simp only [pd]
  change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) q _ =
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) q _
  rw [fderiv_clm_apply h1 (differentiableAt_const _),
    fderiv_clm_apply h1 (differentiableAt_const _)]
  simpa using hs (Pi.single i 1) (Pi.single j 1)

end Calculus

/-! ### The identity -/

/-- **Curvature variation of `du ⊗ du`.** For smooth `u` and `w` on the plane and the metric
`g = e^{2w}(dx² + dy²)` with Gauss curvature `K = -e^{-2w} Δ₀ w`, the actual covariant
operator `2𝒦_g(b) = ∇ⁱ∇ʲ bᵢⱼ - Δ_g tr_g b - K tr_g b` satisfies
`𝒦_g(du ⊗ du) = det_g (Hess_g u) - K |∇u|²_g` at every point. -/
theorem curvatureVariation_duTensor {u w : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (q : Plane) :
    curvatureVariation w (duTensor u) q =
      detHessian w u q - gaussCurvature w q * gradNormSq w u q := by
  have c1 : pd 1 (pd 0 u) = pd 0 (pd 1 u) := pd_comm hu
  have c2 : pd 1 (pd 0 (pd 0 u)) = pd 0 (pd 0 (pd 1 u)) := by
    rw [pd_comm (contDiff_pd hu), c1]
  have c3 : pd 1 (pd 0 (pd 1 u)) = pd 0 (pd 1 (pd 1 u)) := pd_comm (contDiff_pd hu)
  have cw : pd 1 (pd 0 w) = pd 0 (pd 1 w) := pd_comm hw
  have he : Real.exp (-4 * w q) = Real.exp (-2 * w q) * Real.exp (-2 * w q) := by
    rw [← Real.exp_add]; ring_nf
  unfold curvatureVariation laplacian divForm divTensor trace gaussCurvature duTensor detHessian
    hessian gradNormSq christoffel
  simp only [Fin.sum_univ_two, Fin.isValue]
  simp (disch := fun_prop) only [pd_add, pd_sub, pd_mul, pd_neg, pd_exp, pd_const,
    zero_ne_one, one_ne_zero, add_zero, zero_add, sub_zero, ite_true, ite_false]
  simp only [c1, c2, c3, cw, he]
  ring

/-! ### Locality and the version on an open set -/

section Locality

variable {x : Plane}

private theorem pd_congr {f g : Plane → ℝ} (h : f =ᶠ[𝓝 x] g) (i : Fin 2) :
    pd i f =ᶠ[𝓝 x] pd i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun y hy => by simp only [pd, hy]

private theorem christoffel_congr {w w' : Plane → ℝ} (h : w =ᶠ[𝓝 x] w') :
    ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel w k i j y = christoffel w' k i j y := by
  filter_upwards [eventually_all.2 fun i => pd_congr h i] with y hy k i j
  simp only [christoffel, hy]

private theorem divTensor_congr {w w' : Plane → ℝ} {b b' : Fin 2 → Fin 2 → Plane → ℝ}
    (hw : w =ᶠ[𝓝 x] w') (hb : ∀ i j, b i j =ᶠ[𝓝 x] b' i j) :
    ∀ᶠ y in 𝓝 x, ∀ j, divTensor w b j y = divTensor w' b' j y := by
  filter_upwards [hw, christoffel_congr hw, eventually_all.2 fun i => eventually_all.2 fun j =>
    hb i j, eventually_all.2 fun l => eventually_all.2 fun i => eventually_all.2 fun j =>
    pd_congr (hb i j) l] with y h1 h2 h3 h4 j
  simp only [divTensor, h1, h2, h3, h4]

private theorem divForm_congr {w w' : Plane → ℝ} {α α' : Fin 2 → Plane → ℝ}
    (hw : w =ᶠ[𝓝 x] w') (hα : ∀ j, α j =ᶠ[𝓝 x] α' j) :
    ∀ᶠ y in 𝓝 x, divForm w α y = divForm w' α' y := by
  filter_upwards [hw, christoffel_congr hw, eventually_all.2 hα,
    eventually_all.2 fun l => eventually_all.2 fun j => pd_congr (hα j) l] with y h1 h2 h3 h4
  simp only [divForm, h1, h2, h3, h4]

private theorem trace_congr {w w' : Plane → ℝ} {b b' : Fin 2 → Fin 2 → Plane → ℝ}
    (hw : w =ᶠ[𝓝 x] w') (hb : ∀ i j, b i j =ᶠ[𝓝 x] b' i j) :
    trace w b =ᶠ[𝓝 x] trace w' b' := by
  filter_upwards [hw, eventually_all.2 fun i => hb i i] with y h1 h2
  simp only [trace, h1, h2]

private theorem curvatureVariation_congr {w w' : Plane → ℝ} {b b' : Fin 2 → Fin 2 → Plane → ℝ}
    (hw : w =ᶠ[𝓝 x] w') (hb : ∀ i j, b i j =ᶠ[𝓝 x] b' i j) :
    curvatureVariation w b x = curvatureVariation w' b' x := by
  have hd := divTensor_congr hw hb
  have hdiv := divForm_congr hw (α := divTensor w b) (α' := divTensor w' b') fun j =>
    hd.mono fun y hy => hy j
  have ht := trace_congr hw hb
  have hl := divForm_congr hw (α := fun j => pd j (trace w b))
    (α' := fun j => pd j (trace w' b')) fun j => pd_congr ht j
  have hK : gaussCurvature w =ᶠ[𝓝 x] gaussCurvature w' := by
    filter_upwards [hw, eventually_all.2 fun i => pd_congr (pd_congr hw i) i] with y h1 h2
    simp only [gaussCurvature, h1, h2]
  simp only [curvatureVariation, laplacian, hdiv.self_of_nhds, hl.self_of_nhds, hK.eq_of_nhds,
    ht.eq_of_nhds]

private theorem rhs_congr {u u' w w' : Plane → ℝ} (hu : u =ᶠ[𝓝 x] u') (hw : w =ᶠ[𝓝 x] w') :
    detHessian w u x - gaussCurvature w x * gradNormSq w u x =
      detHessian w' u' x - gaussCurvature w' x * gradNormSq w' u' x := by
  have h1 := christoffel_congr hw
  have h2 := eventually_all.2 fun i => pd_congr hu i
  have h3 := eventually_all.2 fun i => eventually_all.2 fun j => pd_congr (pd_congr hu j) i
  have h4 := eventually_all.2 fun i => pd_congr (pd_congr hw i) i
  simp only [detHessian, hessian, gaussCurvature, gradNormSq, hw.eq_of_nhds, h1.self_of_nhds,
    h2.self_of_nhds, h3.self_of_nhds, h4.self_of_nhds]

/-- A function smooth on an open set agrees near each of its points with a smooth function
on the whole plane. -/
private theorem exists_contDiff_eventuallyEq {U : Set Plane} {f : Plane → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => χ y * f y, contDiff_iff_contDiffAt.2 fun y => ?_, ?_⟩
  · by_cases hy : y ∈ U
    · exact χ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · have hχ : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro hy'
        exact hy (hrU (Metric.closedBall_subset_ball (show r / 2 < r by linarith) hy'))
      rw [notMem_tsupport_iff_eventuallyEq] at hχ
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hχ.mono fun z hz => by simp [hz])
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

/-- **Curvature variation of `du ⊗ du` on an open set.** The identity of
`curvatureVariation_duTensor` for `u` and `w` smooth on an open subset `U` of the plane, at
every point of `U`. -/
theorem curvatureVariation_duTensor_of_contDiffOn {U : Set Plane} {u w : Plane → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U) (hq : x ∈ U) :
    curvatureVariation w (duTensor u) x =
      detHessian w u x - gaussCurvature w x * gradNormSq w u x := by
  obtain ⟨u', hu', huu⟩ := exists_contDiff_eventuallyEq hU hu hq
  obtain ⟨w', hw', hww⟩ := exists_contDiff_eventuallyEq hU hw hq
  have hb : ∀ i j, duTensor u' i j =ᶠ[𝓝 x] duTensor u i j := fun i j => by
    filter_upwards [pd_congr huu i, pd_congr huu j] with y h1 h2
    simp only [duTensor, h1, h2]
  rw [← curvatureVariation_congr hww hb, ← rhs_congr huu hww]
  exact curvatureVariation_duTensor hu' hw' x

end Locality

end RicciFlow.Geometry.ConformalPlane
