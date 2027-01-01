/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The Laplacian of the squared distance to a point

Source: Differential Geometry Stacks Project, Mean Curvature Flow, heat-balls/coordinates
("Where does twice the dimension come from?", #time).

Let `F : D → E` be an immersion of a coordinate domain `D` (a real vector space of dimension
`m = finrank ℝ D`) into a real inner product space `E`, let `x ∈ D`, `p ∈ E`, and put
`u(y) = |F(y) - p|²`, the squared distance to `p`. Fix a basis `b` of `D`, let
`gᵢⱼ = ⟨dF bᵢ, dF bⱼ⟩` be the induced metric (`gram`) and let `H = Σᵢⱼ (g⁻¹)ⁱʲ A(bᵢ, bⱼ)` be the
mean curvature vector (`meanCurvatureVector`; a trace, with no factor `1/m`).

The coordinate Laplacian with coefficients `Γᵢⱼˡ` is
`Δ u = Σᵢⱼ (g⁻¹)ⁱʲ (∂ᵢⱼu − Σₗ Γᵢⱼˡ ∂ₗu)` (`coordLaplacian`). With `Γ` the Christoffel symbols of
`g` it is the Laplace–Beltrami operator `Δ_g`, and `Δ_g F = H` (mcf Q3, proved as
`laplaceBeltrami_self_eq_meanCurvatureVector` on the related development,
the related development, not imported here). This module takes `Δ_g F = H` as a hypothesis, so `Γ` is an
arbitrary array of coefficients.

* `coordLaplacian_sqDist_eq`: if `F` is `C²` at `x` and `dF_x` is injective, then for every `Γ`,
  `Δ u = 2m + 2⟨F - p, Δ F⟩`. Proof: `∂ᵢⱼu = 2gᵢⱼ + 2⟨F - p, ∂ᵢⱼF⟩` and `∂ₗu = 2⟨F - p, ∂ₗF⟩`,
  so `Δ u = 2 Σᵢⱼ (g⁻¹)ⁱʲ gᵢⱼ + 2⟨F - p, Δ F⟩`, and `Σᵢⱼ (g⁻¹)ⁱʲ gᵢⱼ = tr(g⁻¹ g) = m`.
  Injectivity is what makes `g` invertible; without it Mathlib's `g⁻¹ = 0` and the `2m` is lost.
  No `[FiniteDimensional ℝ D]` is needed, since the finite basis suffices; the frozen type with
  that instance is a typed test in the checks.
* `coordLaplacian_sqDist`: if moreover `Δ F = H`, then `Δ_g |F - p|² = 2m + 2⟨F - p, H⟩`.
  This is where "twice the dimension" comes from.
* `heat_sqDist` (page #time): for a family `F(·, t)` with `∂ₜF = H + dF(W)` at fixed labels, the
  function `|F - p|² + 2mt` solves `(∂ₜ − Δ_g − d(·)(W)) (|F - p|² + 2mt) = 0` at `(x, t)`. The
  time derivative is taken at the fixed label `x`; the trace and `H` are those of `F(·, t)`.

Example: for the unit circle `θ ↦ e^{iθ}` in `ℂ` and `p = 0`, `u ≡ 1`, so `Δ u = 0` and the
identity gives `⟨F, H⟩ = −1`: the curvature vector `H = −F` points to the centre.
-/

namespace RicciFlow.MeanCurvatureFlow.LaplacianSqDist

open Module RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

section Helpers

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coordinate Laplacian `Σᵢⱼ (g⁻¹)ⁱʲ (∂ᵢⱼu − Σₗ Γᵢⱼˡ ∂ₗu)` at `x`, for a map `u : D → V`
(componentwise if `V` is a vector space), a matrix `g` (the metric; `g⁻¹` is Mathlib's inverse,
`0` if `g` is singular), coefficients `Γ i j l = Γᵢⱼˡ` and a basis `b`, where
`∂ᵢⱼu = D²u(x)(bᵢ, bⱼ)` and `∂ₗu = du_x(bₗ)`. With `g` the induced metric of `F` and `Γ` its
Christoffel symbols this is the Laplace–Beltrami operator `Δ_g u` (analyst's sign: `u''` on a
unit-speed line). -/
noncomputable def coordLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Matrix ι ι ℝ) (Γ : ι → ι → ι → ℝ)
    (u : D → V) (x : D) (b : Basis ι ℝ D) : V :=
  ∑ i, ∑ j, g⁻¹ i j •
    (fderiv ℝ (fderiv ℝ u) x (b i) (b j) - ∑ l, Γ i j l • fderiv ℝ u x (b l))

/-- First derivative of `u = |F - p|²`: `du_y(w) = 2⟨F(y) - p, dF_y w⟩`, where `F` is
differentiable at `y`. -/
theorem fderiv_sqDist_apply {F : D → E} {y : D} (hF : DifferentiableAt ℝ F y) (p : E) (w : D) :
    fderiv ℝ (fun z => ‖F z - p‖ ^ 2) y w = 2 * @inner ℝ E _ (F y - p) (fderiv ℝ F y w) := by
  rw [(hF.hasFDerivAt.sub_const p).norm_sq.fderiv]
  simp [inner_sub_left]

/-- Second derivative of `u = |F - p|²` at `x`, for `F` `C²` at `x`:
`D²u(x)(v, w) = 2(⟨dF v, dF w⟩ + ⟨F(x) - p, D²F(x)(v, w)⟩)`. -/
theorem hessian_sqDist_apply {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x) (p : E) (v w : D) :
    fderiv ℝ (fderiv ℝ (fun z => ‖F z - p‖ ^ 2)) x v w =
      2 * (@inner ℝ E _ (fderiv ℝ F x v) (fderiv ℝ F x w) +
        @inner ℝ E _ (F x - p) (fderiv ℝ (fderiv ℝ F) x v w)) := by
  have hev : ∀ᶠ y in nhds x, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu : ContDiffAt ℝ 2 (fun z => ‖F z - p‖ ^ 2) x := (hF.sub contDiffAt_const).norm_sq ℝ
  have hud : DifferentiableAt ℝ (fderiv ℝ (fun z => ‖F z - p‖ ^ 2)) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF1 : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  have hdw : DifferentiableAt ℝ (fun y => fderiv ℝ F y w) x :=
    hd.clm_apply (differentiableAt_const _)
  have key : fderiv ℝ (fun y => fderiv ℝ (fun z => ‖F z - p‖ ^ 2) y w) x v =
      fderiv ℝ (fderiv ℝ (fun z => ‖F z - p‖ ^ 2)) x v w := by
    rw [fderiv_clm_apply hud (differentiableAt_const _)]
    simp
  have hdw' : fderiv ℝ (fun y => fderiv ℝ F y w) x v = fderiv ℝ (fderiv ℝ F) x v w := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have heq : (fun y => fderiv ℝ (fun z => ‖F z - p‖ ^ 2) y w) =ᶠ[nhds x]
      fun y => 2 * @inner ℝ E _ (F y - p) (fderiv ℝ F y w) :=
    hev.mono fun y hy => fderiv_sqDist_apply hy p w
  rw [← key, heq.fderiv_eq, fderiv_const_mul ((hF1.sub_const p).inner ℝ hdw),
    smul_apply, fderiv_inner_apply (𝕜 := ℝ) (hF1.sub_const p) hdw, hdw',
    fderiv_sub_const]
  simp [add_comm]

/-- If `dF_x` is injective, the Gram matrix `g` is invertible and `Σᵢⱼ (g⁻¹)ⁱʲ gᵢⱼ = tr(g⁻¹g)`
equals `m = dim D` (`g` is symmetric). -/
theorem sum_inv_gram_mul_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {F : D → E} {x : D}
    (hinj : Function.Injective (fderiv ℝ F x)) (b : Basis ι ℝ D) :
    ∑ i, ∑ j, (gram F x b)⁻¹ i j * gram F x b i j = (finrank ℝ D : ℝ) := by
  have hli : LinearIndependent ℝ (fun k => fderiv ℝ F x (b k)) :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  have hGg : Matrix.gram ℝ (fun k => fderiv ℝ F x (b k)) = gram F x b := by
    ext p q
    simp [Matrix.gram_apply, gram]
  have hGu : IsUnit (gram F x b).det := by
    rw [← hGg]
    exact (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli).isUnit
  have hs : ∀ i j, gram F x b i j = gram F x b j i := fun i j => real_inner_comm _ _
  calc ∑ i, ∑ j, (gram F x b)⁻¹ i j * gram F x b i j
      = ((gram F x b)⁻¹ * gram F x b).trace := by
        simp [Matrix.trace, Matrix.mul_apply, hs]
    _ = (finrank ℝ D : ℝ) := by
        rw [Matrix.nonsing_inv_mul _ hGu, Matrix.trace_one, finrank_eq_card_basis b]

end Helpers

/-- **Laplacian of the squared distance, general coefficients, for any finite basis.** Let `F`
be `C²` at `x` with `dF_x` injective, `u = |F - p|²` and `m = finrank ℝ D`. For any finite basis
`b` and any coefficients `Γ`, `Δ u(x) = 2m + 2⟨F(x) - p, Δ F(x)⟩`, both Laplacians taken with the
induced metric `g` and the same `Γ`. `C²` gives the Hessian of `u` (`hessian_sqDist_apply`);
injectivity makes `g` invertible, so the metric term traces to `tr(g⁻¹g) = m`.

No instance `[FiniteDimensional ℝ D]` is needed: a basis indexed by a finite type already makes
`D` finite-dimensional. (The frozen target of #268 carried the instance; it is kept as a typed
test in the checks, derived from this more general lemma.) -/
theorem coordLaplacian_sqDist_eq {D E : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D}
    (hF : ContDiffAt ℝ 2 F x) (hinj : Function.Injective (fderiv ℝ F x)) (b : Basis ι ℝ D)
    (Γ : ι → ι → ι → ℝ) (p : E) :
    coordLaplacian (gram F x b) Γ (fun y => ‖F y - p‖ ^ 2) x b =
      2 * (finrank ℝ D : ℝ) +
        2 * @inner ℝ E _ (F x - p) (coordLaplacian (gram F x b) Γ F x b) := by
  have hF1 : DifferentiableAt ℝ F x := hF.differentiableAt (by norm_num)
  simp only [coordLaplacian, hessian_sqDist_apply hF, fderiv_sqDist_apply hF1, inner_sum,
    inner_smul_right, inner_sub_right]
  rw [← sum_inv_gram_mul_gram hinj b, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ∑ l, Γ i j l • (2 * @inner ℝ E _ (F x - p) (fderiv ℝ F x (b l))) =
      2 * ∑ l, Γ i j l * @inner ℝ E _ (F x - p) (fderiv ℝ F x (b l)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_eq_mul]; ring
  rw [h2, smul_eq_mul]
  simp only [gram]
  ring

/-- **`Δ_g |F - p|² = 2m + 2⟨F - p, H⟩`.** Here `H` is the mean curvature vector (trace of the
second fundamental form, no factor `1/m`), `m = finrank ℝ D`, `F` is `C²` at `x` and `dF_x` is
injective. The hypothesis `Δ F = H` holds when `Γ` is the Christoffel symbol array of `g` (mcf Q3,
the related development); it is the only place `H` enters. For a round circle about `p` this reads
`0 = 2 + 2⟨F - p, H⟩`. -/
theorem coordLaplacian_sqDist {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {F : D → E} {x : D}
    (hF : ContDiffAt ℝ 2 F x) (hinj : Function.Injective (fderiv ℝ F x)) (b : Basis ι ℝ D)
    (Γ : ι → ι → ι → ℝ) (p : E)
    (hΔ : coordLaplacian (gram F x b) Γ F x b = meanCurvatureVector F x b) :
    coordLaplacian (gram F x b) Γ (fun y => ‖F y - p‖ ^ 2) x b =
      2 * (finrank ℝ D : ℝ) + 2 * @inner ℝ E _ (F x - p) (meanCurvatureVector F x b) := by
  rw [coordLaplacian_sqDist_eq hF hinj b Γ p, hΔ]

/-- **The heat equation for `|F - p|² + 2mt` along mean curvature flow with drift.** Let
`F : ℝ → D → E`, fix a label `x` and a time `t`. Assume `F(·, t)` is `C²` at `x` with injective
differential, `Δ F(·, t) = H` at `x` (Q3, with `Γ` the Christoffel symbols), and the flow law at
the fixed label: `∂ₜF(x, t) = H + dF(W)` for a tangential drift `W ∈ D`. Then
`∂ₜv − Δ v − dv(W) = 0` at `(x, t)` for `v = |F - p|² + 2mt`: the `2m` from the Laplacian is
balanced by `∂ₜ(2mt)`, the `2⟨F - p, H⟩` terms cancel, and `dv(W) = 2⟨F - p, dF W⟩` cancels the
drift. -/
theorem heat_sqDist {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {F : ℝ → D → E} {t : ℝ} {x : D}
    (hF : ContDiffAt ℝ 2 (F t) x) (hinj : Function.Injective (fderiv ℝ (F t) x))
    (b : Basis ι ℝ D) (Γ : ι → ι → ι → ℝ) (p : E) (W : D)
    (hΔ : coordLaplacian (gram (F t) x b) Γ (F t) x b = meanCurvatureVector (F t) x b)
    (hflow : HasDerivAt (fun s => F s x)
      (meanCurvatureVector (F t) x b + fderiv ℝ (F t) x W) t) :
    deriv (fun s => ‖F s x - p‖ ^ 2 + 2 * (finrank ℝ D : ℝ) * s) t -
        coordLaplacian (gram (F t) x b) Γ
          (fun y => ‖F t y - p‖ ^ 2 + 2 * (finrank ℝ D : ℝ) * t) x b -
        fderiv ℝ (fun y => ‖F t y - p‖ ^ 2 + 2 * (finrank ℝ D : ℝ) * t) x W = 0 := by
  have hc : fderiv ℝ (fun y => ‖F t y - p‖ ^ 2 + 2 * (finrank ℝ D : ℝ) * t) =
      fderiv ℝ (fun y => ‖F t y - p‖ ^ 2) := funext fun y => fderiv_add_const _
  have hL : coordLaplacian (gram (F t) x b) Γ
      (fun y => ‖F t y - p‖ ^ 2 + 2 * (finrank ℝ D : ℝ) * t) x b =
        coordLaplacian (gram (F t) x b) Γ (fun y => ‖F t y - p‖ ^ 2) x b := by
    unfold coordLaplacian
    rw [hc]
  have hdt : HasDerivAt (fun s => ‖F s x - p‖ ^ 2 + 2 * (finrank ℝ D : ℝ) * s)
      (2 * @inner ℝ E _ (F t x - p) (meanCurvatureVector (F t) x b + fderiv ℝ (F t) x W) +
        2 * (finrank ℝ D : ℝ) * 1) t :=
    ((hflow.sub_const p).norm_sq).add ((hasDerivAt_id' t).const_mul _)
  rw [hdt.deriv, hL, coordLaplacian_sqDist hF hinj b Γ p hΔ, hc,
    fderiv_sqDist_apply (hF.differentiableAt (by norm_num)), inner_add_right]
  ring

end RicciFlow.MeanCurvatureFlow.LaplacianSqDist
