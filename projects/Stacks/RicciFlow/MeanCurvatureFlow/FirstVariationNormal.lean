/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The first variation integrand of a normal variation is `-⟨V, H⟩`

Source: Differential Geometry Stacks Project (ricciflow.org), Minimal Submanifolds,
sections "mean curvature", "trace" and "variation".

Let `F : D → E` be a map from a finite-dimensional real normed space `D` (coordinates) into a
real inner product space `E` (flat ambient space), and let `V : D → E` be a vector field along
`F`. Fix a point `x` and a basis `b` of `D`. Write `gᵢⱼ = ⟨dF bᵢ, dF bⱼ⟩` for the induced metric,
`A(u, v)` for the normal part of `D²F(x)(u, v)` (the second fundamental form) and
`H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)` for the mean curvature vector (a trace, with no factor `1/m`); these
are the objects of `RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`.

For an immersion `F` (`dF` injective), the variation `F + tV` has first variation of area with
integrand `√det g · Σᵢⱼ (g⁻¹)ᵢⱼ ⟨dF bᵢ, dV bⱼ⟩`, the tangential divergence of `V` times the area
element. The rank assumption matters: for `F = 0` and `V(y) = y` on `ℝ`, `V` is normal to the
zero range everywhere and both contractions vanish, but the length density `|t|` of `F + tV` has
no derivative at `t = 0`. The identity below is pointwise algebra; the integrated area formula
is a separate statement (#191).
In matrix form, with `D` the matrix of `dF` and `E` that of `dV`, the sum is
`tr ((DᵀD)⁻¹ DᵀE)`; this is the integrand of
`RicciFlow.MeasureTheory.FirstVariationIntegral`.

**Theorem.** Suppose `F` is `C²` at `x`, `V` is differentiable at `x`, and `V` is normal near `x`:
`V(y) ⟂ range dF_y` for all `y` near `x`. Then
`Σᵢⱼ (g⁻¹)ᵢⱼ ⟨dF bᵢ, dV bⱼ⟩ = -⟨V(x), H(x)⟩`.

*Proof.* For fixed `u`, the function `y ↦ ⟨dF_y u, V(y)⟩` vanishes near `x`, because `V(y)` is
normal there. Its derivative at `x` in the direction `v` is therefore zero, and the product rule
gives `⟨D²F(x)(v, u), V(x)⟩ + ⟨dF u, dV v⟩ = 0`. Second derivatives are symmetric since `F` is
`C²`, and `V(x)` is normal, so the tangential part of `D²F(x)(u, v)` pairs to zero with `V(x)`:
`⟨dF u, dV v⟩ = -⟨V(x), A(u, v)⟩`. Multiply by `(g⁻¹)ᵢⱼ` and sum.

The identity needs normality on a neighbourhood, not only at `x`: the derivative of the
constraint is what produces the second fundamental form. For a tangential field it fails: on
the unit circle `F(θ) = e^{iθ}` with `V(θ) = θ F'(θ)`, at `θ = 0` the left side is `1` and the
right side is `0`, since `V(0) = 0` (see `checks/FirstVariationNormalChecks.lean`).
No injectivity of `dF_x` is used; when `g` is singular both sides are computed with Mathlib's junk
inverse, which is `0`.
-/

namespace RicciFlow.MeanCurvatureFlow.FirstVariationNormal

open Module Filter Topology RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
open scoped InnerProductSpace

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pointwise identity behind the first variation of a normal variation: if `F` is `C²` at
`x`, `V` is differentiable at `x` and `V(y) ⟂ range dF_y` for `y` near `x`, then
`⟨dF_x u, dV_x v⟩ = -⟨V(x), A(u, v)⟩`, where `A` is the second fundamental form.
Normality near `x` makes `y ↦ ⟨dF_y u, V(y)⟩` vanish near `x`, so its derivative vanishes;
`C²` gives the symmetry `D²F(v, u) = D²F(u, v)`; normality at `x` removes the tangential part. -/
theorem inner_fderiv_fderiv_eq_neg_inner_secondFundamentalForm {F V : D → E} {x : D}
    (hF : ContDiffAt ℝ 2 F x) (hV : DifferentiableAt ℝ V x)
    (hN : ∀ᶠ y in 𝓝 x, V y ∈ (tangentSpace F y)ᗮ) (u v : D) :
    ⟪fderiv ℝ F x u, fderiv ℝ V x v⟫_ℝ = -⟪V x, secondFundamentalForm F x u v⟫_ℝ := by
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (hF1.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).inner ℝ hV.hasFDerivAt
  have hz : (fun y => ⟪fderiv ℝ F y u, V y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    hN.mono fun y hy => (Submodule.mem_orthogonal _ _).1 hy _ (LinearMap.mem_range_self _ u)
  have h0 := hd.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hz)
  have hv := congrArg (fun L => L v) h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, add_apply, zero_apply,
    ContinuousLinearMap.flip_apply, map_zero, zero_add] at hv
  have hsymm : fderiv ℝ (fderiv ℝ F) x v u = fderiv ℝ (fderiv ℝ F) x u v :=
    hF.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v u
  have hVx : V x ∈ (tangentSpace F x)ᗮ := hN.self_of_nhds
  have hP : ⟪(tangentSpace F x).starProjection (fderiv ℝ (fderiv ℝ F) x u v), V x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hVx _ (Submodule.starProjection_apply_mem _ _)
  rw [hsymm] at hv
  simp only [secondFundamentalForm, normalPart, inner_sub_right]
  rw [real_inner_comm _ (V x), real_inner_comm _ (V x)]
  linarith

/-- **First variation integrand of a normal variation.** If `F` is `C²` at `x`, `V` is
differentiable at `x`, and `V(y) ⟂ range dF_y` for all `y` near `x`, then the tangential
divergence `Σᵢⱼ (g⁻¹)ᵢⱼ ⟨dF bᵢ, dV bⱼ⟩` equals `-⟨V(x), H(x)⟩`, where `g` is the induced metric
and `H = Σᵢⱼ (g⁻¹)ᵢⱼ A(bᵢ, bⱼ)` the mean curvature vector (trace, no factor `1/m`). This is the
termwise identity `inner_fderiv_fderiv_eq_neg_inner_secondFundamentalForm` traced with `g⁻¹`. -/
theorem sum_inv_gram_inner_fderiv_eq_neg_inner_meanCurvatureVector {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F V : D → E} {x : D} (b : Basis ι ℝ D) (hF : ContDiffAt ℝ 2 F x)
    (hV : DifferentiableAt ℝ V x) (hN : ∀ᶠ y in 𝓝 x, V y ∈ (tangentSpace F y)ᗮ) :
    ∑ i, ∑ j, (gram F x b)⁻¹ i j * ⟪fderiv ℝ F x (b i), fderiv ℝ V x (b j)⟫_ℝ =
      -⟪V x, meanCurvatureVector F x b⟫_ℝ := by
  simp only [inner_fderiv_fderiv_eq_neg_inner_secondFundamentalForm hF hV hN,
    meanCurvatureVector, inner_sum, inner_smul_right, mul_neg, Finset.sum_neg_distrib]

/-- **Matrix form**, for `E = ℝⁿ` and a basis `b` indexed by `Fin m`. Let `Dmat` be the `n × m`
matrix with columns `dF bᵢ` and `Emat` the one with columns `dV bⱼ`. Under the hypotheses of
`sum_inv_gram_inner_fderiv_eq_neg_inner_meanCurvatureVector` (`F` is `C²` at `x`, `V`
differentiable at `x` and normal near `x`), the first variation trace
`tr ((DmatᵀDmat)⁻¹ DmatᵀEmat)` equals `-⟨V(x), H(x)⟩`. Here `DmatᵀDmat` is the induced metric
`g`, and the trace pairs `g⁻¹` with `DmatᵀEmat` up to a transpose, which is harmless because
`g⁻¹` is symmetric. -/
theorem trace_gram_inv_mul_eq_neg_inner_meanCurvatureVector {m n : ℕ}
    {F V : D → EuclideanSpace ℝ (Fin n)} {x : D} (b : Basis (Fin m) ℝ D)
    (hF : ContDiffAt ℝ 2 F x) (hV : DifferentiableAt ℝ V x)
    (hN : ∀ᶠ y in 𝓝 x, V y ∈ (tangentSpace F y)ᗮ) :
    (((Matrix.of fun (a : Fin n) (i : Fin m) => fderiv ℝ F x (b i) a).transpose *
        Matrix.of fun (a : Fin n) (i : Fin m) => fderiv ℝ F x (b i) a)⁻¹ *
      ((Matrix.of fun (a : Fin n) (i : Fin m) => fderiv ℝ F x (b i) a).transpose *
        Matrix.of fun (a : Fin n) (j : Fin m) => fderiv ℝ V x (b j) a)).trace =
      -⟪V x, meanCurvatureVector F x b⟫_ℝ := by
  rw [← sum_inv_gram_inner_fderiv_eq_neg_inner_meanCurvatureVector b hF hV hN]
  set Dm : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun a i => fderiv ℝ F x (b i) a
  have hG : Dm.transpose * Dm = gram F x b := by
    ext i j
    simp [Dm, gram, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  have hGs : (gram F x b).transpose = gram F x b := by
    ext i j
    simp [gram, real_inner_comm]
  rw [hG]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.mul_sum, PiLp.inner_apply, Dm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : (gram F x b)⁻¹ j i = (gram F x b)⁻¹ i j := by
    rw [← Matrix.transpose_apply ((gram F x b)⁻¹) i j, Matrix.transpose_nonsing_inv, hGs]
  simp only [hji, RCLike.inner_apply', conj_trivial]

end RicciFlow.MeanCurvatureFlow.FirstVariationNormal
