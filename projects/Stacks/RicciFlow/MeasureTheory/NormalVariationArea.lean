/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.FirstVariationNormal
import RicciFlow.MeasureTheory.FirstVariationIntegral
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # First variation of area for a normal variation

Source: Differential Geometry Stacks Project (ricciflow.org), Minimal Submanifolds,
section "variation".

Let `F : ℝᵐ → ℝⁿ` be a `C²` map, let `V : ℝᵐ → ℝⁿ` be a `C¹` vector field along `F`, and let
`K ⊆ ℝᵐ` be compact. In the standard basis `e₁, …, eₘ` of `ℝᵐ` the induced metric of `F` is the
Gram matrix `gᵢⱼ(x) = ⟨dF_x eᵢ, dF_x eⱼ⟩`, and the area of the patch `F(K)` (counted with
multiplicity) is `Area_K(F) = ∫_K √det g dx`, with Lebesgue measure `dx`. Write `H` for the mean
curvature vector `H = Σᵢⱼ (g⁻¹)ᵢⱼ A(eᵢ, eⱼ)`, the trace of the second fundamental form `A`
(no factor `1/m`), as in `RicciFlow.MeanCurvatureFlow.MeanCurvatureVector`.

**Theorem** (`hasDerivAt_area_add_smul_of_normal`). Suppose `dF_x` is injective for `x ∈ K` and
`V` is normal near every point of `K`: for `x ∈ K` and `y` near `x`, `V(y) ⟂ range dF_y`. Then
`d/dt|_{t=0} Area_K(F + tV) = -∫_K √det g · ⟨V, H⟩ dx`, with no averaging factor.

The neighborhood condition is the same as normality on some open neighborhood of `K`: the
union of the neighborhoods chosen at the points of `K` is one, and the converse is restriction.
It lets one differentiate `⟨V, dF(u)⟩ = 0` in every direction, even at a boundary point of `K`.
For `V = H` the derivative is `-∫_K √det g · |H|² dx`, provided `H` is `C¹`; that extra
regularity does not follow from `F ∈ C²`.

*Proof.* Let `D(x)` and `E(x)` be the `n × m` matrices with columns `dF_x eᵢ` and `dV_x eᵢ`.
The varied map `F + tV` has differential `dF + t dV`, so its Gram matrix is
`(D + tE)ᵀ (D + tE)`. Injectivity of `dF_x` makes `DᵀD` positive definite, so
`det (DᵀD) > 0` on `K`; `D` and `E` are continuous because `F` is `C²` and `V` is `C¹`.
The first variation formula over a compact domain
(`RicciFlow.MeasureTheory.FirstVariationIntegral.hasDerivAt_integral_sqrt_det_gram_add_smul`)
gives the derivative `∫_K √det (DᵀD) · tr ((DᵀD)⁻¹ DᵀE) dx`. At each `x ∈ K` the normality of
`V` near `x` turns the trace into `-⟨V(x), H(x)⟩`
(`trace_gram_inv_mul_eq_neg_inner_meanCurvatureVector` in
`RicciFlow.MeanCurvatureFlow.FirstVariationNormal`), and `DᵀD = g`.

Neither hypothesis can simply be omitted. Without injectivity the area can fail to be differentiable
in dimension one. If `D = 0` the Gram matrix is `t² EᵀE`, so the area is `|t|ᵐ` times a constant;
when `m = 1` and the constant is positive, this is not differentiable at `0` (if the constant is
`0`, for instance when `V` is constant, the area vanishes identically); it has derivative `0` when
`m ≥ 2`. For example take `K = [0, 1]`, `F = 0` and `V(x) = x` on the line: `V` is normal to the
zero range, and the length of `F + tV` is `|t|`. Without normality the formula is false: for
`F(x) = (x, 0)` on `[0, 1]` and `V(x) = (x, 0)` the length is `|1 + t|`, equal to `1 + t` near
`t = 0`, with derivative `1`, while `H = 0`.

The checks file uses the theorem in one direction: if `H = 0` on `K`, every normal variation
is stationary. The converse, from stationarity to `H = 0`, needs a localization argument and
is not proved here.
-/

open MeasureTheory Filter Topology
open RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
open RicciFlow.MeasureTheory.FirstVariationIntegral RicciFlow.MeanCurvatureFlow.FirstVariationNormal

namespace RicciFlow.MeasureTheory.NormalVariationArea

/-- The coordinate matrix of a linear map `L : ℝᵐ → ℝⁿ` in the standard bases: the `n × m`
matrix whose `i`-th column is `L eᵢ`. -/
noncomputable def coordMatrix {m n : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun a i => L ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i) a

/-- The Gram matrix of a map `G` at `x` in the standard basis is `DᵀD`, where `D` is the
coordinate matrix of `dG_x`. -/
theorem gram_eq_coordMatrix {m n : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    gram G x (EuclideanSpace.basisFun (Fin m) ℝ).toBasis =
      (coordMatrix (fderiv ℝ G x)).transpose * coordMatrix (fderiv ℝ G x) := by
  ext i j
  simp [coordMatrix, gram, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- If `L : ℝᵐ → ℝⁿ` is injective, the Gram determinant `det (DᵀD)` of its coordinate matrix `D`
is positive: `DᵀD` is positive definite because `D v = L (Σ vᵢ eᵢ)` vanishes only for `v = 0`. -/
theorem det_coordMatrix_pos {m n : ℕ}
    {L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hL : Function.Injective L) :
    0 < ((coordMatrix L).transpose * coordMatrix L).det := by
  have hmv : Function.Injective (coordMatrix L).mulVec := by
    intro v w h
    apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.equivFun.symm.injective
    simp only [Module.Basis.equivFun_symm_apply]
    apply hL
    ext a
    have := congrFun h a
    simpa [Matrix.mulVec, dotProduct, coordMatrix, map_sum, map_smul, mul_comm,
      WithLp.ofLp_sum] using this
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosDef.conjTranspose_mul_self _ hmv).det_pos

/-- The coordinate matrix of a `C¹` map's differential depends continuously on the point. -/
theorem continuous_coordMatrix_fderiv {m n : ℕ}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hG : ContDiff ℝ 1 G) :
    Continuous fun x => coordMatrix (fderiv ℝ G x) := by
  have hc := hG.continuous_fderiv one_ne_zero
  refine continuous_matrix fun a i => ?_
  exact (PiLp.continuous_apply 2 _ a).comp (hc.clm_apply continuous_const)

/-- **First variation of area for a normal variation.** Let `K ⊆ ℝᵐ` be compact, `F : ℝᵐ → ℝⁿ`
`C²` with `dF_x` injective for `x ∈ K`, and `V : ℝᵐ → ℝⁿ` a `C¹` field that is normal near every
point of `K` (`V(y) ⟂ range dF_y` for `y` near `x ∈ K`). With `g` the Gram matrix of `dF` in the
standard basis and `H` the mean curvature vector (trace of the second fundamental form, no factor
`1/m`), the area `t ↦ ∫_K √det g_{F + tV}` has derivative `-∫_K √det g · ⟨V, H⟩` at `t = 0`.
`C²`/`C¹` give continuity of the Jacobians, injectivity gives `det g > 0` on `K` (both used by
`hasDerivAt_integral_sqrt_det_gram_add_smul`), and normality near `x` together with `C²` turns
the integrand into `-⟨V, H⟩` (`trace_gram_inv_mul_eq_neg_inner_meanCurvatureVector`). -/
theorem hasDerivAt_area_add_smul_of_normal {m n : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {F V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hK : IsCompact K) (hF : ContDiff ℝ 2 F) (hV : ContDiff ℝ 1 V)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv ℝ F x))
    (hN : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, V y ∈ (tangentSpace F y)ᗮ) :
    HasDerivAt
      (fun t : ℝ => ∫ x in K, Real.sqrt
        (gram (fun y => F y + t • V y) x (EuclideanSpace.basisFun (Fin m) ℝ).toBasis).det)
      (-∫ x in K, Real.sqrt (gram F x (EuclideanSpace.basisFun (Fin m) ℝ).toBasis).det *
        inner ℝ (V x) (meanCurvatureVector F x (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)) 0 := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hgt : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin m)),
      gram (fun y => F y + t • V y) x (EuclideanSpace.basisFun (Fin m) ℝ).toBasis =
        (coordMatrix (fderiv ℝ F x) + t • coordMatrix (fderiv ℝ V x)).transpose *
          (coordMatrix (fderiv ℝ F x) + t • coordMatrix (fderiv ℝ V x)) := by
    intro t x
    have hd : fderiv ℝ (fun y => F y + t • V y) x = fderiv ℝ F x + t • fderiv ℝ V x := by
      exact ((hF1.differentiable one_ne_zero x).hasFDerivAt.add
        ((hV.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
    have hc : coordMatrix (fderiv ℝ F x + t • fderiv ℝ V x) =
        coordMatrix (fderiv ℝ F x) + t • coordMatrix (fderiv ℝ V x) := by
      ext a i
      simp [coordMatrix]
    rw [gram_eq_coordMatrix, hd, hc]
  have key := hasDerivAt_integral_sqrt_det_gram_add_smul
    (volume : Measure (EuclideanSpace ℝ (Fin m))) hK
    (continuous_coordMatrix_fderiv hF1).continuousOn (continuous_coordMatrix_fderiv hV).continuousOn
    (fun x hx => det_coordMatrix_pos (hinj x hx))
  simp only [hgt]
  convert key using 1
  rw [← integral_neg]
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  have htr := trace_gram_inv_mul_eq_neg_inner_meanCurvatureVector
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis hF.contDiffAt
    (hV.differentiable one_ne_zero).differentiableAt (hN x hx)
  rw [gram_eq_coordMatrix]
  unfold coordMatrix
  rw [htr]
  ring

end RicciFlow.MeasureTheory.NormalVariationArea
