/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Killing fields of a flat metric are affine

Let `E` be a real inner product space (for example `ℝⁿ` with the dot product), let `U ⊆ E`
be open and connected, and let `X : E → E` be a `C²` vector field on `U`. Write
`DX(x) : E → E` for the derivative of `X` at `x`. The field `X` is a *Killing field* of the
flat metric when the Lie derivative of the metric vanishes, which in these coordinates says that
`DX(x)` is skew-adjoint at every point of `U`:

  `⟨DX(x) v, w⟩ + ⟨v, DX(x) w⟩ = 0` for all `x ∈ U` and all vectors `v`, `w`.

**Theorem.** Then there are a skew-adjoint linear map `A` and a vector `c` with `X x = A x + c`
for every `x ∈ U`. In Euclidean space this is the restriction of an infinitesimal rotation plus
a constant translation field. In an incomplete inner product space even a local flow can fail: on
complex polynomials over `[0, 1]`, with the real part of the `L²` inner product, the skew field
`X(p)(s) = i s p(s)` satisfies the hypotheses on the whole space, but the solution through `1`
in the completion is `e^{its}`, which is not a polynomial for `t ≠ 0`.

**Proof.** Put `T(u, v, w) = ⟨D²X(x)(u, v), w⟩`. The second derivative of a `C²` map is
symmetric, so `T` is symmetric in `(u, v)`. Differentiating the Killing identity in the direction
`u` shows that `T` is antisymmetric in `(v, w)`. A trilinear form with both properties is zero:

  `T(u,v,w) = -T(u,w,v) = -T(w,u,v) = T(w,v,u) = T(v,w,u) = -T(v,u,w) = -T(u,v,w)`.

Hence `D²X = 0` on `U`. Since `U` is connected, `DX` is a constant map `A` on `U`, and `X - A`
has zero derivative there, so it is a constant `c`. Skew-adjointness of `A` is the Killing
identity at any point of `U`; if `U` is empty, take `A = 0` and `c = 0`.

Connectedness is needed: on two disjoint balls a Killing field may be a different affine field
on each ball. Related material: the DG Stacks page
`/threetheorems/foundations/developing-local-isometries/` discusses extending local isometries.
-/

namespace RicciFlow.Geometry.FlatKilling

/-- **Differentiated Killing identity.** If `X` is `C²` on the open set `U` and `DX(y)` is
skew-adjoint for every `y ∈ U`, then at each `x ∈ U` the second derivative
`D²X(x)(u, ·)` in a fixed direction `u` is again skew-adjoint:
`⟨D²X(x)(u, v), w⟩ + ⟨v, D²X(x)(u, w)⟩ = 0`. Openness of `U` makes the Killing identity hold
on a neighbourhood of `x`, so its derivative at `x` is zero; `C²` makes `DX` differentiable. -/
theorem inner_snd_fderiv_skew {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {X : E → E} {x : E} (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    (hK : ∀ y ∈ U, ∀ v w : E, inner ℝ (fderiv ℝ X y v) w + inner ℝ v (fderiv ℝ X y w) = 0)
    (hx : x ∈ U) (u v w : E) :
    inner ℝ (fderiv ℝ (fderiv ℝ X) x u v) w + inner ℝ v (fderiv ℝ (fderiv ℝ X) x u w) = 0 := by
  have hXx : ContDiffAt ℝ 2 X x := hX.contDiffAt (hU.mem_nhds hx)
  have hD : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) x) x :=
    ((hXx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := (hD.clm_apply (hasFDerivAt_const v x)).inner ℝ (hasFDerivAt_const w x)
  have h2 := (hasFDerivAt_const v x).inner ℝ (hD.clm_apply (hasFDerivAt_const w x))
  have h3 := h1.add h2
  have h0 : HasFDerivAt (fun y => inner ℝ (fderiv ℝ X y v) w + inner ℝ v (fderiv ℝ X y w))
      (0 : E →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy using hK y hy v w
  have := congrArg (fun L => L u) (h3.unique h0)
  simpa using this

/-- **The second derivative of a flat Killing field vanishes.** Under the hypotheses of
`inner_snd_fderiv_skew`, `D²X(x) = 0` at every `x ∈ U`. The form
`T(u, v, w) = ⟨D²X(x)(u, v), w⟩` is symmetric in `(u, v)` (symmetry of second derivatives of a
`C²` map) and antisymmetric in `(v, w)` (`inner_snd_fderiv_skew`), hence zero. -/
theorem snd_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {X : E → E} {x : E} (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    (hK : ∀ y ∈ U, ∀ v w : E, inner ℝ (fderiv ℝ X y v) w + inner ℝ v (fderiv ℝ X y w) = 0)
    (hx : x ∈ U) : fderiv ℝ (fderiv ℝ X) x = 0 := by
  have hS := (hX.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hA := inner_snd_fderiv_skew hU hX hK hx
  have T : ∀ u v w : E, inner ℝ (fderiv ℝ (fderiv ℝ X) x u v) w = 0 := by
    intro u v w
    have a1 := hA u v w
    have a2 := hA w u v
    have a3 := hA v w u
    rw [real_inner_comm (fderiv ℝ (fderiv ℝ X) x u w) v, hS u w] at a1
    rw [real_inner_comm (fderiv ℝ (fderiv ℝ X) x w v) u, hS w v] at a2
    rw [real_inner_comm (fderiv ℝ (fderiv ℝ X) x v u) w, hS v u] at a3
    linarith
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simpa using inner_self_eq_zero.mp (T u v (fderiv ℝ (fderiv ℝ X) x u v))

/-- **Killing fields of the flat metric are affine.** Let `U` be an open, preconnected subset
of a real inner product space `E`, and let `X` be `C²` on `U` with `DX(x)` skew-adjoint for every
`x ∈ U` (the Killing equation for the flat metric `⟨·, ·⟩`). Then `X x = A x + c` on `U` for a
skew-adjoint continuous linear map `A` (`⟨A v, w⟩ + ⟨v, A w⟩ = 0`) and a vector `c`.
Openness and `C²` give `D²X = 0` (`snd_fderiv_eq_zero`); preconnectedness makes `DX` constant
and then `X - A` constant on `U`. -/
theorem eq_affine_of_killing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {X : E → E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hX : ContDiffOn ℝ 2 X U)
    (hK : ∀ x ∈ U, ∀ v w : E, inner ℝ (fderiv ℝ X x v) w + inner ℝ v (fderiv ℝ X x w) = 0) :
    ∃ A : E →L[ℝ] E, (∀ v w : E, inner ℝ (A v) w + inner ℝ v (A w) = 0) ∧
      ∃ c : E, ∀ x ∈ U, X x = A x + c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp, 0, by simp⟩
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ X) U := hX.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨A, hA⟩ := hU.exists_is_const_of_fderiv_eq_zero hconn
    (hD1.differentiableOn one_ne_zero) (fun x hx => snd_fderiv_eq_zero hU hX hK hx)
  refine ⟨A, fun v w => ?_, ?_⟩
  · have h := hK x₀ hx₀ v w
    rwa [hA x₀ hx₀] at h
  obtain ⟨c, hc⟩ := hU.exists_eq_add_of_fderiv_eq hconn (hX.differentiableOn two_ne_zero)
    A.differentiableOn (fun x hx => by simp [hA x hx])
  exact ⟨c, fun x hx => hc hx⟩

end RicciFlow.Geometry.FlatKilling
