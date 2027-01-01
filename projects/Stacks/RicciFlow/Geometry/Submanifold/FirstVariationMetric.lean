/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The diagonal Gram entry of a moving immersion: the trace step of the first variation

Let `Φ(t, y)` be a variation of a map into a real inner product space `E` (the fixed flat
ambient space), with parameter `y` in a normed space `D` and time `t ∈ ℝ`. Write
`F = Φ(0, ·)` for the initial map, `V = ∂_t Φ(0, ·)` for its velocity, and fix a coordinate
direction `u` (in the source, `u = e_i`). The diagonal Gram entry is

  `G_uu(t) = ⟨∂_u Φ(t, x), ∂_u Φ(t, x)⟩`.

We prove the two equalities of the source passage "Differentiate a small volume element"
(Minimal Submanifolds, "The mean curvature vector"):

* `hasDerivAt_gramDiag` : if `Φ` is `C²` at `(0, x)`, then
  `∂_t G_uu(0) = 2 ⟨∂_u V(x), ∂_u F(x)⟩`, i.e. `½ ∂_t G_ii = ⟨∇_{e_i} V, e_i⟩`;
* `inner_fderiv_eq_neg_of_normal` : if `V` stays orthogonal to `∂_u F` near `x`, then
  `⟨∂_u V, ∂_u F⟩ = -⟨V, ∂_u ∂_u F⟩` at `x`, i.e. `⟨∇_{e_i} V, e_i⟩ = -⟨V, ∇_{e_i} e_i⟩`.

**Why.** *Metric compatibility*: in flat `E` the inner product is bilinear and constant, so
`∂_t ⟨a(t), a(t)⟩ = 2 ⟨a'(t), a(t)⟩` with `a(t) = ∂_u Φ(t, x)`. *Torsion freeness*:
`a'(0) = ∂_t ∂_u Φ(0, x)`, and the second derivative of a `C²` map is symmetric
(`ContDiffAt.isSymmSndFDerivAt`), so `∂_t ∂_u Φ = ∂_u ∂_t Φ = ∂_u V`.
For the second step, the function `y ↦ ⟨V(y), ∂_u F(y)⟩` vanishes near `x`, so its derivative
in the direction `u` is zero; the product rule splits that derivative into the two terms.

The last equality of the source, `-⟨V, ∇_{e_i} e_i⟩ = -⟨V, II(e_i, e_i)⟩`, uses that `V` is
normal at `x`, so only the normal part of `∂_u ∂_u F` pairs with `V`. For `D` finite dimensional
this is `inner_fderiv_fderiv_eq_inner_secondFundamentalForm`, with `secondFundamentalForm` the
component of `∂_u ∂_u F` orthogonal to `range dF_x`. The three equalities combine in
`hasDerivAt_gramDiag_eq_neg_secondFundamentalForm`: `½ ∂_t G_uu(0) = -⟨V, II(u, u)⟩`.
-/

namespace RicciFlow.Geometry.Submanifold

variable {D : Type*} {E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Diagonal Gram entry of a variation.** For a `C²` variation `Φ(t, y)` into a flat inner
product space, with `F = Φ(0, ·)` and velocity `V = ∂_t Φ(0, ·)`, the entry
`G_uu(t) = ⟨∂_u Φ(t, x), ∂_u Φ(t, x)⟩` has `∂_t G_uu(0) = 2 ⟨∂_u V(x), ∂_u F(x)⟩`. -/
theorem hasDerivAt_gramDiag {Φ : ℝ × D → E} {x u : D} (hΦ : ContDiffAt ℝ 2 Φ (0, x)) :
    HasDerivAt (fun t : ℝ => @inner ℝ E _ (fderiv ℝ Φ (t, x) (0, u)) (fderiv ℝ Φ (t, x) (0, u)))
      (2 * @inner ℝ E _ (fderiv ℝ (fun y : D => fderiv ℝ Φ (0, y) (1, 0)) x u)
        (fderiv ℝ (fun y : D => Φ (0, y)) x u)) 0 := by
  set L := fderiv ℝ Φ with hL
  set L2 := fderiv ℝ L (0, x) with hL2
  have hdiff : DifferentiableAt ℝ L (0, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΦd : DifferentiableAt ℝ Φ (0, x) := hΦ.differentiableAt (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ Φ (0, x) :=
    hΦ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  -- the time curve `t ↦ ∂_u Φ(t, x)` and its derivative `L2 (1,0) (0,u)`
  have hcurve : HasDerivAt (fun t : ℝ => L (t, x) (0, u)) (L2 (1, 0) (0, u)) 0 := by
    have h1 : HasFDerivAt (fun t : ℝ => L (t, x)) (L2.comp (ContinuousLinearMap.inl ℝ ℝ D)) 0 :=
      hdiff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) x)
    have h2 := h1.clm_apply (hasFDerivAt_const ((0 : ℝ), u) (0 : ℝ))
    simpa using h2.hasDerivAt
  -- the space derivatives along the slice `y ↦ (0, y)`
  have hslice : fderiv ℝ (fun y : D => Φ (0, y)) x u = L (0, x) (0, u) := by
    have h : HasFDerivAt (fun y : D => Φ (0, y)) (L (0, x) |>.comp
        (ContinuousLinearMap.inr ℝ ℝ D)) x :=
      hΦd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
    rw [h.fderiv]
    simp
  have hV : fderiv ℝ (fun y : D => L (0, y) (1, 0)) x u = L2 (0, u) (1, 0) := by
    have h1 : HasFDerivAt (fun y : D => L (0, y)) (L2.comp (ContinuousLinearMap.inr ℝ ℝ D)) x :=
      hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
    have h2 := h1.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : D)) x)
    rw [h2.fderiv]
    simp
  have key := hcurve.inner ℝ hcurve
  have hs : L2 (0, u) (1, 0) = L2 (1, 0) (0, u) := hsym (0, u) (1, 0)
  rw [hV, hslice, hs]
  convert key using 1
  rw [real_inner_comm]
  ring

/-- **Normal velocity.** If `⟨V(y), ∂_u F(y)⟩ = 0` for all `y` near `x`, then differentiating
this identity in the direction `u` gives `⟨∂_u V, ∂_u F⟩ = -⟨V, ∂_u ∂_u F⟩` at `x`. -/
theorem inner_fderiv_eq_neg_of_normal {V F : D → E} {x u : D} (hV : DifferentiableAt ℝ V x)
    (hF : DifferentiableAt ℝ (fun y : D => fderiv ℝ F y u) x)
    (hN : ∀ᶠ y in nhds x, @inner ℝ E _ (V y) (fderiv ℝ F y u) = 0) :
    @inner ℝ E _ (fderiv ℝ V x u) (fderiv ℝ F x u) =
      -@inner ℝ E _ (V x) (fderiv ℝ (fun y : D => fderiv ℝ F y u) x u) := by
  have h := hV.hasFDerivAt.inner ℝ hF.hasFDerivAt
  have hzero : fderiv ℝ (fun y => @inner ℝ E _ (V y) (fderiv ℝ F y u)) x = 0 := by
    have hN' : (fun y => @inner ℝ E _ (V y) (fderiv ℝ F y u)) =ᶠ[nhds x] fun _ => (0 : ℝ) := hN
    rw [hN'.fderiv_eq]
    simp
  have := congrArg (fun T : D →L[ℝ] ℝ => T u) (h.fderiv.symm.trans hzero)
  simp [fderivInnerCLM_apply] at this
  linarith

/-! ### The normal part: the second fundamental form

For a map `F : D → E` with `D` finite dimensional, the tangent space at `x` is the range
`T = range dF_x` of the derivative. The **second fundamental form** in the flat ambient space is
the component of the second derivative orthogonal to `T`:

  `II(u, v) = ∂_v ∂_u F(x) - P_T (∂_v ∂_u F(x))`,

where `P_T` is the orthogonal projection onto `T`. (`T` is finite dimensional, so `P_T` exists.)
If `V(x)` is orthogonal to `T`, then `V(x)` pairs to zero with `P_T w` for every `w`, so
`⟨V, ∂_u ∂_u F⟩ = ⟨V, II(u, u)⟩`. Combining this with the two steps above gives the
first-variation formula for one diagonal Gram entry: `½ ∂_t G_uu(0) = -⟨V, II(u, u)⟩`.
-/

/-- The second fundamental form of `F : D → E` at `x` in a flat ambient space: the component of
`∂_v ∂_u F(x)` orthogonal to the tangent space `range dF_x`. -/
noncomputable def secondFundamentalForm [FiniteDimensional ℝ D] (F : D → E) (x u v : D) : E :=
  fderiv ℝ (fun y : D => fderiv ℝ F y u) x v -
    (LinearMap.range (fderiv ℝ F x : D →ₗ[ℝ] E)).starProjection
      (fderiv ℝ (fun y : D => fderiv ℝ F y u) x v)

/-- **Only the normal part pairs with a normal vector.** If `n` is orthogonal to the tangent
space `range dF_x`, then `⟨n, ∂_v ∂_u F(x)⟩ = ⟨n, II(u, v)⟩`. -/
theorem inner_fderiv_fderiv_eq_inner_secondFundamentalForm [FiniteDimensional ℝ D] {F : D → E}
    {x : D} (u v : D) {n : E} (hn : n ∈ (LinearMap.range (fderiv ℝ F x : D →ₗ[ℝ] E))ᗮ) :
    @inner ℝ E _ n (fderiv ℝ (fun y : D => fderiv ℝ F y u) x v) =
      @inner ℝ E _ n (secondFundamentalForm F x u v) := by
  set T := LinearMap.range (fderiv ℝ F x : D →ₗ[ℝ] E)
  have h0 : T.starProjection n = 0 := (Submodule.starProjection_apply_eq_zero_iff T).mpr hn
  rw [secondFundamentalForm, inner_sub_right, ← T.inner_starProjection_left_eq_right, h0,
    inner_zero_left, sub_zero]

/-- **First variation of a diagonal Gram entry.** Let `Φ(t, y)` be a `C²` variation of
`F = Φ(0, ·)` into a flat inner product space, with velocity `V = ∂_t Φ(0, ·)`. Suppose `V`
stays orthogonal to `∂_u F` near `x` and `V(x)` is orthogonal to the whole tangent space
`range dF_x`. Then `G_uu(t) = ⟨∂_u Φ(t, x), ∂_u Φ(t, x)⟩` has
`∂_t G_uu(0) = -2 ⟨V(x), II(u, u)⟩`. -/
theorem hasDerivAt_gramDiag_eq_neg_secondFundamentalForm [FiniteDimensional ℝ D]
    {Φ : ℝ × D → E} {x u : D} (hΦ : ContDiffAt ℝ 2 Φ (0, x))
    (hN : ∀ᶠ y in nhds x, @inner ℝ E _ (fderiv ℝ Φ (0, y) (1, 0))
      (fderiv ℝ (fun z : D => Φ (0, z)) y u) = 0)
    (hNx : fderiv ℝ Φ (0, x) (1, 0) ∈
      (LinearMap.range (fderiv ℝ (fun z : D => Φ (0, z)) x : D →ₗ[ℝ] E))ᗮ) :
    HasDerivAt (fun t : ℝ => @inner ℝ E _ (fderiv ℝ Φ (t, x) (0, u)) (fderiv ℝ Φ (t, x) (0, u)))
      (-2 * @inner ℝ E _ (fderiv ℝ Φ (0, x) (1, 0))
        (secondFundamentalForm (fun z : D => Φ (0, z)) x u u)) 0 := by
  set F : D → E := fun z => Φ (0, z) with hFdef
  set V : D → E := fun y => fderiv ℝ Φ (0, y) (1, 0) with hVdef
  have hdiff : DifferentiableAt ℝ (fderiv ℝ Φ) (0, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hslice : HasFDerivAt (fun y : D => fderiv ℝ Φ (0, y))
      ((fderiv ℝ (fderiv ℝ Φ) (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ D)) x :=
    hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
  have hV : DifferentiableAt ℝ V x :=
    (hslice.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : D)) x)).differentiableAt
  -- near `x`, `∂_u F(y) = ∂_u Φ(0, y)`, since `Φ` is differentiable near `(0, x)`
  have hnear : ∀ᶠ y in nhds x, DifferentiableAt ℝ Φ (0, y) := by
    have h1 : ∀ᶠ p in nhds ((0 : ℝ), x), DifferentiableAt ℝ Φ p :=
      (hΦ.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
    exact ((continuous_const.prodMk continuous_id).continuousAt (x := x)).preimage_mem_nhds h1
  have heq : (fun y : D => fderiv ℝ Φ (0, y) (0, u)) =ᶠ[nhds x] fun y => fderiv ℝ F y u := by
    filter_upwards [hnear] with y hy
    have h : HasFDerivAt F ((fderiv ℝ Φ (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ D)) y :=
      hy.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y)
    rw [h.fderiv]
    simp
  have hF : DifferentiableAt ℝ (fun y : D => fderiv ℝ F y u) x :=
    ((hslice.clm_apply (hasFDerivAt_const ((0 : ℝ), u) x)).differentiableAt).congr_of_eventuallyEq
      heq.symm
  have h1 := hasDerivAt_gramDiag (u := u) hΦ
  have h2 := inner_fderiv_eq_neg_of_normal (u := u) hV hF hN
  have h3 := inner_fderiv_fderiv_eq_inner_secondFundamentalForm (F := F) u u hNx
  convert h1 using 1
  change _ = 2 * @inner ℝ E _ (fderiv ℝ V x u) (fderiv ℝ F x u)
  rw [h2, h3]
  ring

end RicciFlow.Geometry.Submanifold
