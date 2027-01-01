/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Submanifold.FirstVariationMetric

/-! # Every Gram entry of a moving immersion: the first variation in a general basis

Let `Φ(t, y)` be a `C²` variation of `F = Φ(0, ·) : D → E` into a flat inner product space `E`,
with velocity `V = ∂_t Φ(0, ·)`. For two directions `u, v ∈ D` the Gram entry is

  `G_uv(t) = ⟨∂_u Φ(t, x), ∂_v Φ(t, x)⟩`.

We prove that, when `V` is normal,

  `∂_t G_uv(0) = -2 ⟨V(x), II(u, v)⟩`.

The diagonal case `u = v` is `hasDerivAt_gramDiag_eq_neg_secondFundamentalForm`. The
off-diagonal entries are needed when the coordinate tangents at `x` are not orthonormal: then
`∂_t √(det G) = √(det G(0)) · ½ tr(G(0)⁻¹ G′(0))` (`hasDerivAt_sqrt_det`) involves every entry
of `G′(0)`, and the formula above turns the trace into `-⟨V, H⟩ √(det G(0))` with
`H = ∑ G^{ij} II(e_i, e_j)`. This is the step "Differentiate a small volume element"
(Minimal Submanifolds, "The mean curvature vector") without choosing an orthonormal frame.

**Why.** *Product rule*: `∂_t G_uv(0) = ⟨∂_t ∂_u Φ, ∂_v F⟩ + ⟨∂_u F, ∂_t ∂_v Φ⟩`.
*Symmetry of second derivatives* (`Φ` is `C²`): `∂_t ∂_u Φ = ∂_u V`, and
`∂_u ∂_v F = ∂_v ∂_u F`. *Normality*: differentiating `⟨V, ∂_v F⟩ = 0` (valid near `x`) in the
direction `u` gives `⟨∂_u V, ∂_v F⟩ = -⟨V, ∂_u ∂_v F⟩`, and likewise with `u, v` exchanged.
Since `V(x)` is orthogonal to the tangent space, `⟨V, ∂_u ∂_v F⟩ = ⟨V, II(u, v)⟩`. The two
terms are equal, giving the factor `2`.
-/

namespace RicciFlow.Geometry.Submanifold

variable {D : Type*} {E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differentiating `⟨V, ∂_v F⟩ = 0` (valid near `x`) in the direction `u`. -/
private theorem inner_fderiv_eq_neg_of_normal₂ {V F : D → E} {x u v : D}
    (hV : DifferentiableAt ℝ V x) (hF : DifferentiableAt ℝ (fun y : D => fderiv ℝ F y v) x)
    (hN : ∀ᶠ y in nhds x, @inner ℝ E _ (V y) (fderiv ℝ F y v) = 0) :
    @inner ℝ E _ (fderiv ℝ V x u) (fderiv ℝ F x v) =
      -@inner ℝ E _ (V x) (fderiv ℝ (fun y : D => fderiv ℝ F y v) x u) := by
  have h := hV.hasFDerivAt.inner ℝ hF.hasFDerivAt
  have hzero : fderiv ℝ (fun y => @inner ℝ E _ (V y) (fderiv ℝ F y v)) x = 0 := by
    have hN' : (fun y => @inner ℝ E _ (V y) (fderiv ℝ F y v)) =ᶠ[nhds x] fun _ => (0 : ℝ) := hN
    rw [hN'.fderiv_eq]
    simp
  have := congrArg (fun T : D →L[ℝ] ℝ => T u) (h.fderiv.symm.trans hzero)
  simp [fderivInnerCLM_apply] at this
  linarith

/-- **First variation of a Gram entry.** Let `Φ(t, y)` be a `C²` variation of `F = Φ(0, ·)` into
a flat inner product space, with velocity `V = ∂_t Φ(0, ·)`. Suppose `V` stays orthogonal to
`∂_u F` and to `∂_v F` near `x`, and `V(x)` is orthogonal to the tangent space `range dF_x`.
Then `G_uv(t) = ⟨∂_u Φ(t, x), ∂_v Φ(t, x)⟩` has `∂_t G_uv(0) = -2 ⟨V(x), II(u, v)⟩`. -/
theorem hasDerivAt_gram_eq_neg_secondFundamentalForm [FiniteDimensional ℝ D]
    {Φ : ℝ × D → E} {x u v : D} (hΦ : ContDiffAt ℝ 2 Φ (0, x))
    (hNu : ∀ᶠ y in nhds x, @inner ℝ E _ (fderiv ℝ Φ (0, y) (1, 0))
      (fderiv ℝ (fun z : D => Φ (0, z)) y u) = 0)
    (hNv : ∀ᶠ y in nhds x, @inner ℝ E _ (fderiv ℝ Φ (0, y) (1, 0))
      (fderiv ℝ (fun z : D => Φ (0, z)) y v) = 0)
    (hNx : fderiv ℝ Φ (0, x) (1, 0) ∈
      (LinearMap.range (fderiv ℝ (fun z : D => Φ (0, z)) x : D →ₗ[ℝ] E))ᗮ) :
    HasDerivAt (fun t : ℝ => @inner ℝ E _ (fderiv ℝ Φ (t, x) (0, u)) (fderiv ℝ Φ (t, x) (0, v)))
      (-2 * @inner ℝ E _ (fderiv ℝ Φ (0, x) (1, 0))
        (secondFundamentalForm (fun z : D => Φ (0, z)) x u v)) 0 := by
  set F : D → E := fun z => Φ (0, z) with hFdef
  set V : D → E := fun y => fderiv ℝ Φ (0, y) (1, 0) with hVdef
  set L := fderiv ℝ Φ with hL
  set L2 := fderiv ℝ L (0, x) with hL2
  have hdiff : DifferentiableAt ℝ L (0, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΦd : DifferentiableAt ℝ Φ (0, x) := hΦ.differentiableAt (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ Φ (0, x) :=
    hΦ.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  -- time curves `t ↦ ∂_w Φ(t, x)` and their derivatives `L2 (1,0) (0,w)`
  have hcurve : ∀ w : D, HasDerivAt (fun t : ℝ => L (t, x) (0, w)) (L2 (1, 0) (0, w)) 0 := by
    intro w
    have h1 : HasFDerivAt (fun t : ℝ => L (t, x)) (L2.comp (ContinuousLinearMap.inl ℝ ℝ D)) 0 :=
      hdiff.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) x)
    have h2 := h1.clm_apply (hasFDerivAt_const ((0 : ℝ), w) (0 : ℝ))
    simpa using h2.hasDerivAt
  -- space derivatives along the slice `y ↦ (0, y)`
  have hslice : HasFDerivAt (fun y : D => L (0, y))
      (L2.comp (ContinuousLinearMap.inr ℝ ℝ D)) x :=
    hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
  have hFx : ∀ w : D, fderiv ℝ F x w = L (0, x) (0, w) := by
    intro w
    have h : HasFDerivAt F (L (0, x) |>.comp (ContinuousLinearMap.inr ℝ ℝ D)) x :=
      hΦd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x)
    rw [h.fderiv]
    simp
  have hVd : HasFDerivAt V ((L2.comp (ContinuousLinearMap.inr ℝ ℝ D)).flip (1, 0) |>.comp
      (ContinuousLinearMap.id ℝ D)) x := by
    have h2 := hslice.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : D)) x)
    convert h2 using 1
    ext w
    simp
  have hVx : ∀ w : D, fderiv ℝ V x w = L2 (0, w) (1, 0) := by
    intro w
    rw [hVd.fderiv]
    simp
  -- near `x`, `∂_w F(y) = ∂_w Φ(0, y)`
  have hnear : ∀ᶠ y in nhds x, DifferentiableAt ℝ Φ (0, y) := by
    have h1 : ∀ᶠ p in nhds ((0 : ℝ), x), DifferentiableAt ℝ Φ p :=
      (hΦ.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
    exact ((continuous_const.prodMk continuous_id).continuousAt (x := x)).preimage_mem_nhds h1
  have heq : ∀ w : D,
      (fun y : D => L (0, y) (0, w)) =ᶠ[nhds x] fun y => fderiv ℝ F y w := by
    intro w
    filter_upwards [hnear] with y hy
    have h : HasFDerivAt F ((fderiv ℝ Φ (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ D)) y :=
      hy.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y)
    rw [h.fderiv]
    simp [hL]
  have hFw : ∀ w : D, HasFDerivAt (fun y : D => fderiv ℝ F y w)
      ((L2.comp (ContinuousLinearMap.inr ℝ ℝ D)).flip (0, w) |>.comp
        (ContinuousLinearMap.id ℝ D)) x := by
    intro w
    have h2 := hslice.clm_apply (hasFDerivAt_const ((0 : ℝ), w) x)
    have h3 := h2.congr_of_eventuallyEq (heq w).symm
    convert h3 using 1
    ext w'
    simp
  have hFF : ∀ w w' : D, fderiv ℝ (fun y : D => fderiv ℝ F y w) x w' = L2 (0, w') (0, w) := by
    intro w w'
    rw [(hFw w).fderiv]
    simp
  -- the normality identities in both orders
  have hu := inner_fderiv_eq_neg_of_normal₂ (u := u) hVd.differentiableAt
    (hFw v).differentiableAt hNv
  have hv := inner_fderiv_eq_neg_of_normal₂ (u := v) hVd.differentiableAt
    (hFw u).differentiableAt hNu
  -- only the normal part pairs with `V(x)`
  have hII : ∀ w w' : D, @inner ℝ E _ (V x) (fderiv ℝ (fun y : D => fderiv ℝ F y w) x w') =
      @inner ℝ E _ (V x) (secondFundamentalForm F x w w') :=
    fun w w' => inner_fderiv_fderiv_eq_inner_secondFundamentalForm (F := F) w w' hNx
  have hsymF : secondFundamentalForm F x v u = secondFundamentalForm F x u v := by
    simp only [secondFundamentalForm, hFF]
    rw [hsym (0, u) (0, v)]
  have key := (hcurve u).inner ℝ (hcurve v)
  convert key using 1
  rw [← hsym (0, u) (1, 0), ← hsym (0, v) (1, 0), ← hVx u, ← hVx v, ← hFx u, ← hFx v]
  rw [real_inner_comm (fderiv ℝ V x v) (fderiv ℝ F x u), hu, hv, hII, hII, hsymF]
  change _ = -@inner ℝ E _ (V x) _ + -@inner ℝ E _ (V x) _
  ring

end RicciFlow.Geometry.Submanifold
