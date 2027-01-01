/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationStatement

/-! # Gram determinant bound from a `C¹`-close almost isometric chart

Pointwise linear algebra for `SliceChartAmbientApproximationStatement`. If a chart
`ψ` is `(1 - θ)`-expanding at `v`, and the chart expression of two scalars has
derivative within `θ ≤ 1/10` of a coisometry, then each squared gradient norm of
the scalars at `ψ v` is at most `2`. Hence their spatial Gram determinant is at
most `4`. Non-differentiable scalars have zero gradient and need no argument.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure

variable {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- A coisometry has operator norm at most one. -/
theorem norm_le_one_of_adjoint_isometry
    (Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖) : ‖Lc‖ ≤ 1 := by
  have h : ‖ContinuousLinearMap.adjoint Lc‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by rw [hLc u, one_mul]
  simpa [LinearIsometryEquiv.norm_map] using h

/-- Each squared gradient norm is at most `2` at a point where the chart is
almost expanding and the chart derivative is close to a coisometry. -/
theorem gradient_inner_self_le_two_of_chart_close
    (g : SmoothRiemannianMetric J M)
    (ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J (EuclideanSpace ℝ (Fin 4)) M ∞)
    (f : Fin 2 → M → ℝ) (Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10)
    (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ ψ.source)
    (hiso : ∀ ev, (1 - θ) * ‖ev‖ ^ 2 ≤ g.inner (ψ v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ v ev)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ v ev))
    (hdiff : DifferentiableAt ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => f i (ψ v))) v)
    (hclose : ‖fderiv ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => f i (ψ v))) v - Lc‖ ≤ θ)
    (i : Fin 2) :
    g.inner (ψ v) (gradientFun g (f i) (ψ v)) (gradientFun g (f i) (ψ v)) ≤ 2 := by
  by_cases hfi : MDifferentiableAt J 𝓘(ℝ, ℝ) (f i) (ψ v)
  · set G := fun v => WithLp.toLp 2 (fun i : Fin 2 => f i (ψ v)) with hG
    set T := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ v with hT
    set D := mfderiv J 𝓘(ℝ, ℝ) (f i) (ψ v) with hD
    have hψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ v :=
      ψ.mdifferentiableAt (by simp) hv
    -- chain rule for the `i`th component
    have hchain : ∀ e : EuclideanSpace ℝ (Fin 4), D (T e) = (fderiv ℝ G v e) i := by
      intro e
      have h1 := DFunLike.congr_fun (mfderiv_comp v hfi hψ) e
      rw [mfderiv_eq_fderiv] at h1
      have h2 : fderiv ℝ (f i ∘ ψ) v = (EuclideanSpace.proj i).comp (fderiv ℝ G v) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v hdiff.hasFDerivAt).fderiv
      have h3 : fderiv ℝ (f i ∘ ψ) v e = (fderiv ℝ G v e) i := by
        rw [h2]
        rfl
      rw [← h3]
      exact h1.symm
    -- the chart derivative is injective, hence surjective
    let T' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := T
    have hinj : Function.Injective (T' : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 4)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro ev hev
      by_contra hne
      have h1 : (1 - θ) * ‖ev‖ ^ 2 ≤ g.inner (ψ v) (T ev) (T ev) := hiso ev
      have hTe : T ev = 0 := hev
      rw [hTe, map_zero] at h1
      have hpos : 0 < ‖ev‖ := norm_pos_iff.mpr hne
      nlinarith [pow_pos hpos 2]
    obtain ⟨e₀, he₀⟩ := (LinearMap.injective_iff_surjective.mp hinj)
      (gradientFun g (f i) (ψ v))
    have hTe₀ : T e₀ = gradientFun g (f i) (ψ v) := he₀
    have hval : g.inner (ψ v) (gradientFun g (f i) (ψ v)) (gradientFun g (f i) (ψ v)) =
        (fderiv ℝ G v e₀) i := by
      rw [inner_gradientFun, ← hchain e₀, hTe₀]
      rfl
    have hnormG : ‖fderiv ℝ G v‖ ≤ 1 + θ := by
      have := norm_le_one_of_adjoint_isometry Lc hLc
      calc ‖fderiv ℝ G v‖ = ‖(fderiv ℝ G v - Lc) + Lc‖ := by rw [sub_add_cancel]
        _ ≤ ‖fderiv ℝ G v - Lc‖ + ‖Lc‖ := norm_add_le _ _
        _ ≤ 1 + θ := by linarith
    have hup : g.inner (ψ v) (gradientFun g (f i) (ψ v)) (gradientFun g (f i) (ψ v)) ≤
        (1 + θ) * ‖e₀‖ := by
      rw [hval]
      calc (fderiv ℝ G v e₀) i ≤ ‖(fderiv ℝ G v e₀) i‖ := Real.le_norm_self _
        _ ≤ ‖fderiv ℝ G v e₀‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖fderiv ℝ G v‖ * ‖e₀‖ := (fderiv ℝ G v).le_opNorm e₀
        _ ≤ (1 + θ) * ‖e₀‖ := by gcongr
    have hlow : (1 - θ) * ‖e₀‖ ^ 2 ≤
        g.inner (ψ v) (gradientFun g (f i) (ψ v)) (gradientFun g (f i) (ψ v)) := by
      have h := hiso e₀
      rw [hTe₀] at h
      exact h
    have hnn := metric_inner_self_nonneg g (ψ v) (gradientFun g (f i) (ψ v))
    have hn0 : 0 ≤ ‖e₀‖ := norm_nonneg _
    nlinarith [mul_nonneg hn0 hnn, mul_nonneg hθ0 hn0, mul_nonneg hθ0 hnn]
  · have hz : mfderiv J 𝓘(ℝ, ℝ) (f i) (ψ v) = 0 := mfderiv_zero_of_not_mdifferentiableAt hfi
    rw [gradientFun_eq_zero_of_mfderiv_eq_zero g (f i) hz]
    simp

/-- The spatial Gram determinant is at most `4` at a point where the chart is
almost expanding and the chart derivative is close to a coisometry. -/
theorem spatialTwoScalarGram_det_le_four_of_chart_close
    (g : SmoothRiemannianMetric J M)
    (ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J (EuclideanSpace ℝ (Fin 4)) M ∞)
    (f : Fin 2 → M → ℝ) (Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 10)
    (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ ψ.source)
    (hiso : ∀ ev, (1 - θ) * ‖ev‖ ^ 2 ≤ g.inner (ψ v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ v ev)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) J ψ v ev))
    (hdiff : DifferentiableAt ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => f i (ψ v))) v)
    (hclose : ‖fderiv ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => f i (ψ v))) v - Lc‖ ≤ θ) :
    (spatialTwoScalarGram g (f 0) (f 1) (ψ v)).det ≤ 4 := by
  have h0 := gradient_inner_self_le_two_of_chart_close g ψ f Lc hθ0 hθ hLc hv hiso hdiff
    hclose 0
  have h1 := gradient_inner_self_le_two_of_chart_close g ψ f Lc hθ0 hθ hLc hv hiso hdiff
    hclose 1
  have hn0 := metric_inner_self_nonneg g (ψ v) (gradientFun g (f 0) (ψ v))
  have hn1 := metric_inner_self_nonneg g (ψ v) (gradientFun g (f 1) (ψ v))
  have hs := g.symm (ψ v) (gradientFun g (f 0) (ψ v)) (gradientFun g (f 1) (ψ v))
  rw [spatialTwoScalarGram, Matrix.det_fin_two_of, hs]
  nlinarith [sq_nonneg (g.inner (ψ v) (gradientFun g (f 1) (ψ v)) (gradientFun g (f 0) (ψ v)))]

end RicciFlow.Bamler.Structure
