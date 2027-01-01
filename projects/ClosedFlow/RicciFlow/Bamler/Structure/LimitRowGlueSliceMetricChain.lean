/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterSliceMetric
import RicciFlow.Bamler.Structure.LimitRowGlueSliceMetricCoord

/-! # Coordinate metrics through a chart transition, as coordinate forms

Generic chain-rule identities for `LimitRowGlueSliceMetric` (Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, Theorem 9.31; journal Theorem 9.21(a), metric line). Let `c'` be a
chart of `N`, `χ : N → M'` a map with `χ ∘ c'⁻¹ = e⁻¹ ∘ θ` near `z` for the chart `e` of `M'`
at `α`.

* `sliceMetricCoord_eq_lrsmForm`: if `χ` is isometric from `g_N` to `h` at `c'⁻¹ z`, the
  coordinate metric of `g_N` in `c'` at `(z, v, w)` is `lrsmForm h α (θ z) (Dθ v) (Dθ w)`;
* `rowSliceMetricCoord_eq_lrsmForm`: if `Ψ ∘ c'⁻¹ = ι ∘ τ ∘ χ ∘ c'⁻¹` near `z`, with `ι` an
  isometric immersion from `g_K` to `g` and `τ` a local diffeomorphism, the coordinate metric of
  `Ψ^* g` in `c'` at `(z, v, w)` is `lrsmForm (τ^* g_K) α (θ z) (Dθ v) (Dθ w)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure

variable {dN dM : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin dN)) N] [IsManifold (𝓡 dN) ∞ N]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M']
  [IsManifold (𝓡 dM) ∞ M']

/-- **The limit coordinate metric through an isometric transition.** -/
theorem sliceMetricCoord_eq_lrsmForm (gN : SmoothRiemannianMetric (𝓡 dN) N)
    (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin dN)))
    (h : SmoothRiemannianMetric (𝓡 dM) M') (χ : N → M') {z : EuclideanSpace ℝ (Fin dN)}
    (hiso : ∀ v w : TangentSpace (𝓡 dN) (c'.symm z),
      h.inner (χ (c'.symm z)) (mfderiv (𝓡 dN) (𝓡 dM) χ (c'.symm z) v)
        (mfderiv (𝓡 dN) (𝓡 dM) χ (c'.symm z) w) = gN.inner (c'.symm z) v w)
    (hχm : MDifferentiableAt (𝓡 dN) (𝓡 dM) χ (c'.symm z))
    (hsymm : MDifferentiableAt (𝓡 dN) (𝓡 dN) c'.symm z) (α : M')
    (θ : EuclideanSpace ℝ (Fin dN) → EuclideanSpace ℝ (Fin dM))
    (hEv : (fun z' => χ (c'.symm z')) =ᶠ[𝓝 z]
      fun z' => (extChartAt (𝓡 dM) α).symm (θ z'))
    (hθd : DifferentiableAt ℝ θ z) (hθt : θ z ∈ (extChartAt (𝓡 dM) α).target)
    (v w : EuclideanSpace ℝ (Fin dN)) :
    sliceMetricCoord gN c' (z, v, w) = lrsmForm h α (θ z) (fderiv ℝ θ z v) (fderiv ℝ θ z w) := by
  have hcomp : mfderiv (𝓡 dN) (𝓡 dM) (fun z' => χ (c'.symm z')) z =
      (mfderiv (𝓡 dN) (𝓡 dM) χ (c'.symm z)).comp (mfderiv (𝓡 dN) (𝓡 dN) c'.symm z) :=
    mfderiv_comp z hχm hsymm
  have hform := inner_mfderiv_eq_lrsmForm h α (fun z' => χ (c'.symm z')) θ hEv hθd hθt v w
  rw [hcomp] at hform
  change gN.inner (c'.symm z) (mfderiv (𝓡 dN) (𝓡 dN) c'.symm z v)
    (mfderiv (𝓡 dN) (𝓡 dN) c'.symm z w) = _
  exact (hiso (mfderiv (𝓡 dN) (𝓡 dN) c'.symm z v) (mfderiv (𝓡 dN) (𝓡 dN) c'.symm z w)).symm.trans
    hform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {MR : Type*} [TopologicalSpace MR] [ChartedSpace E MR] [IsManifold 𝓘(ℝ, E) ∞ MR]
  {dK : ℕ} {Nk : Type*} [TopologicalSpace Nk] [ChartedSpace (EuclideanSpace ℝ (Fin dK)) Nk]
  [IsManifold (𝓡 dK) ∞ Nk]

omit [IsManifold (𝓡 dN) ∞ N] [FiniteDimensional ℝ E] in
/-- **The row coordinate metric through a stage chart and a transition.** -/
theorem rowSliceMetricCoord_eq_lrsmForm [T2Space M'] (g : SmoothRiemannianMetric 𝓘(ℝ, E) MR)
    (Ψ : N → MR) (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin dN))) (ι : Nk → MR)
    (τ : M' → Nk) (χ : N → M') (gk : SmoothRiemannianMetric (𝓡 dK) Nk)
    (hτ : IsLocalDiffeomorph (𝓡 dM) (𝓡 dK) ∞ τ)
    (hrow : ∀ (y : Nk) (V W : TangentSpace (𝓡 dK) y),
      g.inner (ι y) (mfderiv (𝓡 dK) 𝓘(ℝ, E) ι y V) (mfderiv (𝓡 dK) 𝓘(ℝ, E) ι y W) =
        gk.inner y V W)
    (hιm : ∀ y, MDifferentiableAt (𝓡 dK) 𝓘(ℝ, E) ι y) (α : M')
    (θ : EuclideanSpace ℝ (Fin dN) → EuclideanSpace ℝ (Fin dM)) {z : EuclideanSpace ℝ (Fin dN)}
    (hid : ∀ᶠ z' in 𝓝 z, Ψ (c'.symm z') = ι (τ (χ (c'.symm z'))))
    (hf : MDifferentiableAt (𝓡 dN) (𝓡 dM) (fun z' => χ (c'.symm z')) z)
    (hEv : (fun z' => χ (c'.symm z')) =ᶠ[𝓝 z]
      fun z' => (extChartAt (𝓡 dM) α).symm (θ z'))
    (hθd : DifferentiableAt ℝ θ z) (hθt : θ z ∈ (extChartAt (𝓡 dM) α).target)
    (v w : EuclideanSpace ℝ (Fin dN)) :
    rowSliceMetricCoord g Ψ c' (z, v, w) =
      lrsmForm (localPullMetric gk τ hτ) α (θ z) (fderiv ℝ θ z v) (fderiv ℝ θ z w) := by
  set ψ' : N → MR := fun y => ι (τ (χ y)) with hψ'def
  have hτm : MDifferentiableAt (𝓡 dM) (𝓡 dK) τ (χ (c'.symm z)) :=
    (hτ.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt (𝓡 dN) 𝓘(ℝ, E) (ψ' ∘ c'.symm) ((fun z' => z') z) :=
    (hιm _).comp z (hτm.comp z hf)
  have h1 := rowSliceMetricCoord_eq_comp g Ψ ψ' c' (fun z' => z') v w hid hψ'
    differentiableAt_fun_id
  rw [h1]
  simp only [fderiv_fun_id, ContinuousLinearMap.id_apply]
  have h3 : mfderiv (𝓡 dN) (𝓡 dK) (fun z' => τ (χ (c'.symm z'))) z =
      (mfderiv (𝓡 dM) (𝓡 dK) τ (χ (c'.symm z))).comp
        (mfderiv (𝓡 dN) (𝓡 dM) (fun z' => χ (c'.symm z')) z) :=
    mfderiv_comp z hτm hf
  have h2 : mfderiv (𝓡 dN) 𝓘(ℝ, E) (ψ' ∘ c'.symm) z =
      (mfderiv (𝓡 dK) 𝓘(ℝ, E) ι (τ (χ (c'.symm z)))).comp
        (mfderiv (𝓡 dN) (𝓡 dK) (fun z' => τ (χ (c'.symm z'))) z) :=
    mfderiv_comp z (hιm _) (hτm.comp z hf)
  rw [h3] at h2
  have hform := inner_mfderiv_eq_lrsmForm (localPullMetric gk τ hτ) α
    (fun z' => χ (c'.symm z')) θ hEv hθd hθt v w
  have hp : (localPullMetric gk τ hτ).inner (χ (c'.symm z))
      (mfderiv (𝓡 dN) (𝓡 dM) (fun z' => χ (c'.symm z')) z v)
      (mfderiv (𝓡 dN) (𝓡 dM) (fun z' => χ (c'.symm z')) z w) =
      gk.inner (τ (χ (c'.symm z)))
        (mfderiv (𝓡 dM) (𝓡 dK) τ (χ (c'.symm z))
          (mfderiv (𝓡 dN) (𝓡 dM) (fun z' => χ (c'.symm z')) z v))
        (mfderiv (𝓡 dM) (𝓡 dK) τ (χ (c'.symm z))
          (mfderiv (𝓡 dN) (𝓡 dM) (fun z' => χ (c'.symm z')) z w)) :=
    SmoothRiemannianMetric.pullbackOfImmersion_inner _ _ _ _ _ _ _
  change g.inner (ψ' (c'.symm z)) (mfderiv (𝓡 dN) 𝓘(ℝ, E) (ψ' ∘ c'.symm) z v)
    (mfderiv (𝓡 dN) 𝓘(ℝ, E) (ψ' ∘ c'.symm) z w) = _
  rw [h2]
  exact (hrow _ _ _).trans (hp.symm.trans hform)

end RicciFlow.Bamler.Structure
