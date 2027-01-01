/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicCore
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterHardened
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.BackwardEuclideanCoefficients
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateEllipticity
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.CoordinateDensity
import RicciFlow.Geometry.Measure.ChartMass
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-!
# Pulled-back parabolic equations on a `LocalFlowLimit`

The inputs of the core `Parabolic.exists_smooth_limit_of_parabolic_family` on the domain of a
local flow limit `L : LocalFlowLimit g y hst r R` (lane L2 of the scout S-HKC).

## Main results

- `Parabolic.timeReflection t` (`σ ↦ t - σ`) and `Parabolic.forwardTime t T`
  (`σ ↦ T - (t - σ)`): the engine times of the conjugate heat equation and of the heat equation,
  with `(timeReflection t)⁻¹' (0, (t - s)/2) = ((s + t)/2, t)` and likewise for `forwardTime`.
- `LocalFlowLimit.domainMap k : L.domain → M (sub k)`, the chart followed by the inclusion of the
  connected component: an injective local diffeomorphism with
  `pullback k σ = localPullMetric (g (sub k) σ) (domainMap k)` (`pullback_eq_localPullMetric`).
- `LocalFlowLimit.pullbackFun u k : ℝ × Q → ℝ`, `(σ, q) ↦ u_{sub k}(σ, chart_k q)`, with its
  smoothness and its equations in engine time (`hasDerivAt_pullbackFun_backward`: conjugate heat
  equation; `hasDerivAt_pullbackFun_forward`: heat equation).
- `LocalFlowLimit.parabolicCoefficientConvergence_backward` and `_forward`: the coefficient
  hypotheses of the core for the pulled-back flows in both engine times, from D1 of IC-42
  (`tendstoUniformlyOn_backward_coefficient_jets`), the closed-window coordinate ellipticity and
  the jet reflection `tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub`.
- `LocalFlowLimit.exists_eventual_density_bound`: the local scalar bound of the core for
  nonnegative pulled-back conjugate heat solutions with bounded slice mass on the chart images.
-/

open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Measure
open RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

namespace Parabolic

/-- **The time reflection** `σ ↦ t - σ`: the engine time of the conjugate heat equation, in which
it becomes a forward equation. It is its own inverse. -/
def timeReflection (t : ℝ) : ℝ ≃ₜ ℝ where
  toFun σ := t - σ
  invFun τ := t - τ
  left_inv σ := sub_sub_cancel t σ
  right_inv τ := sub_sub_cancel t τ
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

/-- The time reflection at a time. -/
@[simp] theorem timeReflection_apply (t σ : ℝ) : timeReflection t σ = t - σ :=
  rfl

/-- The inverse of the time reflection at a time. -/
@[simp] theorem timeReflection_symm_apply (t τ : ℝ) : (timeReflection t).symm τ = t - τ :=
  rfl

/-- The time reflection is smooth. -/
theorem contDiff_timeReflection (t : ℝ) : ContDiff ℝ ∞ (timeReflection t) :=
  contDiff_const.sub contDiff_id

/-- The inverse of the time reflection is smooth. -/
theorem contDiff_timeReflection_symm (t : ℝ) : ContDiff ℝ ∞ (timeReflection t).symm :=
  contDiff_const.sub contDiff_id

/-- Engine times `(0, (t - s)/2)` of the time reflection are original times `((s + t)/2, t)`. -/
theorem preimage_timeReflection_Ioo (s t : ℝ) :
    timeReflection t ⁻¹' Ioo 0 ((t - s) / 2) = Ioo ((s + t) / 2) t := by
  ext σ
  simp only [mem_preimage, timeReflection_apply, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The forward time** `σ ↦ T - (t - σ)` (a translation, written as two reflections so that the
metric at original time `(forwardTime t T).symm τ = t - (T - τ)` is the reflection, at engine time
`T - τ`, of the metric at backward engine time). -/
def forwardTime (t T : ℝ) : ℝ ≃ₜ ℝ where
  toFun σ := T - (t - σ)
  invFun τ := t - (T - τ)
  left_inv σ := by simp only [sub_sub_cancel]
  right_inv τ := by simp only [sub_sub_cancel]
  continuous_toFun := continuous_const.sub (continuous_const.sub continuous_id)
  continuous_invFun := continuous_const.sub (continuous_const.sub continuous_id)

/-- The forward time at a time. -/
@[simp] theorem forwardTime_apply (t T σ : ℝ) : forwardTime t T σ = T - (t - σ) :=
  rfl

/-- The inverse of the forward time at a time. -/
@[simp] theorem forwardTime_symm_apply (t T τ : ℝ) : (forwardTime t T).symm τ = t - (T - τ) :=
  rfl

/-- The forward time is smooth. -/
theorem contDiff_forwardTime (t T : ℝ) : ContDiff ℝ ∞ (forwardTime t T) :=
  contDiff_const.sub (contDiff_const.sub contDiff_id)

/-- The inverse of the forward time is smooth. -/
theorem contDiff_forwardTime_symm (t T : ℝ) : ContDiff ℝ ∞ (forwardTime t T).symm :=
  contDiff_const.sub (contDiff_const.sub contDiff_id)

/-- Engine times `(0, (t - s)/2)` of the forward time are original times `((s + t)/2, t)`. -/
theorem preimage_forwardTime_Ioo (s t : ℝ) :
    forwardTime t ((t - s) / 2) ⁻¹' Ioo 0 ((t - s) / 2) = Ioo ((s + t) / 2) t := by
  ext σ
  simp only [mem_preimage, forwardTime_apply, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Parabolic

open Parabolic

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

section DomainMap

/-- **The domain map** of the `k`-th chart: the chart restricted to the domain, followed by the
inclusion of the connected component of the base point, `L.domain → M (sub k)`. -/
def domainMap (L : LocalFlowLimit g y hst r R) (k : ℕ) : L.domain → M (L.sub k) :=
  fun x => ((L.chart k (x : L.Q) : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) :
    M (L.sub k))

/-- The domain map at a point. -/
@[simp] theorem domainMap_apply (L : LocalFlowLimit g y hst r R) (k : ℕ) (x : L.domain) :
    L.domainMap k x =
      ((L.chart k (x : L.Q) : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) :
        M (L.sub k)) :=
  rfl

/-- **The domain map is a local diffeomorphism**: the domain lies in the source of the chart. -/
theorem isLocalDiffeomorph_domainMap (L : LocalFlowLimit g y hst r R) (k : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (L.domainMap k) :=
  isLocalDiffeomorph_comp
    (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E))
      (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))))
    (isLocalDiffeomorph_restrict_open L.domain fun x =>
      (L.chart k).isLocalDiffeomorphAt _ _ _ (L.closure_subset_source k (subset_closure x.2)))

/-- The domain map is smooth. -/
theorem contMDiff_domainMap (L : LocalFlowLimit g y hst r R) (k : ℕ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (L.domainMap k) :=
  (L.isLocalDiffeomorph_domainMap k).contMDiff

/-- **The domain map is injective**: the chart is injective on its source. -/
theorem injective_domainMap (L : LocalFlowLimit g y hst r R) (k : ℕ) :
    Function.Injective (L.domainMap k) := fun x x' h =>
  Subtype.ext ((L.chart k).injOn (L.closure_subset_source k (subset_closure x.2))
    (L.closure_subset_source k (subset_closure x'.2)) (Subtype.ext h))

/-- The image of the domain map is the image of the domain under the chart. -/
theorem image_domainMap_univ (L : LocalFlowLimit g y hst r R) (k : ℕ) :
    L.domainMap k '' univ = Subtype.val '' (L.chart k '' (L.domain : Set L.Q)) := by
  ext z
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨L.chart k x, ⟨x, x.2, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨⟨q, hq⟩, mem_univ _, rfl⟩

/-- The differential of the domain map is the differential of the chart. -/
theorem mfderiv_domainMap_apply (L : LocalFlowLimit g y hst r R) (k : ℕ) (x : L.domain)
    (a : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.domainMap k) x a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.chart k) (x : L.Q) a := by
  have hsrc : (x : L.Q) ∈ (L.chart k).source := L.closure_subset_source k (subset_closure x.2)
  have hchart : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (L.chart k) (x : L.Q) :=
    ((L.chart k).contMDiffOn.contMDiffAt ((L.chart k).open_source.mem_nhds hsrc)).mdifferentiableAt
      (by decide)
  have hval : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : L.domain → L.Q) x :=
    ((contMDiff_subtype_val : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (Subtype.val : L.domain → L.Q)).contMDiffAt).mdifferentiableAt (by decide)
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.domainMap k) x =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((L.chart k) ∘ (Subtype.val : L.domain → L.Q)) x :=
    DifferentialGeometry.Topology.mfderiv_subtypeVal_comp _
      ((L.chart k) ∘ (Subtype.val : L.domain → L.Q)) x
  rw [h1, mfderiv_comp x hchart hval]
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.chart k) (x : L.Q))
    (DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) L.domain x a)

/-- **The metric identity of the domain map**: `pullback k σ` is the pull-back of `g (sub k) σ`
by `domainMap k`. -/
theorem pullback_inner_domainMap (L : LocalFlowLimit g y hst r R) (k : ℕ) (σ : ℝ)
    (x : L.domain) (a b : TangentSpace 𝓘(ℝ, E) x) :
    (L.pullback k σ).inner x a b = (g (L.sub k) σ).inner (L.domainMap k x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.domainMap k) x a)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (L.domainMap k) x b) := by
  rw [L.pullback_inner k σ x a b, mfderiv_domainMap_apply, mfderiv_domainMap_apply]
  rfl

/-- **The pulled-back metrics are local pull-backs by the domain map.** -/
theorem pullback_eq_localPullMetric (L : LocalFlowLimit g y hst r R) (k : ℕ) (σ : ℝ) :
    L.pullback k σ =
      localPullMetric (g (L.sub k) σ) (L.domainMap k) (L.isLocalDiffeomorph_domainMap k) :=
  SmoothRiemannianMetric.ext_inner fun x a b =>
    (L.pullback_inner_domainMap k σ x a b).trans (localPullMetric_inner _ _ _ x a b).symm

end DomainMap

section Functions

/-- **The pull-back of functions by the charts** to spacetime `ℝ × Q`:
`(σ, q) ↦ u_{sub k}(σ, chart_k q)`. -/
def pullbackFun (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ) (k : ℕ) :
    ℝ × L.Q → ℝ :=
  fun z => u (L.sub k) z.1
    ((L.chart k z.2 : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) : M (L.sub k))

/-- The pulled-back function at a point. -/
@[simp] theorem pullbackFun_apply (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ)
    (k : ℕ) (z : ℝ × L.Q) :
    L.pullbackFun u k z = u (L.sub k) z.1
      ((L.chart k z.2 : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) : M (L.sub k)) :=
  rfl

/-- **The pulled-back functions are smooth** on `(c, d) × domain` when the original ones are
smooth on `(c, d) × M (sub k)`. -/
theorem contMDiffOn_pullbackFun (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ)
    {c d : ℝ} (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo c d ×ˢ univ)) (k : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (L.pullbackFun u k)
      (Ioo c d ×ˢ (L.domain : Set L.Q)) := by
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × L.Q => (z.1,
        ((L.chart k z.2 : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (L.sub k))) :
          M (L.sub k)))) (Ioo c d ×ˢ (L.domain : Set L.Q)) :=
    contMDiffOn_fst.prodMk (contMDiff_subtype_val.comp_contMDiffOn
      ((L.chart k).contMDiffOn.comp contMDiffOn_snd
        fun z hz => L.closure_subset_source k (subset_closure hz.2)))
  exact (hu k).comp hmap fun z hz => ⟨hz.1, mem_univ _⟩

/-- **The pulled-back conjugate heat equation in engine time.** If the `u i` solve the conjugate
heat equation `-∂_σ u = Δ_{g(σ)} u - R_{g(σ)} u` on `((s + t)/2, t)`, the pulled-back functions
solve `∂_τ w = Δ_{m(τ)} w - R_{m(τ)} w` in the engine time `τ = t - σ ∈ (0, (t - s)/2)`, with
`m(τ) = pullback k (t - τ)`. -/
theorem hasDerivAt_pullbackFun_backward [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ) (k : ℕ) :
    ∀ τ ∈ Ioo 0 ((t - s) / 2), ∀ x : L.domain,
      HasDerivAt (fun τ' => L.pullbackFun u k ((timeReflection t).symm τ', x.val))
        (laplacian (LeviCivita (L.pullback k (t - τ))) (L.pullback k (t - τ))
            (fun z : L.domain => L.pullbackFun u k ((timeReflection t).symm τ, z.val)) x +
          -metricScalarAt (L.pullback k (t - τ)) x *
            L.pullbackFun u k ((timeReflection t).symm τ, x.val)) τ := by
  intro τ hτ x
  have hσ : t - τ ∈ Ioo ((s + t) / 2) t := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hslice : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u (L.sub k) (t - τ)) univ :=
    (hu k).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      fun z _ => ⟨hσ, mem_univ z⟩
  have hlap := laplacian_localPull_of_contMDiffOn (g (L.sub k) (t - τ)) (L.domainMap k)
    (L.isLocalDiffeomorph_domainMap k) isOpen_univ hslice x (mem_univ _)
  have hR := metricScalarAt_localPull (g (L.sub k) (t - τ)) (L.domainMap k)
    (L.isLocalDiffeomorph_domainMap k) x
  rw [← L.pullback_eq_localPullMetric] at hlap hR
  have hd := (hPDE k (t - τ) hσ (L.domainMap k x)).comp τ ((hasDerivAt_id' τ).const_sub t)
  have key : laplacian (LeviCivita (L.pullback k (t - τ))) (L.pullback k (t - τ))
        (fun z : L.domain => L.pullbackFun u k ((timeReflection t).symm τ, z.val)) x +
      -metricScalarAt (L.pullback k (t - τ)) x *
        L.pullbackFun u k ((timeReflection t).symm τ, x.val) =
      -(laplacian (LeviCivita (g (L.sub k) (t - τ))) (g (L.sub k) (t - τ))
          (u (L.sub k) (t - τ)) (L.domainMap k x) -
        metricScalarAt (g (L.sub k) (t - τ)) (L.domainMap k x) *
          u (L.sub k) (t - τ) (L.domainMap k x)) * -1 := by
    change laplacian (LeviCivita (L.pullback k (t - τ))) (L.pullback k (t - τ))
        (u (L.sub k) (t - τ) ∘ L.domainMap k) x +
      -metricScalarAt (L.pullback k (t - τ)) x * u (L.sub k) (t - τ) (L.domainMap k x) = _
    rw [hlap, hR]
    ring
  rw [key]
  exact hd

/-- **The pulled-back heat equation in engine time.** If the `u i` solve the heat equation
`∂_σ u = Δ_{g(σ)} u` on `((s + t)/2, t)`, the pulled-back functions solve
`∂_τ w = Δ_{m(τ)} w` in the engine time `τ = T - (t - σ) ∈ (0, T)`, `T = (t - s)/2`, with
`m(τ) = pullback k (t - (T - τ))`. -/
theorem hasDerivAt_pullbackFun_forward [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R) (u : ∀ i, ℝ → M i → ℝ)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x) σ)
    (k : ℕ) :
    ∀ τ ∈ Ioo 0 ((t - s) / 2), ∀ x : L.domain,
      HasDerivAt
        (fun τ' => L.pullbackFun u k ((forwardTime t ((t - s) / 2)).symm τ', x.val))
        (laplacian (LeviCivita (L.pullback k (t - ((t - s) / 2 - τ))))
          (L.pullback k (t - ((t - s) / 2 - τ)))
          (fun z : L.domain => L.pullbackFun u k ((forwardTime t ((t - s) / 2)).symm τ, z.val))
          x) τ := by
  intro τ hτ x
  have hσ : t - ((t - s) / 2 - τ) ∈ Ioo ((s + t) / 2) t :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hslice : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u (L.sub k) (t - ((t - s) / 2 - τ))) univ :=
    (hu k).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      fun z _ => ⟨hσ, mem_univ z⟩
  have hlap := laplacian_localPull_of_contMDiffOn (g (L.sub k) (t - ((t - s) / 2 - τ)))
    (L.domainMap k) (L.isLocalDiffeomorph_domainMap k) isOpen_univ hslice x (mem_univ _)
  rw [← L.pullback_eq_localPullMetric] at hlap
  have hd := (hPDE k _ hσ (L.domainMap k x)).comp τ
    (((hasDerivAt_id' τ).const_sub ((t - s) / 2)).const_sub t)
  have key : laplacian (LeviCivita (L.pullback k (t - ((t - s) / 2 - τ))))
        (L.pullback k (t - ((t - s) / 2 - τ)))
        (fun z : L.domain => L.pullbackFun u k ((forwardTime t ((t - s) / 2)).symm τ, z.val))
        x =
      laplacian (LeviCivita (g (L.sub k) (t - ((t - s) / 2 - τ))))
          (g (L.sub k) (t - ((t - s) / 2 - τ))) (u (L.sub k) (t - ((t - s) / 2 - τ)))
          (L.domainMap k x) * -(-1) := by
    change laplacian (LeviCivita (L.pullback k (t - ((t - s) / 2 - τ))))
        (L.pullback k (t - ((t - s) / 2 - τ)))
        (u (L.sub k) (t - ((t - s) / 2 - τ)) ∘ L.domainMap k) x = _
    rw [hlap]
    ring
  rw [key]
  exact hd

end Functions

section Coefficients

/-- **Eventual ellipticity of the pulled-back flows along a time map.** For times `ψ τ` in a
closed window `[c, t]`, `(s + t)/2 < c < t`, the Euclidean principal coefficients of
`τ ↦ pullback n (ψ τ)` are eventually symmetric and uniformly elliptic on compact chart sets, by
the convergence of the local flow limit (`exists_eventual_chart_ellipticity_closed_window`). -/
theorem exists_eventual_ellipticity (L : LocalFlowLimit g y hst r R) {c : ℝ}
    (hac : (s + t) / 2 < c) (hct : c < t) (ψ : ℝ → ℝ) {J : Set ℝ}
    (hψ : ∀ τ ∈ J, ψ τ ∈ Icc c t) (p : L.domain)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ n in atTop, ∀ τ ∈ J, ∀ w ∈ K,
      (Matrix.of (fun i j => parabolicChartPrincipalCoefficient
        (fun τ' => L.pullback n (ψ τ')) p i j (parabolicPoint τ w))).IsHermitian ∧
      ∀ z : Fin (Module.finrank ℝ E) → ℝ, ell * (∑ i, z i ^ 2) ≤
        ∑ i, ∑ j, parabolicChartPrincipalCoefficient (fun τ' => L.pullback n (ψ τ')) p i j
          (parabolicPoint τ w) * z i * z j := by
  have hK' := hK.image (toEuclidean (E := E)).symm.continuous
  have hKt' : (toEuclidean (E := E)).symm '' K ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
    rintro w ⟨x, hx, rfl⟩
    exact hKt hx
  obtain ⟨hsymm, ell, hell, he⟩ := exists_eventual_chart_ellipticity_closed_window
    (toSolutionOn L.limit (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
    L.isSolutionOn_limit hac hct subset_rfl subset_rfl L.pullback
    (L.metric.restrictOpen L.domain) (L.tendsto_window hac.le) p hK' hKt'
  refine ⟨ell, hell, ?_⟩
  filter_upwards [he] with n hn
  intro τ hτ w hw
  have hw' : (toEuclidean (E := E)).symm w ∈ (toEuclidean (E := E)).symm '' K := ⟨w, hw, rfl⟩
  refine ⟨?_, fun z => ?_⟩
  · simpa only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
      parabolicPoint_space, chartInvGramOnE_def] using hsymm n (ψ τ) (hψ τ hτ) _ hw'
  · simpa only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
      parabolicPoint_space, chartInvGramOnE_def] using hn (ψ τ) (hψ τ hτ) _ hw' z

/-- **Eventual lower bound of the chart volume densities of the pulled-back flows** along a time
map with values in a closed window `[c, t]`, `(s + t)/2 < c < t`, on compact chart sets
(`exists_eventual_chartDensity_lower_bound_closed_window`). -/
theorem exists_eventual_chartDensity_lower_bound (L : LocalFlowLimit g y hst r R) {c : ℝ}
    (hac : (s + t) / 2 < c) (hct : c < t) (ψ : ℝ → ℝ) {J : Set ℝ}
    (hψ : ∀ τ ∈ J, ψ τ ∈ Icc c t) (p : L.domain)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ τ ∈ J, ∀ w ∈ K,
      δ ≤ chartDensityOnE (L.pullback n (ψ τ)) p ((toEuclidean (E := E)).symm w) := by
  have hK' := hK.image (toEuclidean (E := E)).symm.continuous
  have hKt' : (toEuclidean (E := E)).symm '' K ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
    rintro w ⟨x, hx, rfl⟩
    exact hKt hx
  obtain ⟨δ, hδ, -, he⟩ := exists_eventual_chartDensity_lower_bound_closed_window
    (toSolutionOn L.limit (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
    L.isSolutionOn_limit hac hct subset_rfl subset_rfl L.pullback
    (L.metric.restrictOpen L.domain) (L.tendsto_window hac.le) p hK' hKt'
  exact ⟨δ, hδ, he.mono fun n hn τ hτ w hw => hn (ψ τ) (hψ τ hτ) _ ⟨w, hw, rfl⟩⟩

/-- **The coefficient hypotheses for the pulled-back conjugate heat equation.** In the engine
time `τ = t - σ ∈ (0, (t - s)/2)`, the metric families `τ ↦ pullback n (t - τ)` with potentials
`-R_{pullback n (t - τ)}` converge to `τ ↦ limit (t - τ)` with potential `-R_{limit (t - τ)}` in
the sense of `ParabolicCoefficientConvergence`, when the original flows are solutions on an
interval containing the convergence window. -/
theorem parabolicCoefficientConvergence_backward [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular) :
    ParabolicCoefficientConvergence L.domain ((t - s) / 2)
      (fun n τ => L.pullback n (t - τ)) (fun τ => L.limit (t - τ))
      (fun n τ x => -metricScalarAt (L.pullback n (t - τ)) x)
      (fun τ x => -metricScalarAt (L.limit (t - τ)) x) where
  contDiffOn := by
    intro p a b ha hab hb
    have hc1 : (s + t) / 2 < t - b := by linarith
    have hc2 : t - b < t := by linarith
    have hJ : ∀ τ ∈ Icc a b, t - τ ∈ Icc (t - b) t := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    exact ⟨fun n => contDiffOn_backward_euclidean_coefficients
        (toSolutionOn (L.pullback n) (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
        (L.isSolutionOn_pullback_window n (hS n) hslab hreg) hc1 hc2 rfl subset_rfl t p hJ,
      contDiffOn_backward_euclidean_coefficients
        (toSolutionOn L.limit (RealTimeInterval.closed ((s + t) / 2) t (midpoint_le hst)))
        L.isSolutionOn_limit hc1 hc2 rfl subset_rfl t p hJ⟩
  tendstoUniformlyOn := by
    intro p a b ha hab hb K hK hKt q m
    have hc1 : (s + t) / 2 < ((s + t) / 2 + (t - b)) / 2 := by linarith
    have hc2 : ((s + t) / 2 + (t - b)) / 2 < t := by linarith
    exact L.tendstoUniformlyOn_backward_coefficient_jets hS hslab hreg hc1 hc2 t p
      (uniqueDiffOn_Icc hab) isCompact_Icc
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) hK hKt q m
  elliptic := by
    intro p a b ha hab hb K hK hKt
    exact L.exists_eventual_ellipticity (c := t - b) (by linarith) (by linarith)
      (fun τ => t - τ) (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) p hK hKt

/-- **The coefficient hypotheses for the pulled-back heat equation.** In the engine time
`τ = T - (t - σ) ∈ (0, T)`, `T = (t - s)/2`, the metric families
`τ ↦ pullback n (t - (T - τ))` with zero potential converge to `τ ↦ limit (t - (T - τ))` in the
sense of `ParabolicCoefficientConvergence`: the coefficients are the reflections, at engine time
`T - τ`, of the backward ones. -/
theorem parabolicCoefficientConvergence_forward [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular) :
    ParabolicCoefficientConvergence L.domain ((t - s) / 2)
      (fun n τ => L.pullback n (t - ((t - s) / 2 - τ)))
      (fun τ => L.limit (t - ((t - s) / 2 - τ))) (fun _ _ _ => 0) (fun _ _ => 0) where
  contDiffOn := by
    intro p a b ha hab hb
    have hbwd := (L.parabolicCoefficientConvergence_backward hS hslab hreg).contDiffOn p
      (a := (t - s) / 2 - b) (b := (t - s) / 2 - a) (by linarith) (by linarith) (by linarith)
    have he : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ((t - s) / 2 - z.1, z.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hm : MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        ((t - s) / 2 - z.1, z.2))
        (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target))
        (Icc ((t - s) / 2 - b) ((t - s) / 2 - a) ×ˢ
          ((toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target)) :=
      fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
    refine ⟨fun n => ⟨fun i j => (((hbwd.1 n).1 i j).comp he.contDiffOn hm).congr
          fun z _ => ?_, ((hbwd.1 n).2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
        (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ => rfl⟩,
      fun i j => ((hbwd.2.1 i j).comp he.contDiffOn hm).congr fun z _ => ?_,
      (hbwd.2.2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
      (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ => rfl⟩ <;>
    simp only [Function.comp_apply, parabolicChartPrincipalCoefficient,
      parabolicChartDriftCoefficient, parabolicChartChristoffelCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space]
  tendstoUniformlyOn := by
    intro p a b ha hab hb K hK hKt q m
    have hj := (L.parabolicCoefficientConvergence_backward hS hslab hreg).tendstoUniformlyOn p
      (a := (t - s) / 2 - b) (b := (t - s) / 2 - a) (by linarith) (by linarith) (by linarith)
      hK hKt q m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have h := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub
        (fun n τ w => parabolicChartPrincipalCoefficient (fun τ' => L.pullback n (t - τ')) p i j
          (parabolicPoint τ w))
        (fun τ w => parabolicChartPrincipalCoefficient (fun τ' => L.limit (t - τ')) p i j
          (parabolicPoint τ w)) ((t - s) / 2) a b K q m (hj.1 i j)
      simp only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at h ⊢
      exact h
    · have h := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub
        (fun n τ w => ∑ k, parabolicChartDriftCoefficient (fun τ' => L.pullback n (t - τ')) p k
          (parabolicPoint τ w) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        (fun τ w => ∑ k, parabolicChartDriftCoefficient (fun τ' => L.limit (t - τ')) p k
          (parabolicPoint τ w) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        ((t - s) / 2) a b K q m hj.2.1
      simp only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
        parabolicChartChristoffelCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at h ⊢
      exact h
    · exact Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun n z _ => by simpa using hε
  elliptic := by
    intro p a b ha hab hb K hK hKt
    exact L.exists_eventual_ellipticity (c := t - ((t - s) / 2 - a)) (by linarith)
      (by linarith) (fun τ => t - ((t - s) / 2 - τ))
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) p hK hKt

end Coefficients

section Density

/-- **The local scalar bound for pulled-back conjugate heat densities.** Let the original flows be
solutions on an interval containing the convergence window and let `u i ≥ 0` be smooth solutions
of the conjugate heat equation on `((s + t)/2, t)` whose slice masses on the chart images
`chart_k(domain)` are at most `M₀`. Then in the engine time `τ = t - σ` the pulled-back functions
are eventually uniformly bounded on every chart cylinder `[a, b] × B̄(x₀, r)` with
`0 < a₀ < a < b < (t - s)/2` and `B̄(x₀, ρ) ⊆ U_p`, `r < ρ ≤ 1`: the slice-mass bound of the core
(`exists_eventual_bound_of_chart_mass`), with the chart masses transported by the injective local
isometry `domainMap` and the chart densities bounded below by the convergence. -/
theorem exists_eventual_density_bound [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    (u : ∀ i, ℝ → M i → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ)
    (hu0 : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x, 0 ≤ u (L.sub k) σ x)
    (hmass : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t,
      ∫⁻ x in Subtype.val '' (L.chart k '' (L.domain : Set L.Q)), ENNReal.ofReal (u (L.sub k) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀)
    (p : L.domain) {a₀ a b ρ r' : ℝ} (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (ha₀ : 0 < a₀) (ha₀a : a₀ < a) (hab : a < b) (hbT : b < (t - s) / 2) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hrρ : r' < ρ)
    (hball : closedBall x₀ ρ ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ M' : ℝ≥0, ∀ᶠ n in atTop, ∀ τ ∈ Icc a b, ∀ w ∈ closedBall x₀ r',
      |L.pullbackFun u n ((timeSpacetimeChart 𝓘(ℝ, E) (timeReflection t) L.domain p).symm
        (τ, w))| ≤ M' := by
  have hwin : ∀ τ ∈ Icc a₀ b, t - τ ∈ Ioo ((s + t) / 2) t := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1, ha₀]⟩
  obtain ⟨δ, hδ, hdens⟩ := L.exists_eventual_chartDensity_lower_bound (c := t - b)
    (J := Icc a₀ b) (by linarith) (by linarith) (fun τ => t - τ)
    (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1, ha₀]⟩) p (isCompact_closedBall x₀ ρ)
    hball
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (L.pullbackFun u n)
      ((timeReflection t ⁻¹' Ioo 0 ((t - s) / 2)) ×ˢ (L.domain : Set L.Q)) := by
    rw [preimage_timeReflection_Ioo]
    exact L.contMDiffOn_pullbackFun u hu n
  have hKt : (toEuclidean (E := E)) ⁻¹' closedBall x₀ ρ ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
    intro w hw
    have hh := hball hw
    change (toEuclidean (E := E)).symm ((toEuclidean (E := E)) w) ∈
      (extChartAt 𝓘(ℝ, E) p).target at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  refine exists_eventual_bound_of_chart_mass (contDiff_timeReflection_symm t)
    (L.parabolicCoefficientConvergence_backward hS hslab hreg) (L.pullbackFun u) hf
    (L.hasDerivAt_pullbackFun_backward u hu hPDE) p x₀ ha₀ ha₀a hab hbT hρ hρ1 hrρ hball
    (fun n τ w => chartDensityOnE (L.pullback n (t - τ)) p ((toEuclidean (E := E)).symm w))
    hδ hM₀ (Eventually.of_forall fun n τ hτ w _ => hu0 n (t - τ) (hwin τ hτ) _)
    (hdens.mono fun n hn τ hτ w hw => hn τ hτ w (ball_subset_closedBall hw))
    (Eventually.of_forall fun n τ hτ => ?_)
  let _ : MeasurableSpace L.domain := borel L.domain
  have _ : BorelSpace L.domain := ⟨rfl⟩
  have hσ := hwin τ hτ
  have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u (L.sub n) (t - τ)) :=
    contMDiffOn_univ.mp ((hu n).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      fun z _ => ⟨hσ, mem_univ z⟩)
  have hmeas : Measurable fun x : L.domain => u (L.sub n) (t - τ) (L.domainMap n x) :=
    (hslice.continuous.comp (L.contMDiff_domainMap n).continuous).measurable
  have h1 := lintegral_euclidean_chartDensity_le (L.pullback n (t - τ)) p
    (isCompact_closedBall x₀ ρ) hKt ball_subset_closedBall
    (fun x => u (L.sub n) (t - τ) (L.domainMap n x)) hmeas
  have h2 := setLIntegral_image_of_injective_local_isometry (L.pullback n (t - τ))
    (g (L.sub n) (t - τ)) (L.domainMap n) (L.isLocalDiffeomorph_domainMap n)
    (L.injective_domainMap n) (L.pullback_inner_domainMap n (t - τ)) univ
    (fun x => ENNReal.ofReal (u (L.sub n) (t - τ) x))
  rw [Measure.restrict_univ, L.image_domainMap_univ] at h2
  exact h1.trans (h2.symm.le.trans (hmass n (t - τ) hσ))

end Density

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
