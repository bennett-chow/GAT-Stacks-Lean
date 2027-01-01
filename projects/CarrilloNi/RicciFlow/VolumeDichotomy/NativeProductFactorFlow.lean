/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.RicciFlow
import RicciFlow.Geometry.Metric.Family.EndpointPullback
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import DifferentialGeometry.Geometry.Curvature.Product
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Native Ricci flow of the actual factor, including closed time endpoints -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Actual native Ricci flow on a nondegenerate closed interval passes to an
actual fixed product factor, including its one-sided endpoint equations and
local coefficient extensions. Later completeness is not assumed. -/
theorem native_isRicciFlowOn_factor_of_global_product
    {a d : ℝ} (had : a < d) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : RicciFlow.Geometry.IsRicciFlowOn g (Icc a d))
    (q : ℝ → SmoothRiemannianMetric J N)
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M)
    (hprod : ∀ r ∈ Icc a d, Diffeomorph.pullbackMetricCross (g r) Φ =
      (q r).prod (euclideanMetric (E := ℝ))) :
    RicciFlow.Geometry.IsRicciFlowOn q (Icc a d) := by
  let f : N → M := fun x => Φ (x, 0)
  have hf : ContMDiff J I ∞ f :=
    Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hdf (x : N) (w : TangentSpace J x) :
      mfderiv J I f x w = mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (x, 0) (w, 0) := by
    have he := mfderiv_comp_apply (f := fun y : N => (y, (0 : ℝ))) (g := Φ) x
      (Φ.contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) w
    rw [mfderiv_prod_left] at he
    exact he
  have hinner (r : ℝ) (hr : r ∈ Icc a d) (x : N) (v w : TangentSpace J x) :
      (q r).inner x v w = (g r).inner (f x) (mfderiv J I f x v) (mfderiv J I f x w) := by
    rw [hdf, hdf]
    have he := congrArg (fun k : SmoothRiemannianMetric (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) =>
      k.inner (x, 0) (v, 0) (w, 0)) (hprod r hr)
    have hp := SmoothRiemannianMetric.prod_inner (q r) (euclideanMetric (E := ℝ))
      (x, 0) (v, 0) (w, 0)
    have hz : (euclideanMetric (E := ℝ)).inner (0 : ℝ) (0 : ℝ) (0 : ℝ) = 0 :=
      map_zero _
    have hp₀ : ((q r).prod (euclideanMetric (E := ℝ))).inner (x, 0) (v, 0) (w, 0) =
        (q r).inner x v w := by
      calc
        _ = (q r).inner x v w +
            (euclideanMetric (E := ℝ)).inner (0 : ℝ) (0 : ℝ) (0 : ℝ) := hp
        _ = _ := by rw [hz, add_zero]
    calc
      _ = ((q r).prod (euclideanMetric (E := ℝ))).inner (x, 0) (v, 0) (w, 0) := hp₀.symm
      _ = (Diffeomorph.pullbackMetricCross (g r) Φ).inner (x, 0) (v, 0) (w, 0) := he.symm
      _ = _ := Diffeomorph.pullbackMetricCross_inner (g r) Φ (x, 0) (v, 0) (w, 0)
  have hric (r : ℝ) (hr : r ∈ Icc a d) (x : N) (v w : TangentSpace J x) :
      ricciTensor (q r) x v w =
        ricciTensor (g r) (f x) (mfderiv J I f x v) (mfderiv J I f x w) := by
    rw [hdf, hdf]
    have hp := ricciTensor_productMetric (q r) (euclideanMetric (E := ℝ))
      (x, 0) (v, 0) (w, 0)
    have hz : ricciTensor (euclideanMetric (E := ℝ)) (0 : ℝ) (0 : ℝ) (0 : ℝ) = 0 :=
      map_zero _
    have hp₀ : ricciTensor ((q r).prod (euclideanMetric (E := ℝ)))
        (x, 0) (v, 0) (w, 0) = ricciTensor (q r) x v w := by
      calc
        _ = ricciTensor (q r) x v w +
            ricciTensor (euclideanMetric (E := ℝ)) (0 : ℝ) (0 : ℝ) (0 : ℝ) := hp
        _ = _ := by rw [hz, add_zero]
    have he := congrArg (fun k : SmoothRiemannianMetric (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) =>
      ricciTensor k (x, 0) (v, 0) (w, 0)) (hprod r hr)
    calc
      _ = ricciTensor ((q r).prod (euclideanMetric (E := ℝ))) (x, 0) (v, 0) (w, 0) := hp₀.symm
      _ = ricciTensor (Diffeomorph.pullbackMetricCross (g r) Φ) (x, 0) (v, 0) (w, 0) := he.symm
      _ = _ := ricciTensor_pullbackMetricCross (g r) Φ (x, 0) (v, 0) (w, 0)
  have hlocal : LocallySmoothOn q (Icc a d) :=
    locallySmoothOn_of_pullback_inner g had
      (hg.locallySmooth a (left_mem_Icc.mpr had.le) d (right_mem_Icc.mpr had.le) had.le)
      q f hf hinner
  refine ⟨?_, ?_⟩
  · intro c hc e he _
    exact hlocal.mono (Icc_subset_Icc hc.1 he.2)
  · intro r hr x v w
    have he := (hg.equation r hr (f x) (mfderiv J I f x v) (mfderiv J I f x w)).congr
      (fun s hs => hinner s hs x v w) (hinner r hr x v w)
    exact he.congr_deriv (congrArg (fun z : ℝ => -2 * z) (hric r hr x v w).symm)
end RicciFlow.VolumeDichotomy
