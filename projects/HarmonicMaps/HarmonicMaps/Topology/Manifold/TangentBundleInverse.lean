/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. Coordinate arguments use
DifferentialGeometry at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Bundle/TangentChart.lean and Geometry/Exponential/DiagonalExponential/LocalInverse.lean.
Adapted material remains under Apache License 2.0. See
LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
import DifferentialGeometry.Bundle.TangentChart
import DifferentialGeometry.Bundle.TangentSpace
import DifferentialGeometry.Geometry.Geodesic.Maximal.Rescaling
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ManifoldDerivative

/-!
# Invertibility from the actual tangent-bundle fiber derivative

For a differentiable tangent-bundle map to the base, injectivity of the
fixed-fiber derivative makes the derivative of the base-and-image map
invertible. The proof identifies the vertical slice in the actual tangent
chart and uses a triangular linear map; it does not assume a product chart or
an inverse map.

One pinned chart identity currently resides in Geodesic/Maximal/Rescaling.
That upstream import is retained for literal proof reuse; this generic module
has no project Riemannian dependency.
-/

section
noncomputable section
open Bundle Filter Function Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry

private theorem injective_of_fst_and_vertical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E × E →L[ℝ] E × E) (A : E →L[ℝ] E)
    (hfst : ∀ z, (D z).1 = z.1)
    (hvertical : ∀ w, D (0, w) = (0, A w))
    (hA : Injective A) : Injective D := by
  intro x y hxy
  have hfirst : x.1 = y.1 := by
    simpa only [hfst] using congrArg Prod.fst hxy
  have hx : x = (x.1, 0) + (0, x.2) := by ext <;> simp
  have hy : y = (y.1, 0) + (0, y.2) := by ext <;> simp
  have hv : D (0, x.2) = D (0, y.2) := by
    rw [hx, hy, map_add, map_add, hfirst] at hxy
    exact add_left_cancel hxy
  have hsecond : x.2 = y.2 := hA (by
    simpa only [hvertical] using congrArg Prod.snd hv)
  exact Prod.ext hfirst hsecond

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem tangent_chart_fiber (p : M) (u w : E) :
    extChartAt I.tangent (⟨p, u⟩ : TangentBundle I M)
        (⟨p, w⟩ : TangentBundle I M) = (extChartAt I p p, w) := by
  rw [TangentBundle.extChartAt_tangent_eq_at_proj]
  rw [TangentBundle.extChartAt_tangent_zero_apply_chartFiber (I := I) p
    (mem_chart_source H p)]
  rw [Geometry.Riemannian.Geodesic.chartFiberCoord_mk_self]

private theorem tangent_chart_symm_fiber (p : M) (u w : E) :
    (extChartAt I.tangent (⟨p, u⟩ : TangentBundle I M)).symm
        (extChartAt I p p, w) = (⟨p, w⟩ : TangentBundle I M) := by
  have hsrc : (⟨p, w⟩ : TangentBundle I M) ∈
      (extChartAt I.tangent (⟨p, u⟩ : TangentBundle I M)).source := by
    rw [extChartAt_source]
    exact (TangentBundle.mem_chart_source_iff (I := I) (M := M)
      (⟨p, w⟩ : TangentBundle I M) (⟨p, u⟩ : TangentBundle I M)).mpr
      (mem_chart_source H p)
  rw [← tangent_chart_fiber (I := I) p u w]
  exact (extChartAt I.tangent (⟨p, u⟩ : TangentBundle I M)).left_inv hsrc

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- For a differentiable map from the tangent bundle back to the base manifold,
the derivative of `(p,v) ↦ (p,f(p,v))` is invertible whenever the actual
fixed-fiber derivative at `(p,v)` is injective. This includes nonzero vectors. -/
theorem isInvertible_mfderiv_proj_prod_of_injective_fiber
    (f : TangentBundle I M → M) (p : M) (u : E)
    (hf : MDifferentiableAt I.tangent I f (⟨p, u⟩ : TangentBundle I M))
    (hvertical : Injective
      (mfderiv 𝓘(ℝ, E) I (fun w : E => f (⟨p, w⟩ : TangentBundle I M)) u)) :
    (mfderiv I.tangent (I.prod I)
      (fun q : TangentBundle I M => (q.proj, f q))
        (⟨p, u⟩ : TangentBundle I M)).IsInvertible := by
  classical
  let q : TangentBundle I M := ⟨p, u⟩
  let F : TangentBundle I M → M × M := fun z => (z.proj, f z)
  let c : E := extChartAt I p p
  let z₀ : E × E := (c, u)
  let C : E × E → E × E := writtenInExtChartAt I.tangent (I.prod I) q F
  let D : E × E →L[ℝ] E × E := fderiv ℝ C z₀
  let fₚ : E → M := fun w => f (⟨p, w⟩ : TangentBundle I M)
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I fₚ u
  have hqcoord : extChartAt I.tangent q q = z₀ :=
    tangent_chart_fiber (I := I) p u u
  have hproj : MDifferentiableAt I.tangent I
      (fun z : TangentBundle I M => z.proj) q :=
    (contMDiff_proj (TangentSpace I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt I.tangent (I.prod I) F q := hproj.prodMk hf
  have hC : DifferentiableAt ℝ C z₀ := by
    have h := hF.differentiableWithinAt_writtenInExtChartAt
    rw [ModelWithCorners.Boundaryless.range_eq_univ,
      differentiableWithinAt_univ, hqcoord] at h
    exact h
  have hD : HasFDerivAt C D z₀ := hC.hasFDerivAt
  have hfst_eq : (fun z => (C z).1) =ᶠ[𝓝 z₀] Prod.fst := by
    have ht : (extChartAt I.tangent q).target ∈ 𝓝 z₀ := by
      rw [← hqcoord]
      exact extChartAt_target_mem_nhds q
    filter_upwards [ht] with z hz
    have hc := (extChartAt I.tangent q).right_inv hz
    have hbase := congrArg Prod.fst hc
    rw [TangentBundle.extChartAt_tangent_apply_fst] at hbase
    change extChartAt I p
        ((extChartAt I.tangent q).symm z).proj = z.1 at hbase
    change (extChartAt (I.prod I) (p, f q)
      (((extChartAt I.tangent q).symm z).proj,
        f ((extChartAt I.tangent q).symm z))).1 = z.1
    rw [extChartAt_prod]
    exact hbase
  have hfstD : (ContinuousLinearMap.fst ℝ E E).comp D =
      ContinuousLinearMap.fst ℝ E E :=
    (hD.fst.congr_of_eventuallyEq hfst_eq.symm).unique hasFDerivAt_fst
  have hlaunch : MDifferentiableAt 𝓘(ℝ, E) I.tangent
      (fun w : E => (⟨p, w⟩ : TangentBundle I M)) u :=
    (contMDiff_tangentFiber (I := I) (n := ∞) p).contMDiffAt.mdifferentiableAt (by simp)
  have hfp : MDifferentiableAt 𝓘(ℝ, E) I fₚ u := hf.comp u hlaunch
  have hchart : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I (fₚ u)) (fₚ u)
      (ContinuousLinearMap.id ℝ E) := by
    have h := (mdifferentiableAt_extChartAt (I := I)
      (mem_chart_source H (fₚ u))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  have hA : HasFDerivAt ((extChartAt I (fₚ u)) ∘ fₚ) A u := by
    have h := hasMFDerivAt_iff_hasFDerivAt.mp (hchart.comp u hfp.hasMFDerivAt)
    simpa only [ContinuousLinearMap.id_comp] using! h
  have hfiber_eq : (fun w : E => C (c, w)) =
      (fun w : E => (c, extChartAt I (fₚ u) (fₚ w))) := by
    funext w
    change extChartAt (I.prod I) (p, f q)
      (F ((extChartAt I.tangent q).symm (c, w))) = _
    rw [tangent_chart_symm_fiber (I := I) p u w]
    rw [extChartAt_prod]
    rfl
  have hinr : D.comp ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) =
      (0 : E →L[ℝ] E).prod A := by
    have haff : HasFDerivAt (fun w : E => (c, w))
        ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) u :=
      (hasFDerivAt_const c u).prodMk (hasFDerivAt_id u)
    have hcomp : HasFDerivAt (fun w : E => C (c, w))
        (D.comp ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) u :=
      hD.comp u haff
    have hpair : HasFDerivAt (fun w : E => (c, extChartAt I (fₚ u) (fₚ w)))
        ((0 : E →L[ℝ] E).prod A) u :=
      (hasFDerivAt_const c u).prodMk hA
    rw [hfiber_eq] at hcomp
    exact hcomp.unique hpair
  have hDinj : Injective D := by
    apply injective_of_fst_and_vertical D A
    · intro z
      exact DFunLike.congr_fun hfstD z
    · intro w
      exact DFunLike.congr_fun hinr w
    · exact hvertical
  have hDsurj : Surjective D := LinearMap.surjective_of_injective hDinj
  have hDinv : D.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective D
      (LinearMap.ker_eq_bot.mpr hDinj) (LinearMap.range_eq_top.mpr hDsurj), rfl⟩
  apply hF.isInvertible_mfderiv_iff.mpr
  rw [hqcoord]
  exact hDinv

end Bundle
end DifferentialGeometry

end
end
