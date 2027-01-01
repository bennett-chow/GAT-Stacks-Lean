/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.Radial
import DifferentialGeometry.Geometry.Geodesic.Naturality.MetricLocality
import DifferentialGeometry.Geometry.Geodesic.Flow.VelocityLift
import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
import Mathlib.Topology.Connected.LocallyConnected


/-! # Local metric agreement preserves actual exponential segments

Source: Chapter4, `l:stationary:local_radial_hessian_error` in the complete
working V151 manuscript. This local estimate does not close Theorem 5.5.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Geodesic

/-- Local metric agreement along a geodesic preserves its initial data, including
the actual velocity; the neighborhood at time zero is needed for that velocity. -/
theorem IsGeodesicOnWithInitial.congr_metric
    {g g' : SmoothRiemannianMetric I M} {γ : ℝ → M} {J : Set ℝ}
    {p : M} {v : TangentSpace I p}
    (h : IsGeodesicOnWithInitial g γ J p v) (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    (heq : ∀ t ∈ J, ∀ᶠ x in 𝓝 (γ t), ∀ a b : TangentSpace I x,
      g.inner x a b = g'.inner x a b) : IsGeodesicOnWithInitial g' γ J p v := by
  have hgeo : IsGeodesicOn g γ J :=
    fun t ht => (h.isGeodesicAt (hJ.mem_nhds ht)).hasGeodesicEquationAt g
  have hc : ContinuousOn γ J :=
    fun t ht => (h.isGeodesicAt (hJ.mem_nhds ht)).continuousAt.continuousWithinAt
  have hgeo' := (isGeodesicOn_iff_of_metric_eventuallyEq g g' heq).mp hgeo
  obtain ⟨F, hproj, hF0, hF⟩ := h
  have hsrc : (F 0).proj ∈ (chartAt H (γ 0)).source := by
    rw [hproj 0]
    exact mem_chart_source H (γ 0)
  have hchart := (isMIntegralCurveAt_geodesicVectorFieldChart_iff g (γ 0) hsrc).mpr
    (hF.isMIntegralCurveAt (hJ.mem_nhds h0))
  have hvel := IsMIntegralCurveAt.mfderiv_proj_one hchart hsrc
  have hcurve : (fun t => (F t).proj) = γ := funext hproj
  rw [hcurve] at hvel
  have hlift : velocityLift (I := I) γ 0 = F 0 := by
    apply TotalSpace.ext (hproj 0).symm
    exact heq_of_eq hvel
  refine ⟨velocityLift (I := I) γ, fun _ => rfl, hlift.trans hF0, ?_⟩
  exact isMIntegralCurveOn_velocityLift g' hJ hgeo' hc

end Geodesic

namespace Exponential
open Geodesic

/-- Agreement on an open region containing the entire radial segment preserves
both membership in the exponential domain and the actual exponential endpoint.
No complete source or minimizing property is assumed. -/
theorem expMap_eq_of_metric_eqOn_segment [T2Space (TangentBundle I M)]
    (g g' : SmoothRiemannianMetric I M) {p : M} {v : TangentSpace I p} {W : Set M}
    (hW : IsOpen W) (heq : ∀ x ∈ W, g.inner x = g'.inner x)
    (hv : v ∈ expDomain g p)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, expMap g p (t • v) ∈ W) :
    v ∈ expDomain g' p ∧ expMap g' p v = expMap g p v := by
  obtain ⟨γ, J, hJ, _, hspan, hγ, hrad⟩ :=
    exists_isGeodesicOnWithInitial_eqOn_expMap (g := g) (p := p) (v := v) (r := 1)
      (by simpa only [one_smul] using hv)
  have hc : ContinuousOn γ J :=
    fun t ht => (hγ.isGeodesicAt (hJ.mem_nhds ht)).continuousAt.continuousWithinAt
  let U := J ∩ γ ⁻¹' W
  have hU : IsOpen U := hc.isOpen_inter_preimage hJ hW
  have hI : Icc (0 : ℝ) 1 ⊆ U := by
    intro t ht
    have htJ := hspan (by simpa only [uIcc_of_le zero_le_one] using ht)
    exact ⟨htJ, by change γ t ∈ W; rw [hrad htJ]; exact hseg t ht⟩
  let K := connectedComponentIn U 0
  have hK : IsOpen K := hU.connectedComponentIn
  have hIK : Icc (0 : ℝ) 1 ⊆ K :=
    isPreconnected_Icc.subset_connectedComponentIn (by simp) hI
  have hKJ : K ⊆ J := fun t ht => (connectedComponentIn_subset U 0 ht).1
  have h0K : (0 : ℝ) ∈ K := hIK (by simp)
  have h1K : (1 : ℝ) ∈ K := hIK (by simp)
  have hγ' : IsGeodesicOnWithInitial g' γ K p v := by
    apply (hγ.mono hKJ).congr_metric hK h0K
    intro t ht
    filter_upwards [hW.mem_nhds (connectedComponentIn_subset U 0 ht).2] with x hx
    intro a b
    rw [heq x hx]
  refine ⟨⟨γ, K, hK, isPreconnected_connectedComponentIn, h0K, h1K, hγ'⟩, ?_⟩
  change maximalGeodesic g' p v 1 = expMap g p v
  rw [maximalGeodesic_eqOn g' hK isPreconnected_connectedComponentIn h0K hγ' h1K]
  simpa only [one_smul] using hrad (hKJ h1K)

end Exponential
end DifferentialGeometry.Geometry.Riemannian
end
