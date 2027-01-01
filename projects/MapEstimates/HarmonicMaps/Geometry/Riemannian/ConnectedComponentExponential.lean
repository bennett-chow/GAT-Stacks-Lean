/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.Defs
import DifferentialGeometry.Geometry.Geodesic.Maximal.Uniqueness
import DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype
import DifferentialGeometry.Geometry.Geodesic.Flow.VelocityLift
import DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative
import DifferentialGeometry.Topology.Manifold.ConnectedComponent
import DifferentialGeometry.Topology.Manifold.OpenTarget
import DifferentialGeometry.Topology.FiberBundle.Separation

/-! # Actual geodesics and exponentials on a connected component

Restriction of the original metric preserves local geodesic existence, its raw
exponential domain and its actual endpoint. The inclusion differential records
the tangent identification. The equality also respects the existing basepoint
totalization outside the common domain. No completeness or ambient sigma
compactness is required; dimension zero is included.
-/

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Geodesic

private theorem withInitial_iff_equation_start_velocity
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {J : Set ℝ}
    {p : M} {v : TangentSpace I p} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    IsGeodesicOnWithInitial g γ J p v ↔
      IsGeodesicOn g γ J ∧ ContinuousOn γ J ∧ γ 0 = p ∧
        mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) = v := by
  constructor
  · intro h
    have hgeo : IsGeodesicOn g γ J :=
      fun t ht => (h.isGeodesicAt (hJ.mem_nhds ht)).hasGeodesicEquationAt g
    have hc : ContinuousOn γ J :=
      fun t ht => (h.isGeodesicAt (hJ.mem_nhds ht)).continuousAt.continuousWithinAt
    refine ⟨hgeo, hc, h.start_eq, ?_⟩
    obtain ⟨F, hproj, hF0, hF⟩ := h
    have hsrc : (F 0).proj ∈ (chartAt H (γ 0)).source := by
      rw [hproj 0]
      exact mem_chart_source H (γ 0)
    have hchart := (isMIntegralCurveAt_geodesicVectorFieldChart_iff g (γ 0) hsrc).mpr
      (hF.isMIntegralCurveAt (hJ.mem_nhds h0))
    have hvel := IsMIntegralCurveAt.mfderiv_proj_one hchart hsrc
    have hcurve : (fun t => (F t).proj) = γ := funext hproj
    rw [hcurve] at hvel
    exact hvel.trans (congrArg (fun w : TangentBundle I M => (w.snd : E)) hF0)
  · rintro ⟨hgeo, hc, hstart, hvel⟩
    refine ⟨velocityLift (I := I) γ, fun _ => rfl, ?_,
      isMIntegralCurveOn_velocityLift g hJ hgeo hc⟩
    apply TotalSpace.ext hstart
    exact heq_of_eq hvel

private theorem withInitial_congr_on_open
    (g : SmoothRiemannianMetric I M) {γ γ' : ℝ → M} {J : Set ℝ}
    {p : M} {v : TangentSpace I p} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    (hγ : IsGeodesicOnWithInitial g γ J p v) (heq : EqOn γ' γ J) :
    IsGeodesicOnWithInitial g γ' J p v := by
  obtain ⟨hgeo, hc, hstart, hvel⟩ :=
    (withInitial_iff_equation_start_velocity g hJ h0).mp hγ
  apply (withInitial_iff_equation_start_velocity g hJ h0).mpr
  refine ⟨?_, hc.congr heq, (heq h0).trans hstart, ?_⟩
  · intro t ht
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at (heq ht)
      (eventuallyEq_of_mem (hJ.mem_nhds ht) (fun s hs => heq hs)) (hgeo t ht)
  · have hgerm : γ' =ᶠ[𝓝 (0 : ℝ)] γ :=
      eventuallyEq_of_mem (hJ.mem_nhds h0) (fun t ht => heq ht)
    have hd : (mfderiv 𝓘(ℝ) I γ' 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) :=
      DFunLike.congr_fun hgerm.mfderiv_eq (1 : ℝ)
    exact hd.trans hvel

variable [T2Space M]

private theorem withInitial_open_iff
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {γ : ℝ → U} {J : Set ℝ} {p : U} {v : TangentSpace I p}
    (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    IsGeodesicOnWithInitial (g.restrictOpen U) γ J p v ↔
      IsGeodesicOnWithInitial g (fun t => (γ t : M)) J (p : M) v := by
  constructor
  · intro h
    obtain ⟨hgeo, hc, hstart, hvel⟩ :=
      (withInitial_iff_equation_start_velocity (g.restrictOpen U) hJ h0).mp h
    apply (withInitial_iff_equation_start_velocity g hJ h0).mpr
    refine ⟨(geodesicOn_open_iff g U γ J).mp hgeo,
      continuous_subtype_val.comp_continuousOn hc, congrArg Subtype.val hstart, ?_⟩
    exact (DFunLike.congr_fun
      (DifferentialGeometry.Topology.mfderiv_subtypeVal_comp U γ 0) (1 : ℝ)).trans hvel
  · intro h
    obtain ⟨hgeo, hc, hstart, hvel⟩ :=
      (withInitial_iff_equation_start_velocity g hJ h0).mp h
    apply (withInitial_iff_equation_start_velocity (g.restrictOpen U) hJ h0).mpr
    refine ⟨(geodesicOn_open_iff g U γ J).mpr hgeo,
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hc, Subtype.ext hstart, ?_⟩
    exact (DFunLike.congr_fun
      (DifferentialGeometry.Topology.mfderiv_subtypeVal_comp U γ 0) (1 : ℝ)).symm.trans hvel

/-- Restricting the metric to an open connected component preserves existence
of an actual geodesic with the same initial vector at every queried time. -/
theorem hasGeodesicAt_restrictOpen_connectedComponent_iff
    (g : SmoothRiemannianMetric I M) (p : M)
    (x : connectedComponentOpen (I := I) p) (v : TangentSpace I x) (t : ℝ) :
    HasGeodesicAt (g.restrictOpen (connectedComponentOpen (I := I) p)) x v t ↔
      HasGeodesicAt g (x : M)
        (mfderiv I I (Subtype.val : connectedComponentOpen (I := I) p → M) x v) t := by
  rw [mfderiv_subtype_val_apply]
  let C := connectedComponentOpen (I := I) p
  constructor
  · rintro ⟨γ, J, hJ, hconn, h0, ht, hγ⟩
    exact ⟨fun s => (γ s : M), J, hJ, hconn, h0, ht,
      (withInitial_open_iff g C hJ h0).mp hγ⟩
  · rintro ⟨γ, J, hJ, hconn, h0, ht, hγ⟩
    have hc : ContinuousOn γ J :=
      fun s hs => (hγ.isGeodesicAt (hJ.mem_nhds hs)).continuousAt.continuousWithinAt
    have hmem : ∀ s ∈ J, γ s ∈ C := by
      have himage : γ '' J ⊆ connectedComponent (x : M) :=
        (hconn.image γ hc).subset_connectedComponent ⟨0, h0, hγ.start_eq⟩
      intro s hs
      change γ s ∈ connectedComponent p
      rw [connectedComponent_eq x.property]
      exact himage ⟨s, hs, rfl⟩
    classical
    let γC : ℝ → C := fun s => if hs : s ∈ J then ⟨γ s, hmem s hs⟩ else x
    have heq : EqOn (fun s => (γC s : M)) γ J := by
      intro s hs
      simp only [γC, dite_eq_left hs]
    have hproj : IsGeodesicOnWithInitial g (fun s => (γC s : M)) J (x : M) v :=
      withInitial_congr_on_open g hJ h0 hγ heq
    exact ⟨γC, J, hJ, hconn, h0, ht, (withInitial_open_iff g C hJ h0).mpr hproj⟩

end Geodesic

namespace Exponential

open Geodesic

variable [T2Space M]

/-- The original raw exponential domain is exactly preserved on a connected
component; source completeness and positive dimension are unnecessary. -/
theorem mem_expDomain_restrictOpen_connectedComponent_iff
    (g : SmoothRiemannianMetric I M) (p : M)
    (x : connectedComponentOpen (I := I) p) (v : TangentSpace I x) :
    v ∈ expDomain (g.restrictOpen (connectedComponentOpen (I := I) p)) x ↔
      mfderiv I I (Subtype.val : connectedComponentOpen (I := I) p → M) x v ∈
        expDomain g (x : M) :=
  hasGeodesicAt_restrictOpen_connectedComponent_iff g p x v 1

/-- The actual exponential endpoint is unchanged under component restriction.
The equality also respects the existing basepoint totalization outside the
common domain, so it is stated for every vector. -/
theorem expMap_restrictOpen_connectedComponent
    (g : SmoothRiemannianMetric I M) (p : M)
    (x : connectedComponentOpen (I := I) p) (v : TangentSpace I x) :
    (expMap (M := connectedComponentOpen (I := I) p)
      (g.restrictOpen (connectedComponentOpen (I := I) p)) x v : M) =
      expMap g (x : M)
        (mfderiv I I (Subtype.val : connectedComponentOpen (I := I) p → M) x v) := by
  rw [mfderiv_subtype_val_apply]
  have hdom := mem_expDomain_restrictOpen_connectedComponent_iff g p x v
  rw [mfderiv_subtype_val_apply] at hdom
  let C := connectedComponentOpen (I := I) p
  by_cases hv : v ∈ expDomain (g.restrictOpen C) x
  · obtain ⟨γ, J, hJ, hconn, h0, h1, hγ⟩ := hv
    have hproj := (Geodesic.withInitial_open_iff g C hJ h0).mp hγ
    calc
      (expMap (M := C) (g.restrictOpen C) x v : M) = (γ 1 : M) :=
        congrArg (Subtype.val : C → M)
          (maximalGeodesic_eqOn (g.restrictOpen C) hJ hconn h0 hγ h1)
      _ = expMap g (x : M) v :=
        (maximalGeodesic_eqOn g hJ hconn h0 hproj h1).symm
  · have hv' : (v : TangentSpace I (x : M)) ∉ expDomain g (x : M) :=
      fun h => hv (hdom.mpr h)
    rw [expMap_of_not_mem_expDomain hv, expMap_of_not_mem_expDomain hv']

end Exponential
end DifferentialGeometry.Geometry.Riemannian

end
