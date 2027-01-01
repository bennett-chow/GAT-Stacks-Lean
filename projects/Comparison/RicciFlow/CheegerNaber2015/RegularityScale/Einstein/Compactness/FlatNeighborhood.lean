/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Realization
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothCoefficients.Metric
import RicciFlow.CheegerNaber2015.CodimensionTwo.DistanceCoordinates.LocalIsometry
import RicciFlow.CheegerNaber2015.RegularityScale.Euclidean
import DifferentialGeometry.Geometry.Curvature.DerivativeIsometry

/-! # Vanishing curvature of a smooth coefficient metric on a locally Euclidean metric limit -/

noncomputable section
open Set Filter Metric Manifold
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle
variable {n : ℕ}
local notation "E" => Coordinates n

/-- A homeomorphism of open subspaces viewed as an ambient partial homeomorphism. -/
private theorem exists_ambient_partialHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (U : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens Y)
    (f : U ≃ₜ V) (p : U) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = U ∧ e.target = V ∧ ∀ x : U, e x = (f x : Y) := by
  let j := U.openPartialHomeomorphSubtypeCoe ⟨p⟩
  let k := V.openPartialHomeomorphSubtypeCoe ⟨f p⟩
  let e := (j.symm.transHomeomorph f).trans k
  refine ⟨e, by simp [e, j, k], by simp [e, j, k], fun x => ?_⟩
  change (f (j.symm (x : X)) : Y) = _
  have hx : j.symm (x : X) = x := j.left_inv (show x ∈ j.source from mem_univ _)
  rw [hx]

theorem MetricCoefficientChart.exists_distance_chart {r s ρ : ℝ}
    {G : C(coordinateBall n r, MetricCoefficients n)} {Y : Type*} [MetricSpace Y]
    {p : Y} {hsr : s ≤ r} (C : MetricCoefficientChart G hsr p ρ) (hs : 0 < s)
    {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)} (HG : IsCoefficientMetric G hsr g) :
    let z : coordinateBall n s := ⟨0, mem_ball_self hs⟩
    ∃ e : OpenPartialHomeomorph (coordinateBall n s) Y, z ∈ e.source ∧ e z = p ∧
      ∀ x ∈ e.source, ∀ y ∈ e.source, edist (e x) (e y) = riemannianEDistOf g x y := by
  intro z
  let V : TopologicalSpace.Opens Y := ⟨ball p ρ, isOpen_ball⟩
  obtain ⟨e, hsrc, _, he⟩ := exists_ambient_partialHomeomorph C.source V C.chart ⟨0, C.zero_mem⟩
  let O := coordinateBall n s
  let j := O.openPartialHomeomorphSubtypeCoe ⟨z⟩
  let A := j.trans e
  have h0 : z ∈ A.source := ⟨mem_univ _, hsrc ▸ C.zero_mem⟩
  have happ (x : O) (hx : x ∈ A.source) : (x : E) ∈ C.source := by
    have hh : (x : E) ∈ e.source := hx.2
    rwa [hsrc] at hh
  have ha (x : O) (hx : x ∈ A.source) : A x = (C.chart ⟨(x : E), happ x hx⟩ : Y) :=
    he ⟨(x : E), happ x hx⟩
  refine ⟨A, h0, (ha z h0).trans C.center, ?_⟩
  intro x hx y hy
  rw [ha x hx, ha y hy, C.distance, HG.riemannianEDistOf_eq]

/-- A Euclidean metric ball in the ambient limit forces zero invariant curvature at the
center of every smooth metric realizing the same coefficient distances. -/
theorem MetricCoefficientChart.curvature_eq_zero_of_euclidean_ball
    [NeZero (Module.finrank ℝ (Coordinates n))] {r s ρ d : ℝ}
    {G : C(coordinateBall n r, MetricCoefficients n)} {Y : Type*} [MetricSpace Y]
    {p : Y} {hsr : s ≤ r} (C : MetricCoefficientChart G hsr p ρ) (hs : 0 < s)
    {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)} (HG : IsCoefficientMetric G hsr g)
    (hd : 0 < d) (J : ball p d ≃ᵢ ball (0 : E) d) :
    riemannCurvatureNorm g ⟨0, mem_ball_self hs⟩ = 0 := by
  let z : coordinateBall n s := ⟨0, mem_ball_self hs⟩
  obtain ⟨e, hz, he, hdist⟩ := C.exists_distance_chart hs HG
  let U : TopologicalSpace.Opens Y := ⟨ball p d, isOpen_ball⟩
  let V : TopologicalSpace.Opens E := ⟨ball 0 d, isOpen_ball⟩
  obtain ⟨f, hfU, _, hf⟩ := exists_ambient_partialHomeomorph U V J.toHomeomorph
    ⟨p, mem_ball_self hd⟩
  let F := e.trans f
  have hzF : z ∈ F.source := ⟨hz, by
    change e z ∈ f.source
    rw [show e z = p from he, hfU]
    exact mem_ball_self hd⟩
  let W : TopologicalSpace.Opens (coordinateBall n s) := ⟨F.source, F.open_source⟩
  have hfe (x : coordinateBall n s) (hx : x ∈ W) : e x ∈ U := by
    have hh : e x ∈ f.source := hx.2
    rwa [hfU] at hh
  have hF (x : coordinateBall n s) (hx : x ∈ W) : F x = (J ⟨e x, hfe x hx⟩ : E) :=
    hf ⟨e x, hfe x hx⟩
  have hD (x : coordinateBall n s) (hx : x ∈ W) (y : coordinateBall n s) (hy : y ∈ W) :
      riemannianEDistOf euclideanMetric (F x) (F y) = riemannianEDistOf g x y := by
    rw [show riemannianEDistOf euclideanMetric (F x) (F y) = edist (F x) (F y) from
      (IsRiemannianManifold.out (I := 𝓡 n) (F x) (F y)).symm, hF x hx, hF y hy]
    exact (J.isometry.edist_eq _ _).trans (hdist x hx.1 y hy.1)
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F W := fun x hx =>
    (contMDiffAt_of_local_riemannianEDistOf_eq g euclideanMetric F hx (W.isOpen.mem_nhds hx)
      hD).contMDiffWithinAt
  have hm (x : coordinateBall n s) (hx : x ∈ W) (v w : E) :=
    inner_mfderiv_of_local_riemannianEDistOf_eq g euclideanMetric F hx (W.isOpen.mem_nhds hx) hD v w
  have H := normSq_iterCov_metricRm04_of_metric_isometry_on_open g euclideanMetric W F hsm
    (fun x hx v w => (hm x hx v w).symm) 0 ⟨z, hzF⟩
  exact (congrArg Real.sqrt H).trans (riemannCurvatureNorm_euclidean (F z))

end DifferentialGeometry.HarmonicRadius
