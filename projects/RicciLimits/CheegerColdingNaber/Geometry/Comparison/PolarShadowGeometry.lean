/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.EndpointHalf

/-! Canonical normal polar coordinates are continuous and injective on
the minimizing domain, and points on one minimizing ray satisfy the actual
metric triangle equality needed for the corrected CC I radial shadow. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.NormalCoordinates Integral.Measure
open scoped Manifold ContDiff _root_.Topology ENNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- The canonical normal polar map is continuous. -/
theorem normalPolarMap_continuous
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) :
    Continuous (normalPolarMap g hEnorm p) := by
  exact (intrinsicFiber_smooth g hEnorm p).continuous.comp
    ((normalFrame g p).continuous.comp
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)))

omit [T2Space (TangentBundle I M)] in
/-- The normal polar map is injective before the cut locus. -/
theorem normalPolarMap_injOn_domain
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) (p : M) :
    InjOn (normalPolarMap g hEnorm p) (normalPolarDomain g hEnorm p) := by
  intro z hz w hw h
  have hzt := riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p z.1 hz
  have hwt := riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p w.1 hw
  have ht : z.2 = w.2 := by
    have hh := congrArg (fun y => riemannianEDist I p y) h
    change riemannianEDist I p (normalPolarMap g hEnorm p z) = ENNReal.ofReal z.2 at hzt
    change riemannianEDist I p (normalPolarMap g hEnorm p w) = ENNReal.ofReal w.2 at hwt
    rw [hzt, hwt] at hh
    have hh' := congrArg ENNReal.toReal hh
    simpa only [ENNReal.toReal_ofReal hz.1.le, ENNReal.toReal_ofReal hw.1.le] using hh'
  have hv := (exp_inj_segmentInt g hEnorm p) hz.2 hw.2 h
  have huv := (normalFrame g p).injective hv
  rw [ht] at huv
  exact Prod.ext (Subtype.ext ((smul_right_injective E hw.1.ne') huv)) ht

omit [T2Space (TangentBundle I M)] in
/-- Ordered points on one minimizing ray satisfy exact distance addition. -/
theorem normalPolar_distance_add
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : Metric.sphere (0 : E) 1) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (hs : s ∈ normalPolarRayDomain g hEnorm p u) :
    riemannianEDist I p (normalPolarMap g hEnorm p (u, t)) +
      riemannianEDist I (normalPolarMap g hEnorm p (u, t))
        (normalPolarMap g hEnorm p (u, s)) =
      riemannianEDist I p (normalPolarMap g hEnorm p (u, s)) := by
  have htD : t ∈ normalPolarRayDomain g hEnorm p u := by
    rw [normalPolarRayDomain_eq_cutTime] at hs ⊢
    exact ⟨ht, (ENNReal.ofReal_le_ofReal hts).trans_lt hs.2⟩
  have hpt := riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u htD
  have hps := riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u hs
  have hmap (r : ℝ) : normalPolarMap g hEnorm p (u, r) =
      intrinsicGeodesic g hEnorm p (normalFrame g p (u : E)) r := by
    change intrinsicGeodesic g hEnorm p (normalFrame g p (r • (u : E))) 1 = _
    rw [map_smul, intrinsicGeodesic_smul]
  have hunit : g.inner p (normalFrame g p (u : E)) (normalFrame g p (u : E)) = 1 :=
    (normalUnitTangent g p u).property
  have hdist : riemannianEDist I (normalPolarMap g hEnorm p (u, t))
      (normalPolarMap g hEnorm p (u, s)) ≤ ENNReal.ofReal (s - t) := by
    rw [hmap t, hmap s]
    simpa only [hunit, Real.sqrt_one, one_mul] using
      intrinsicGeodesic_riemannianEDist_le g hEnorm p (normalFrame g p (u : E)) hts
  apply le_antisymm _ Manifold.riemannianEDist_triangle
  calc
    _ ≤ ENNReal.ofReal t + ENNReal.ofReal (s - t) := add_le_add hpt.le hdist
    _ = ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_add ht.le (sub_nonneg.mpr hts), add_sub_cancel]
    _ = _ := hps.symm
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
