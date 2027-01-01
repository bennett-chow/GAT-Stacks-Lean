/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HalfSegmentJacobian


/-! Integrated latter-half minimizing-segment estimates in actual polar coordinates.
Source: Cheeger--Colding 1996, Theorem 2.11, (2.19)--(2.21), printed pp. 199--200. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Integral.Measure

private theorem lintegral_half_bound {S T : Set ℝ} (hS : MeasurableSet S)
    (J e : ℝ → ℝ≥0∞) (hJ : ∀ s, J s ≠ ⊤) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hsub : ∀ s ∈ S, Icc (s / 2) s ⊆ T)
    (hcomp : ∀ s ∈ S, ∀ t ∈ Icc (s / 2) s, J s ≤ C * J t) :
    (∫⁻ s in S, J s * ∫⁻ t in Icc (s / 2) s, e t) ≤
      C * volume S * ∫⁻ t in T, e t * J t := by
  have hpoint (s : ℝ) (hs : s ∈ S) :
      J s * (∫⁻ t in Icc (s / 2) s, e t) ≤ C * ∫⁻ t in T, e t * J t := by
    calc
      _ = ∫⁻ t in Icc (s / 2) s, J s * e t :=
        (lintegral_const_mul' (J s) e (hJ s)).symm
      _ ≤ ∫⁻ t in Icc (s / 2) s, C * (e t * J t) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        calc
          _ ≤ (C * J t) * e t := mul_le_mul' (hcomp s hs t ht) le_rfl
          _ = _ := by ac_rfl
      _ = C * ∫⁻ t in Icc (s / 2) s, e t * J t :=
        lintegral_const_mul' C _ hC
      _ ≤ C * ∫⁻ t in T, e t * J t :=
        mul_le_mul' le_rfl (lintegral_mono_set (hsub s hs))
  calc
    _ ≤ ∫⁻ _s in S, C * ∫⁻ t in T, e t * J t := setLIntegral_mono' hS hpoint
    _ = _ := by rw [setLIntegral_const]; ac_rfl

section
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

/-- Integrated latter-half segment estimate along one actual minimizing radial ray.
The endpoint set may be any measurable subset of the available ray. -/
theorem lintegral_half_segment_polar_le
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) (u : Metric.sphere (0 : E) 1)
    {q R : ℝ} (hq : 0 ≤ q) {S : Set ℝ} (hS : MeasurableSet S)
    (hSsub : S ⊆ normalPolarRayDomain g hEnorm p u ∩ Iio R)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) :
    (∫⁻ s in S, ENNReal.ofReal (normalPolarJacobian g hEnorm p s u) *
      ∫⁻ t in Icc (s / 2) s, e (normalPolarMap g hEnorm p (u, t))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * volume S *
        ∫⁻ t in normalPolarRayDomain g hEnorm p u ∩ Iio R,
          e (normalPolarMap g hEnorm p (u, t)) *
            ENNReal.ofReal (normalPolarJacobian g hEnorm p t u) := by
  apply lintegral_half_bound hS
    (fun s => ENNReal.ofReal (normalPolarJacobian g hEnorm p s u))
    (fun t => e (normalPolarMap g hEnorm p (u, t))) (fun _ => ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top
  · intro s hs t ht
    have hsdom := (hSsub hs).1
    have hspos : 0 < s := hsdom.1
    have htpos : 0 < t := by linarith [ht.1]
    have htcut : ENNReal.ofReal t < cutTime g hEnorm p (normalUnitTangent g p u) := by
      rw [normalPolarRayDomain_eq_cutTime] at hsdom
      exact (ENNReal.ofReal_le_ofReal ht.2).trans_lt hsdom.2
    refine ⟨?_, ht.2.trans_lt (hSsub hs).2⟩
    rw [normalPolarRayDomain_eq_cutTime]
    exact ⟨htpos, htcut⟩
  · intro s hs t ht
    have hsdom := (hSsub hs).1
    have hspos : 0 < s := hsdom.1
    have h := normalPolarJacobian_le_of_half_segment g hEnorm hn p u hq
      (by linarith [ht.1]) ht.2 (by linarith [ht.1]) (hSsub hs).2 hsdom hRic
    have he := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul (by positivity)] at he

/-- Nonnegative functions integrate on actual metric balls by normal polar
coordinates restricted to the minimizing ray domain. -/
theorem lintegral_ball_eq_normalPolar
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (R : ℝ) (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ y in {y : M | riemannianEDist I p y < ENNReal.ofReal R},
      e y ∂riemannianVolumeMeasure I M g) =
      ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ t in normalPolarRayDomain g hEnorm p u ∩ Iio R,
          e (normalPolarMap g hEnorm p (u, t)) *
            ENNReal.ofReal (normalPolarJacobian g hEnorm p t u)
          ∂(volume : Measure ℝ)
        ∂(volume : Measure E).toSphere := by
  let B : Set M := {y : M | riemannianEDist I p y < ENNReal.ofReal R}
  have hdist : Continuous (fun y : M => riemannianEDist I p y) :=
    (continuous_riemannianEDist_to (I := I) p).congr (fun _ => Manifold.riemannianEDist_comm)
  have hB : MeasurableSet B := (isOpen_lt hdist continuous_const).measurableSet
  have hpolar := lintegral_polarJacobian_minimizingInterior g hEnorm p
    (B.indicator e) (he.indicator hB)
  rw [lintegral_indicator hB] at hpolar
  rw [hpolar]
  apply lintegral_congr
  intro u
  rw [inter_comm, ← setLIntegral_indicator measurableSet_Iio]
  apply setLIntegral_congr_fun (measurableSet_normalPolarRayDomain g hEnorm p u)
  intro t ht
  have hmem : normalPolarMap g hEnorm p (u, t) ∈ B ↔ t ∈ Iio R := by
    change riemannianEDist I p (normalPolarMap g hEnorm p (u, t)) < ENNReal.ofReal R ↔ t < R
    rw [normalPolarMap, riemannianEDist_normalPolar_eq_of_mem_rayDomain g hEnorm p u ht]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le
  by_cases htR : t ∈ Iio R
  · change B.indicator e (normalPolarMap g hEnorm p (u, t)) * _ = _
    rw [Set.indicator_of_mem (hmem.mpr htR), Set.indicator_of_mem htR]
  · change B.indicator e (normalPolarMap g hEnorm p (u, t)) * _ = _
    rw [Set.indicator_of_notMem (fun h => htR (hmem.mp h)),
      Set.indicator_of_notMem htR, zero_mul]

/-- The full angular integral of the latter half of all minimizing radial
segments is bounded by the actual ball integral, independently of collapse. -/
theorem lintegral_half_segments_le_ball_integral
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {q R : ℝ} (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∫⁻ u : Metric.sphere (0 : E) 1,
      ∫⁻ s in normalPolarRayDomain g hEnorm p u ∩ Iio R,
        ENNReal.ofReal (normalPolarJacobian g hEnorm p s u) *
          (∫⁻ t in Icc (s / 2) s, e (normalPolarMap g hEnorm p (u, t)))
        ∂(volume : Measure ℝ)
      ∂(volume : Measure E).toSphere) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)) * ENNReal.ofReal R *
        ∫⁻ y in {y : M | riemannianEDist I p y < ENNReal.ofReal R},
          e y ∂riemannianVolumeMeasure I M g := by
  rw [lintegral_ball_eq_normalPolar g hEnorm p R e he]
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro u
  have hS : MeasurableSet (normalPolarRayDomain g hEnorm p u ∩ Iio R) :=
    (measurableSet_normalPolarRayDomain g hEnorm p u).inter measurableSet_Iio
  have h := lintegral_half_segment_polar_le g hEnorm hn p u hq hS (Subset.refl _) hRic e
  have hmass : volume (normalPolarRayDomain g hEnorm p u ∩ Iio R) ≤ ENNReal.ofReal R := by
    have hsub : normalPolarRayDomain g hEnorm p u ∩ Iio R ⊆ Ioo (0 : ℝ) R :=
      fun t ht => ⟨ht.1.1, ht.2⟩
    simpa only [Real.volume_Ioo, sub_zero] using measure_mono (μ := volume) hsub
  exact h.trans (mul_le_mul' (mul_le_mul' le_rfl hmass) le_rfl)
end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
