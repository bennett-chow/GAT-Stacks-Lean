/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticScalarRatio
import Mathlib.Tactic

/-!
# Distances and the vanishing curvature ratio on a finite Riemannian cover

The intrinsic distance changes by at most the diameter of the fiber of the
origin. Scalar curvature pulls back under the local Riemannian isometry.
-/

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.FiniteCoverCurvatureRatio

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [PreconnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [PreconnectedSpace N]

private local instance sourceOne : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance targetOne : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] [I.Boundaryless] [T2Space N] in
/-- If even the single fiber of the origin is finite, one finite additive
constant compares intrinsic distances from it to every point of the cover. -/
theorem finite_fiber_distance_comparison (h : SmoothRiemannianMetric I N)
    (π : M → N) (hπ : IsLocalDiffeomorph I I ∞ π) (hc : IsCoveringMap π) (p : M)
    (hf : (π ⁻¹' {π p}).Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : M,
      (riemannianEDistOf h (π p) (π y)).toReal ≤
        (riemannianEDistOf (localPullMetric h π hπ) p y).toReal ∧
      (riemannianEDistOf (localPullMetric h π hπ) p y).toReal ≤
        (riemannianEDistOf h (π p) (π y)).toReal + C := by
  let g := localPullMetric h π hπ
  obtain ⟨C, hC⟩ :=
    (hf.image (fun z => (riemannianEDistOf g p z).toReal)).bddAbove
  have hbound (z : M) (hz : π z = π p) : (riemannianEDistOf g p z).toReal ≤ C :=
    hC ⟨z, hz, rfl⟩
  have hC0 := (ENNReal.toReal_nonneg (a := riemannianEDistOf g p p)).trans (hbound p rfl)
  refine ⟨C, hC0, fun y => ?_⟩
  have hle := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph g h π hπ
    (c := 1) zero_lt_one (fun z v => by rw [one_mul, localPullMetric_inner]) p y
  have hshort : riemannianEDistOf h (π p) (π y) ≤ riemannianEDistOf g p y := by
    simpa using hle
  refine ⟨ENNReal.toReal_mono (riemannianEDistOf_ne_top g p y) hshort, ?_⟩
  have hlo : riemannianEDistOf g y p - ENNReal.ofReal C ≤ riemannianEDistOf h (π y) (π p) := by
    apply le_edistOf_of_coveringMap_localPullMetric g h hπ hc rfl
    intro z hz
    apply tsub_le_iff_right.mpr
    have hzC : riemannianEDistOf g z p ≤ ENNReal.ofReal C := by
      rw [riemannianEDistOf_comm g z p, ← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g p z)]
      exact ENNReal.ofReal_le_ofReal (hbound z hz)
    exact (riemannianEDistOf_triangle g y z p).trans (add_le_add_right hzC _)
  have hadd := tsub_le_iff_right.mp hlo
  rw [riemannianEDistOf_comm g y p, riemannianEDistOf_comm h (π y) (π p)] at hadd
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨riemannianEDistOf_ne_top h (π p) (π y), ENNReal.ofReal_ne_top⟩) hadd
  rw [ENNReal.toReal_add (riemannianEDistOf_ne_top h (π p) (π y)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hC0] at hreal
  exact hreal

/-- On a finite-sheeted smooth Riemannian covering with nonnegative scalar
curvature, a zero asymptotic scalar-curvature ratio lifts to zero upstairs. -/
theorem zero_ascr_lifts (h : SmoothRiemannianMetric I N)
    (π : M → N) (hπ : IsLocalDiffeomorph I I ∞ π) (hc : IsCoveringMap π) (p : M)
    (hf : (π ⁻¹' {π p}).Finite) (hR : ∀ x, 0 ≤ metricScalarAt (I := I) h x)
    (hzero : asymptoticScalarCurvatureRatio h (π p) = 0) :
    asymptoticScalarCurvatureRatio (localPullMetric h π hπ) p = 0 := by
  let g := localPullMetric h π hπ
  obtain ⟨C, hC, hdist⟩ := finite_fiber_distance_comparison h π hπ hc p hf
  by_contra hne
  obtain ⟨ε, _, hε, hsmall⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hne)
  have hε' : 0 < ε := ENNReal.ofReal_pos.mp hε
  have htail0 : asymptoticScalarCurvatureRatio h (π p) < ENNReal.ofReal (ε / 4) := by
    rw [hzero]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨r, hr⟩ := iInf_lt_iff.mp htail0
  obtain ⟨hrpos, htail⟩ := iInf_lt_iff.mp hr
  have hlarge := asymptoticScalarCurvatureRatio_le_tail g p (rho := max r C + C + 1)
    (by linarith [le_max_left r C])
  apply (not_lt_of_ge (hlarge.trans ?_)) hsmall
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  let d := (riemannianEDistOf h (π p) (π y)).toReal
  let D := (riemannianEDistOf g p y).toReal
  change max r C + C + 1 ≤ D at hy
  have hupper : D ≤ d + C := (hdist y).2
  have hd : r ≤ d := by linarith [le_max_left r C]
  have hC' : C ≤ d := by linarith [le_max_right r C]
  have hprod : ENNReal.ofReal (metricScalarAt (I := I) h (π y) * d ^ 2) <
      ENNReal.ofReal (ε / 4) := by
    exact (le_iSup₂ (f := fun z (_ : r ≤ (riemannianEDistOf h (π p) z).toReal) =>
      ENNReal.ofReal (metricScalarAt (I := I) h z * (riemannianEDistOf h (π p) z).toReal ^ 2))
      (π y) hd).trans_lt htail
  have hp := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_nonneg (hR (π y)) (sq_nonneg d))).mp hprod
  have hs : D ^ 2 ≤ (2 * d) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (by linarith : D ≤ 2 * d) 2
  apply ENNReal.ofReal_le_ofReal
  rw [metricScalarAt_localPull]
  change metricScalarAt (I := I) h (π y) * D ^ 2 ≤ ε
  nlinarith only [mul_le_mul_of_nonneg_left hs (hR (π y)), hp]

/-- For the glide quotient in the text, the base orbit has an integral shift
realizing zero horizontal cost; the orientation-cover orbit has an odd shift
of least absolute value one. These are actual attained minima of squared lengths. -/
theorem glide_cover_minima (T : ℝ) :
    IsLeast (Set.range (fun k : ℤ => (1 - (k : ℝ)) ^ 2 + T ^ 2)) (T ^ 2) ∧
    IsLeast (Set.range (fun k : ℤ => (1 - 2 * (k : ℝ)) ^ 2 + T ^ 2)) (1 + T ^ 2) := by
  constructor
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    linarith only [sq_nonneg (1 - (k : ℝ))]
  · refine ⟨⟨0, by norm_num⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) (by linarith : 1 ≤ 1 - 2 * (k : ℝ)) 2
      linarith
    · have hpos : 1 ≤ k := by omega
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) (by linarith : 1 ≤ 2 * (k : ℝ) - 1) 2
      nlinarith only [h]

end RicciFlow.FiniteCoverCurvatureRatio
