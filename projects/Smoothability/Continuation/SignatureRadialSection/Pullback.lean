import Continuation.SignatureRadialSection.SpatialSection
import Continuation.SignatureRadialSection.Rescaling

/-! The original spatial radial section restricts to the original chosen radial transport. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

namespace NormalCoordinates

theorem normalChartAt_expMap_smul (g : SmoothRiemannianMetric I M) (p : M) (v : E) (s : ℝ)
    (hsv : s • v ∈ (normalChartAt g p).target) :
    normalChartAt g p (expMap g p (show TangentSpace I p from s • v)) = s • v := by
  rw [← normalChartAt_symm_apply g p hsv]
  exact normalChartAt_right_inv g p hsv

end NormalCoordinates
namespace Variation

lemma expMap_mem_normalChartAt_source_of_norm_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {X : TangentSpace I p} {s : ℝ}
    (hs : @norm E _ (s • X) < expMapC2Radius (I := I) g p) :
    expMap (I := I) g p (s • X) ∈ (normalChartAt (I := I) g p).source := by
  have hsrcE : s • (X : E) ∈ (expMapDiffeo (I := I) g p).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hs
  have hmap : expMapDiffeo (I := I) g p (s • (X : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • X) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  rwa [normalChartAt_source_eq (I := I) g p]

private lemma radialParallelTransportSection_congr_initial_vector (g : SmoothRiemannianMetric I M)
    (p : M) (η₀ : TangentSpace I p) {a b : TangentSpace I p}
    (ha : @norm E _ a < radialRadius (I := I) g p) (hb : @norm E _ b < radialRadius (I := I) g p)
    (hab : a = b) (t : ℝ) :
    radialParallelTransportSection g p ha η₀ t = radialParallelTransportSection g p hb η₀ t := by
  subst b
  rfl

theorem radialTransportSection_pullback_eq (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) {X : TangentSpace I p} (hX : @norm E _ X < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    radialTransportSection g p η₀ (expMap (I := I) g p (s • X)) =
      radialParallelTransportSection g p hX η₀ s := by
  classical
  have hs_norm : @norm E _ (s • X) < expMapC2Radius (I := I) g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hX
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs_norm_radius : @norm E _ (s • X) < radialRadius (I := I) g p := by
    let w : E := X
    have hnorm : @norm E _ (s • X) ≤ @norm E _ X := by
      change ‖s • w‖ ≤ ‖w‖
      rw [norm_smul, Real.norm_eq_abs]
      have habs : |s| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg w)).trans_eq (one_mul _)
    exact lt_of_le_of_lt hnorm hX
  have hv : normalChartAt (I := I) g p (expMap (I := I) g p (s • X)) = (s • X : E) :=
    normalChartAt_expMap_smul (I := I) g p (X : E) s (ball_subset_normalChartAt_target
      (I := I) g p hs_norm)
  have hcond : expMap (I := I) g p (s • X) ∈ (normalChartAt (I := I) g p).source ∧
      ‖normalChartAt (I := I) g p (expMap (I := I) g p (s • X))‖ < radialRadius (I := I) g p := by
    constructor
    · exact expMap_mem_normalChartAt_source_of_norm_lt_radialRadius (I := I) g p hs_norm
    · rw [hv]
      exact hs_norm_radius
  have hcond_model :
      @norm E _ ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (normalChartAt (I := I) g p (expMap (I := I) g p (s • X)))) <
          radialRadius (I := I) g p := by
    change ‖normalChartAt (I := I) g p (expMap (I := I) g p (s • X))‖ < _
    exact hcond.2
  apply (tangentSpaceModelContinuousLinearEquiv (I := I)
    (expMap (I := I) g p (s • X))).injective
  rw [radialTransportSection, dite_eq_left hcond]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hEq : radialParallelTransportSection (I := I) g p
      (v := (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm
        (normalChartAt (I := I) g p (expMap (I := I) g p (s • X))))
      hcond_model η₀ 1 =
    radialParallelTransportSection (I := I) g p (v := s • X) hs_norm_radius η₀ 1 := by
    exact radialParallelTransportSection_congr_initial_vector (I := I) g p η₀
      hcond_model
      hs_norm_radius
      (by
        apply (tangentSpaceModelContinuousLinearEquiv (I := I) p).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using hv)
      1
  have hscale := radialParallelTransportSection_rescale (I := I) g p hX η₀
    (hc := hs) (t := 1) ⟨by norm_num, le_rfl⟩
  rw [smul_eq_mul, mul_one] at hscale
  simpa only [tangentSpaceModelContinuousLinearEquiv_apply] using
    congrArg (fun z => (z : E)) (hEq.trans hscale)

/-- The original spatial radial extension takes its prescribed value at the center. -/
theorem radialTransportSection_center (g : SmoothRiemannianMetric I M) (p : M)
    (η₀ : TangentSpace I p) : radialTransportSection g p η₀ p = η₀ := by
  have hzero : @norm E _ (0 : TangentSpace I p) < radialRadius g p := by
    change ‖(0 : E)‖ < radialRadius g p
    simpa only [norm_zero] using radialRadius_pos g p
  have h := radialTransportSection_pullback_eq g p η₀ hzero
    (s := 0) ⟨by norm_num, by norm_num⟩
  rw [radialCurve_zero, radialParallelTransportSection_initial] at h
  exact h

end Variation
end DifferentialGeometry.Geometry.Riemannian
