import Continuation.SignatureNormalChart.NormalChart
import Continuation.SignatureNormalChart.RadialEquation

/-! The original four-choice exponential radius and its consequences. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open Geodesic Exponential NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

lemma exists_metric_ball_subset_expMapDiffeo_source
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      Metric.ball (0 : E) r₀ ⊆ (expMapDiffeo (I := I) g p).source := by
  classical
  have h_open : IsOpen (expMapDiffeo (I := I) g p).source :=
    (expMapDiffeo (I := I) g p).open_source
  have h_mem : (0 : E) ∈ (expMapDiffeo (I := I) g p).source :=
    zero_mem_expMapDiffeo_source (I := I) g p
  exact Metric.isOpen_iff.mp h_open (0 : E) h_mem

def expMapC2Radius (g : SmoothRiemannianMetric I M) (p : M) : ℝ :=
  min (Classical.choose (Exponential.expMap_contMDiffAt_infty_of_norm_lt (I := I) g p))
    (min
      (Classical.choose
        (radial_maximalGeodesic_hasGeodesicEquationAt_of_small (I := I) g p))
      (min
        (Classical.choose
          (Exponential.maximalGeodesic_rescale_at_one_of_small (I := I) g p))
        (Classical.choose
          (exists_metric_ball_subset_expMapDiffeo_source (I := I) g p))))

lemma expMapC2Radius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < expMapC2Radius (I := I) g p := by
  rw [expMapC2Radius, lt_min_iff, lt_min_iff, lt_min_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Classical.choose_spec
      (Exponential.expMap_contMDiffAt_infty_of_norm_lt (I := I) g p)).1
  · exact (Classical.choose_spec
      (radial_maximalGeodesic_hasGeodesicEquationAt_of_small (I := I) g p)).1
  · exact (Classical.choose_spec
      (Exponential.maximalGeodesic_rescale_at_one_of_small (I := I) g p)).1
  · exact (Classical.choose_spec
      (exists_metric_ball_subset_expMapDiffeo_source (I := I) g p)).1

theorem expMap_contMDiffAt_infty_of_norm_lt_radius
    (g : SmoothRiemannianMetric I M) (p : M) {w : E}
    (hw : ‖w‖ < expMapC2Radius (I := I) g p) :
    ContMDiffAt 𝓘(ℝ, E) I ∞
      (fun u : E => (expMap (I := I) g p (show TangentSpace I p from u) : M)) w := by
  have hle : expMapC2Radius (I := I) g p ≤
      Classical.choose
        (Exponential.expMap_contMDiffAt_infty_of_norm_lt (I := I) g p) := by
    rw [expMapC2Radius]
    exact min_le_left _ _
  exact (Classical.choose_spec
    (Exponential.expMap_contMDiffAt_infty_of_norm_lt (I := I) g p)).2 w
      (lt_of_lt_of_le hw hle)

lemma expMap_contMDiffAt2_of_norm_lt_radius
    (g : SmoothRiemannianMetric I M) (p : M) {w : E}
    (hw : ‖w‖ < expMapC2Radius (I := I) g p) :
    ContMDiffAt 𝓘(ℝ, E) I 2
      (fun u : E => (expMap (I := I) g p (show TangentSpace I p from u) : M)) w :=
  (expMap_contMDiffAt_infty_of_norm_lt_radius (I := I) g p hw).of_le
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))

lemma radial_hasGeodesicEquationAt_of_norm_lt_radius
    (g : SmoothRiemannianMetric I M) (p : M) {v : TangentSpace I p}
    (hv : @norm E _ v < expMapC2Radius (I := I) g p) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    Geodesic.HasGeodesicEquationAt (I := I) g
      (fun s : ℝ => maximalGeodesic (I := I) g p v s) t := by
  have hle : expMapC2Radius (I := I) g p ≤
      Classical.choose
        (radial_maximalGeodesic_hasGeodesicEquationAt_of_small (I := I) g p) := by
    rw [expMapC2Radius]
    exact (min_le_right _ _).trans (min_le_left _ _)
  exact (Classical.choose_spec
    (radial_maximalGeodesic_hasGeodesicEquationAt_of_small (I := I) g p)).2
      (lt_of_lt_of_le hv hle) t ht

lemma maximalGeodesic_rescale_of_norm_lt_radius
    (g : SmoothRiemannianMetric I M) (p : M) {v : TangentSpace I p}
    (hv : @norm E _ v < expMapC2Radius (I := I) g p) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    maximalGeodesic (I := I) g p (t • v) 1 = maximalGeodesic (I := I) g p v t := by
  have hle : expMapC2Radius (I := I) g p ≤
      Classical.choose
        (Exponential.maximalGeodesic_rescale_at_one_of_small (I := I) g p) := by
    rw [expMapC2Radius]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  exact (Classical.choose_spec
    (Exponential.maximalGeodesic_rescale_at_one_of_small (I := I) g p)).2
      (lt_of_lt_of_le hv hle) t ht

lemma ball_subset_normalChartAt_target
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    x ∈ (NormalCoordinates.normalChartAt (I := I) g p).target := by
  rw [NormalCoordinates.normalChartAt_target_eq]
  refine (Classical.choose_spec
    (exists_metric_ball_subset_expMapDiffeo_source (I := I) g p)).2 ?_
  rw [Metric.mem_ball, dist_zero_right]
  apply lt_of_lt_of_le hx
  rw [expMapC2Radius]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

lemma mem_expMapDiffeo_source_of_norm_lt_radius
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source := by
  have := ball_subset_normalChartAt_target (I := I) g p hx
  rwa [NormalCoordinates.normalChartAt_target_eq] at this

lemma mem_expDomain_of_norm_lt_radius
    (g : SmoothRiemannianMetric I M) (p : M) {x : E}
    (hx : ‖x‖ < expMapC2Radius (I := I) g p) :
    (show TangentSpace I p from x) ∈ expDomain (I := I) g p := by
  classical
  have hsrc : x ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hx
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem_expDomain (I := I) g p
  · by_contra hcon
    have hjunk : expMap (I := I) g p (show TangentSpace I p from x) = p :=
      expMap_of_not_mem_expDomain (I := I) hcon
    have hΦx : NormalCoordinates.expMapDiffeo (I := I) g p x = p := by
      rw [NormalCoordinates.expMapDiffeo_apply_eq (I := I) g p hsrc]; exact hjunk
    have hΦ0 : NormalCoordinates.expMapDiffeo (I := I) g p (0 : E) = p :=
      NormalCoordinates.expMapDiffeo_zero (I := I) g p
    have h0src : (0 : E) ∈ (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
      NormalCoordinates.zero_mem_expMapDiffeo_source (I := I) g p
    have hinj : Set.InjOn (NormalCoordinates.expMapDiffeo (I := I) g p)
        (NormalCoordinates.expMapDiffeo (I := I) g p).source :=
      (NormalCoordinates.expMapDiffeo (I := I) g p).toPartialEquiv.injOn
    exact hx0 (hinj hsrc h0src (by rw [hΦx, hΦ0]))

end DifferentialGeometry.Geometry.Riemannian
