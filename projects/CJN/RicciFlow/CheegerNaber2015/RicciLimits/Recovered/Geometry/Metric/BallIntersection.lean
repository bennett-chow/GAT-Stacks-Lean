/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz

/-! Interior balls inside intersections with a fixed Riemannian ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every ball centered in a closed Riemannian ball meets its open interior in
a ball with radius one quarter of the smaller of the two original radii. -/
theorem exists_riemannianBall_subset_inter_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {x : M}
    (hx : x ∈ riemannianClosedBallOf g o R) :
    ∃ y : M, riemannianBallOf g y (min r R / 4) ⊆
      riemannianBallOf g o R ∩ riemannianBallOf g x r := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  have he (a b : M) : edist a b = riemannianEDistOf g a b :=
    IsRiemannianManifold.out (I := I) a b
  have hball (a : M) (s : ℝ) : riemannianBallOf g a s = Metric.ball a s := by
    ext b
    change riemannianEDistOf g a b < ENNReal.ofReal s ↔ dist b a < s
    rw [← he, edist_dist, dist_comm a b, ENNReal.ofReal_lt_ofReal_iff']
    exact and_iff_left_of_imp (fun h => dist_nonneg.trans_lt h)
  have hD : dist o x ≤ R := by
    change riemannianEDistOf g o x ≤ ENNReal.ofReal R at hx
    rwa [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff hR.le] at hx
  have hrealD : (riemannianEDist I o x).toReal = dist o x := by
    rw [← IsRiemannianManifold.out, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let s : ℝ := min r R
  let t : ℝ := 1 - s / (2 * R)
  have hs : 0 < s := lt_min hr hR
  have hsR : s ≤ R := min_le_right _ _
  have hsr : s ≤ r := min_le_left _ _
  have hfrac : 0 ≤ s / (2 * R) ∧ s / (2 * R) ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have ht : 0 ≤ t ∧ t ≤ 1 := by dsimp [t]; constructor <;> linarith [hfrac.1, hfrac.2]
  let y := minJoin g hEnorm o x t
  have hleft : dist o y ≤ dist o x * t := by
    have h := minJoin_edist_le g hEnorm o x ht.1
    rw [hrealD] at h
    change riemannianEDistOf g o y ≤ ENNReal.ofReal (dist o x * t) at h
    rwa [← he, edist_dist,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg dist_nonneg ht.1)] at h
  have hright : dist y x ≤ dist o x * (1 - t) := by
    have h := intrinsicGeodesic_riemannianEDist_le g hEnorm o (minimizingVec g hEnorm o x)
      (s := t) (t := 1) ht.2
    change riemannianEDist I (minJoin g hEnorm o x t) (minJoin g hEnorm o x 1) ≤ _ at h
    rw [minJoin_one, minimizingVec_len, hrealD] at h
    change riemannianEDistOf g y x ≤ ENNReal.ofReal (dist o x * (1 - t)) at h
    rwa [← he, edist_dist,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg dist_nonneg (sub_nonneg.mpr ht.2))] at h
  have hleft' : dist o y ≤ R - s / 2 := by
    apply hleft.trans
    calc
      dist o x * t ≤ R * t := mul_le_mul_of_nonneg_right hD ht.1
      _ = R - s / 2 := by dsimp [t]; field_simp
  have hright' : dist y x ≤ s / 2 := by
    apply hright.trans
    calc
      dist o x * (1 - t) ≤ R * (1 - t) :=
        mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr ht.2)
      _ = s / 2 := by dsimp [t]; field_simp; ring
  refine ⟨y, ?_⟩
  simp only [hball]
  intro z hz
  have hzy : dist z y < s / 4 := hz
  constructor
  · change dist z o < R
    have hh := dist_triangle z y o
    rw [dist_comm y o] at hh
    linarith
  · change dist z x < r
    have hh := dist_triangle z y x
    linarith
end DifferentialGeometry
