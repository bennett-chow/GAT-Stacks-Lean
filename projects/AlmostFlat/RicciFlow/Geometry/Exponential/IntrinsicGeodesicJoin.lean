/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicPullbackExtension
import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Germ

/-! # Actual short geodesic joins in the exponential model

A complete extension produces minimizing geodesics. The intrinsic radial
escape bound keeps them in the controlled ball whenever the starting radius
plus their length fits there. Their exponential projections are actual base
geodesics on that interval. No uniqueness of joins or global covering is used.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Geodesic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A minimizing geodesic with an actual radial length budget stays inside
the intrinsic pullback region. Its source length is exactly the extension
distance, and the curve is a geodesic for that same metric. -/
theorem exists_geodesic_in_intrinsic_extension_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete G)
    {B : ℝ}
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      G.inner z v w = intrinsicFrameMetric g hEnorm p z v w)
    (x y : E)
    (hbudget : ENNReal.ofReal ‖x‖ + riemannianEDistOf G x y < ENNReal.ofReal B) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ IsGeodesic G γ ∧ γ 0 = x ∧ γ 1 = y ∧
      MapsTo γ (Icc (0 : ℝ) 1) (Metric.ball (0 : E) B) ∧
      (let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
        ⟨G.toRiemannianMetric⟩
       Manifold.pathELength 𝓘(ℝ, E) γ 0 1 = riemannianEDistOf G x y) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨G.inner, G.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hG : IsMetricNorm G := fun z v => tensor0SBundle_enorm_eq_riemannianBundle_enorm G z v
  let γ := minJoin G hG x y
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ :=
    intrinsicGeodesic_contMDiff G hG x (minimizingVec G hG x y)
  have h0 : γ 0 = x := minJoin_zero G hG x y
  have h1 : γ 1 = y := minJoin_one G hG x y
  have hgeo : IsGeodesic G γ := intrinsicGeodesic_isGeodesic G hG x (minimizingVec G hG x y)
  have hd : riemannianEDistOf G x y ≠ ⊤ := ne_top_of_lt
    ((le_add_of_nonneg_left (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ‖x‖)).trans_lt hbudget)
  have hlen : Manifold.pathELength 𝓘(ℝ, E) γ 0 1 = riemannianEDistOf G x y :=
    (minJoin_pathLen G hG x y).trans (ENNReal.ofReal_toReal hd)
  have hxB : ‖x‖ < B := (ENNReal.ofReal_lt_ofReal_iff'.mp
    ((le_add_of_nonneg_right (bot_le : (0 : ℝ≥0∞) ≤ riemannianEDistOf G x y)).trans_lt
      hbudget)).1
  have hsum : ‖x‖ + (riemannianEDistOf G x y).toReal < B := by
    apply (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg x) hxB)).mp
    rw [ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hd]
    exact hbudget
  refine ⟨γ, hγ.contDiff, hgeo, h0, h1, ?_, hlen⟩
  apply mapsTo_ball_of_pathELength_lt_of_intrinsic_extension g hEnorm p G hmetric
    zero_le_one ((hγ.contDiff.of_le (by simp)).contDiffOn)
  change Manifold.pathELength 𝓘(ℝ, E) γ 0 1 < ENNReal.ofReal (B - ‖γ 0‖)
  rw [hlen, h0, ← ENNReal.ofReal_toReal hd]
  apply (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hxB)).mpr
  linarith

/-- Any geodesic in the controlled extension region projects to a base
geodesic, including both interval endpoints. -/
theorem isGeodesicOn_intrinsicFramedExp_comp
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {B : ℝ}
    (hmetric : ∀ z : E, ‖z‖ ≤ B → ∀ v w : E,
      G.inner z v w = intrinsicFrameMetric g hEnorm p z v w)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) B))
    {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hgeo : IsGeodesic G γ)
    {s : Set ℝ} (hstay : MapsTo γ s (Metric.ball (0 : E) B)) :
    IsGeodesicOn g (intrinsicFramedExp g hEnorm p ∘ γ) s := by
  intro t ht
  have hgerm : IsGeodesicAt G γ t :=
    Geometry.isGeodesicAt_of_isGeodesicOn G Filter.univ_mem
      (hgeo.isGeodesicOn univ) hγ.continuous.continuousOn
  apply (isGeodesicAt_map_of_local_isometry_on G g Metric.isOpen_ball hloc
    (fun z hz v w => (hmetric z
      (show ‖z‖ ≤ B from (show ‖z‖ < B by
        simpa only [Metric.mem_ball, dist_zero_right] using hz).le)
      v w).trans (intrinsicFrameMetric_apply g hEnorm p z v w))
    (hstay ht) hgerm).hasGeodesicEquationAt

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
