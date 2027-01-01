/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ModelGeodesicBound
import DifferentialGeometry.Geometry.Metric.LocalExponential

/-! # Actual exponential transfer from a complete model extension -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An exact model metric extension transfers actual exponential endpoints
through the original coordinate map. Global comparison proves confinement;
no geodesic-containment hypothesis is left to the caller. -/
theorem expMap_map_partialIso_of_model_metric_bounds
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hG : RiemannianMetricComplete G)
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (U : Opens E)
    (hU : (U : Set E) ⊆ Φ.source) {R : ℝ} (hRU : Metric.ball (0 : E) R ⊆ U)
    (hpres : ∀ x ∈ U, ∀ v w : E,
      G.inner x v w = g.inner (Φ x)
        (mfderiv 𝓘(ℝ, E) I Φ x v) (mfderiv 𝓘(ℝ, E) I Φ x w))
    (hbound : ∀ x v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    (p v : E) (hmargin : ‖p‖ + 2 * ‖v‖ < R) :
    Φ (expMap G p v) = expMap g (Φ p) (mfderiv 𝓘(ℝ, E) I Φ p v) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨G.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let modelMetric : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let _ : PseudoEMetricSpace E := modelMetric.toPseudoEMetricSpace
  let _ : @CompleteSpace E modelMetric.toUniformSpace := hG.complete
  have hNormG : IsMetricNorm (I := 𝓘(ℝ, E)) G :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) G x v
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let targetMetric : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := targetMetric.toPseudoEMetricSpace
  let _ : @CompleteSpace M targetMetric.toUniformSpace := hg.complete
  have hNormg : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hstay : MapsTo (intrinsicGeodesic G hNormG p v) (Icc (-1 : ℝ) 1) U := by
    intro t ht
    apply hRU
    rw [Metric.mem_ball, dist_zero_right]
    have heq : expMap G p (t • v) = intrinsicGeodesic G hNormG p v t := by
      rw [expMap_eq_expMapIntrinsic G hNormG p]
      exact intrinsicGeodesic_smul G hNormG p v t
    have hb := norm_expMap_smul_sub_le_of_model_metric_bounds G hG hbound p v t
    rw [heq] at hb
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    have hm := mul_le_mul_of_nonneg_left ht' (by positivity : (0 : ℝ) ≤ 2 * ‖v‖)
    have htri := norm_add_le (intrinsicGeodesic G hNormG p v t - p) p
    rw [sub_add_cancel] at htri
    linarith
  have h := expMapIntrinsic_map_partialIso G g hNormG hNormg Φ U hU hpres p v hstay
  rw [expMap_eq_expMapIntrinsic G hNormG p, expMap_eq_expMapIntrinsic g hNormg (Φ p)]
  exact h

/-- The inverse coordinate map identifies the original actual exponential
with the complete model exponential throughout the proved containment margin. -/
theorem coordinate_expMap_eq_of_model_extension
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hG : RiemannianMetricComplete G)
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (U : Opens E)
    (hU : (U : Set E) ⊆ Φ.source) {R : ℝ} (hRU : Metric.ball (0 : E) R ⊆ U)
    (hpres : ∀ x ∈ U, ∀ v w : E,
      G.inner x v w = g.inner (Φ x)
        (mfderiv 𝓘(ℝ, E) I Φ x v) (mfderiv 𝓘(ℝ, E) I Φ x w))
    (hbound : ∀ x v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    (p v : E) (hmargin : ‖p‖ + 2 * ‖v‖ < R) :
    Φ.symm (expMap g (Φ p) (mfderiv 𝓘(ℝ, E) I Φ p v)) = expMap G p v := by
  rw [← expMap_map_partialIso_of_model_metric_bounds G hG g hg Φ U hU hRU hpres hbound
    p v hmargin]
  apply Φ.left_inv
  apply hU
  apply hRU
  rw [Metric.mem_ball, dist_zero_right]
  have hb := norm_expMap_smul_sub_le_of_model_metric_bounds G hG hbound p v 1
  simp only [one_smul, abs_one, mul_one] at hb
  have htri := norm_add_le (expMap G p v - p) p
  rw [sub_add_cancel] at htri
  linarith

end RicciFlow.Geometry.Exponential
