import Continuation.SignatureTransportMetric.MetricPreservation

/-! Metric preservation of the original chosen endpoint and shifted endpoint maps. -/
noncomputable section
open Bundle Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Geodesic
theorem parallelTransportLinearMapOnIcc_inner [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v w : TangentSpace I (γ 0)) :
    g.inner (γ L) (parallelTransportLinearMapOnIcc (I := I) g γ hγ hL v)
        (parallelTransportLinearMapOnIcc (I := I) g γ hγ hL w) =
      g.inner (γ 0) v w := by
  let V := parallelTransportSectionOnIcc (I := I) g γ hγ hL v
  let W := parallelTransportSectionOnIcc (I := I) g γ hγ hL w
  have h := parallel_transport_preserves_inner_product (I := I) g γ le_rfl hγ V W
    (fun t ht ↦ parallelTransportSectionOnIcc_differentiableAt
      (I := I) g γ hγ hL v ht)
    (fun t ht ↦ parallelTransportSectionOnIcc_differentiableAt
      (I := I) g γ hγ hL w ht)
    (fun t ht ↦ parallelTransportSectionOnIcc_covDerivAlong
      (I := I) g γ hγ hL v ht)
    (fun t ht ↦ parallelTransportSectionOnIcc_covDerivAlong
      (I := I) g γ hγ hL w ht) L ⟨le_of_lt hL, le_rfl⟩
  simpa [V, W] using h

theorem parallelTransportLinearEquivOnIcc_inner [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {L : ℝ} (hL : 0 < L) (v w : TangentSpace I (γ 0)) :
    g.inner (γ L) (parallelTransportLinearEquivOnIcc (I := I) g γ hγ hL v)
        (parallelTransportLinearEquivOnIcc (I := I) g γ hγ hL w) =
      g.inner (γ 0) v w :=
  parallelTransportLinearMapOnIcc_inner (I := I) g γ hγ hL v w

theorem parallelTransportLinearEquivBetween_inner [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ)
    {a b : ℝ} (hab : a < b) (v w : TangentSpace I (γ a)) :
    g.inner (γ b) (parallelTransportLinearEquivBetween (I := I) g γ hγ hab v)
        (parallelTransportLinearEquivBetween (I := I) g γ hγ hab w) =
      g.inner (γ a) v w := by
  have hshift : ContMDiff 𝓘(ℝ, ℝ) I (2 : ℕ∞) (fun s ↦ γ (s + a)) :=
    hγ.comp (contMDiff_id.add contMDiff_const)
  change g.inner (γ b)
      (parallelTransportLinearEquivOnIcc (I := I) g (fun s ↦ γ (s + a))
        hshift (sub_pos.mpr hab) v)
      (parallelTransportLinearEquivOnIcc (I := I) g (fun s ↦ γ (s + a))
        hshift (sub_pos.mpr hab) w) =
    g.inner (γ a) v w
  convert parallelTransportLinearEquivOnIcc_inner (I := I) g
    (fun s ↦ γ (s + a)) hshift (sub_pos.mpr hab) v w using 1
  · rw [sub_add_cancel]
  · rw [zero_add]

end DifferentialGeometry.Geometry.Riemannian.Variation
