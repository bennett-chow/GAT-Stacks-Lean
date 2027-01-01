import Continuation.SignatureEndpointTransport.All

/-! Consumers use the original chosen section and endpoint equivalences without Hausdorffness. -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ) {L : ℝ} (hL : 0 < L)
    (v : TangentSpace I (γ 0)) (hv : v ≠ 0) :
    parallelTransportSectionOnIcc g γ hγ hL v L ≠ 0 := by
  intro hz
  apply hv
  apply (parallelTransportLinearEquivOnIcc g γ hγ hL).injective
  rw [map_zero, parallelTransportLinearEquivOnIcc_apply]
  exact hz

example (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ) {L : ℝ} (hL : 0 < L)
    (w : TangentSpace I (γ L)) :
    ∃! v : TangentSpace I (γ 0), parallelTransportSectionOnIcc g γ hγ hL v L = w := by
  let T := parallelTransportLinearEquivOnIcc g γ hγ hL
  refine ⟨T.symm w, ?_, ?_⟩
  · exact T.apply_symm_apply w
  · intro v hv
    apply T.injective
    exact hv.trans (T.apply_symm_apply w).symm

example (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ) I (2 : ℕ∞) γ) {a b : ℝ} (hab : a < b)
    (v : TangentSpace I (γ a)) :
    (parallelTransportLinearEquivBetween g γ hγ hab).symm
      (parallelTransportLinearEquivBetween g γ hγ hab v) = v :=
  (parallelTransportLinearEquivBetween g γ hγ hab).symm_apply_apply v

end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)) :
    Function.Bijective (parallelTransportLinearMapOnIcc g
      (fun _ : ℝ => (0 : Fin 0 → ℝ)) contMDiff_const (by norm_num : (0 : ℝ) < 1)) :=
  ⟨parallelTransportLinearMapOnIcc_injective _ _ _ _,
    parallelTransportLinearMapOnIcc_surjective _ _ _ _⟩
