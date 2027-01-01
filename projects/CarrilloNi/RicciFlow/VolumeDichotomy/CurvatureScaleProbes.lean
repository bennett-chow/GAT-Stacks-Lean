/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ZeroAVRQuadraticLimits
import RicciFlow.VolumeDichotomy.SectionalFrameTransport

/-! # Transporting curvature tests even when the limiting scalar vanishes -/
noncomputable section
open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Multilinearity gives degree four under simultaneous vector dilation. -/
theorem metricRm04StandardAt_smul_all
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (b : ℝ)
    (u v w z : TangentSpace 𝓘(ℝ, E) x) :
    metricRm04StandardAt g x (b • u) (b • v) (b • w) (b • z) =
      b ^ 4 * metricRm04StandardAt g x u v w z := by
  let V := vec4 u v w z
  have he : vec4 (b • u) (b • v) (b • w) (b • z) = fun j => b • V j := by
    funext j
    fin_cases j <;> rfl
  change metricRm04At g x (vec4 _ _ _ _) = b ^ 4 * metricRm04At g x V
  rw [he]
  change (metricRm04At g x).toMultilinearMap _ = b ^ 4 * (metricRm04At g x).toMultilinearMap V
  simpa using (metricRm04At g x).toMultilinearMap.map_smul_univ (fun _ => b) V

set_option maxHeartbeats 1200000 in
-- Elaborating curvature naturality on four transported tangent vectors uses the larger budget.
/-- If a pullback metric equals λG, multiplying every test vector by
λ^(-1/4) preserves the whole curvature quadratic evaluation and multiplies
squared lengths by √λ. No positive lower bound for λ is necessary. -/
theorem exists_scaled_curvature_probes
    (G G' : SmoothRiemannianMetric 𝓘(ℝ, E) M) (φ : M → M)
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    {scale : ℝ} (hscale : 0 < scale) (he : localPullMetric G' φ hφ = scaleMetric scale hscale G)
    (x : M) {d : ℕ} (A : Fin d → ℝ) (v w : Fin d → TangentSpace 𝓘(ℝ, E) x) :
    ∃ v' w' : Fin d → TangentSpace 𝓘(ℝ, E) (φ x),
      (∀ i, G'.inner (φ x) (v' i) (v' i) = Real.sqrt scale * G.inner x (v i) (v i) ∧
        G'.inner (φ x) (w' i) (w' i) = Real.sqrt scale * G.inner x (w i) (w i)) ∧
      algebraicCurvatureOperatorQuadraticEval (metricAlgebraicCurvatureTensorAt G' (φ x))
        A v' w' = algebraicCurvatureOperatorQuadraticEval
          (metricAlgebraicCurvatureTensorAt G x) A v w := by
  let b := (Real.sqrt (Real.sqrt scale))⁻¹
  have hroot := Real.sq_sqrt (Real.sqrt_nonneg scale)
  have hroot' := Real.sq_sqrt hscale.le
  have hb : 0 < Real.sqrt (Real.sqrt scale) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hscale)
  have hb₂ : scale * b ^ 2 = Real.sqrt scale := by
    dsimp only [b]
    rw [inv_pow,← div_eq_mul_inv]
    apply (div_eq_iff (pow_ne_zero 2 hb.ne')).mpr
    rw [hroot,← pow_two,hroot']
  have hb₄ : scale * b ^ 4 = 1 := by
    dsimp only [b]
    rw [inv_pow,← div_eq_mul_inv,show Real.sqrt (Real.sqrt scale) ^ 4 =
      (Real.sqrt (Real.sqrt scale) ^ 2) ^ 2 by ring,hroot,hroot',div_self hscale.ne']
  let e := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x
  have hlen (u : TangentSpace 𝓘(ℝ, E) x) :
      G'.inner (φ x) (e (b • u)) (e (b • u)) = Real.sqrt scale * G.inner x u u := by
    rw [← localPullMetric_inner G' φ hφ x (b • u) (b • u),he,scaleMetric_inner]
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [← hb₂]
    ring
  refine ⟨fun i => e (b • v i),fun i => e (b • w i),fun i => ⟨hlen _,hlen _⟩,?_⟩
  change (∑ i, ∑ j, A i * A j * metricRm04StandardAt G' (φ x) _ _ _ _) =
    ∑ i, ∑ j, A i * A j * metricRm04StandardAt G x _ _ _ _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (A i * A j * ·)
  rw [← metricRm04StandardAt_localPullMetric G' φ hφ x _ _ _ _,he,metricRmStandard_scale,
    metricRm04StandardAt_smul_all,← mul_assoc,hb₄,one_mul]

end RicciFlow.VolumeDichotomy
