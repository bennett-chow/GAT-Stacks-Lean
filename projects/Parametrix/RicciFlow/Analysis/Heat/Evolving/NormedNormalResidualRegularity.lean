/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormedNormalParametrix

/-! # Actual ambient normal residuals in the original normed model -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- A genuine model-changed normal atlas produces the original metric's
actual differential residual with full ambient finite regularity. The
coefficient sequence, cutoff and all time variables are unchanged. -/
theorem intrinsicNormalResidual_contMDiffOn_of_modelAtlas
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ} (hO₀ : IsOpen O₀) (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    {q N : ℕ} (hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) q
      (Function.uncurry (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N))
      ((O ×ˢ univ) ×ˢ (O ×ˢ univ)) := by
  let J := I.transContinuousLinearEquiv e
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQJ : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (O₀ ×ˢ univ) :=
    (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
      (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hG := modelChangeMetric_contMDiffOn e g O₀ hg
  have hNF : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simpa only [← e.toLinearEquiv.finrank_eq] using hN
  have hR := (d.contMDiffOn_residualKernel b G hO₀ hO hG Q hQJ hNF).mono
    (show (O ×ˢ (univ : Set M)) ×ˢ (O ×ˢ univ) ⊆ {w | w.1.1 ∈ O} from fun _ h => h.1.1)
  let Ψ := squareModelDiffeomorph (timeModelDiffeomorph Φ)
  have hΨ := identity_diffeomorph_square (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ)
  have hback := (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ (by simp)).mpr hR
  apply hback.congr
  intro w hw
  symm
  apply normalResidualKernel_modelChange e g Q d.coefficients d.domain d.radius N w.1 w.2
  intro ht
  have hs := (d.parametrix_pointwise_generator b G Q N w.2.1 w.2.2 hO hw.1.1 ht).1
  have hsI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ le_rfl).mpr hs
  dsimp only [G] at hsI
  simp_rw [normalParametrix_modelChange] at hsI
  exact (hsI.of_le (by simp)).contMDiffAt

end HeatParametrix
