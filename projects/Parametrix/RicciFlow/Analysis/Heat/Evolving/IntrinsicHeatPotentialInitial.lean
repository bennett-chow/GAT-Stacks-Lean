/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicHeatPotentialJets

/-!
# Actual initial derivative of intrinsic heat potentials

The original pointwise heat potential starts from zero and its genuine
right derivative in the intrinsic Cm norm is the original forcing.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual forcing is the initial right derivative, in the original
intrinsic finite norm, and the actual potential starts at zero. -/
theorem intrinsicHeatPotential_initial_derivative
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (hN : 1 ≤ N) {a z : ℝ} (haz : a < z) (hKO : Icc a z ⊆ O)
    (f : ℝ → IntrinsicScalarSpace q₀ (m + 2)) (hf : ContinuousOn f (Icc a z)) :
    let V := fun t => intrinsicHeatPotential g d.coefficients d.domain d.radius N a t
      (fun r => f r)
    let f₀ : IntrinsicScalarSpace q₀ m :=
      (⟨f a, (IntrinsicScalarSpace.contMDiff q₀ (m + 2) (f a)).of_le (by simp)⟩ : C^m⟮I, M; ℝ⟯)
    ∃ hV : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (V t),
      V a = 0 ∧ HasDerivWithinAt (intrinsicScalarFamily q₀ m (Icc a z) V
        (fun t ht => (hV t ht).of_le (by simp))) f₀ (Icc a z) a := by
  obtain ⟨hV, _, hR, _, _, hd⟩ := intrinsicHeatPotential_C1_duhamel q₀ e b g hO₀ hO
    hOO₀ hg Q hQ d N m hN haz hKO f hf
  refine ⟨hV, intrinsicHeatPotential_self g d.coefficients d.domain d.radius N a _, ?_⟩
  apply (hd a ⟨le_rfl, haz.le⟩).congr_deriv
  apply DFunLike.ext
  intro x
  rw [intrinsicScalarFamily_apply q₀ m (Icc a z) _ hR ⟨le_rfl, haz.le⟩]
  simp only [intrinsicHeatPotential_self, intrinsicResidualPotential_self,
    Pi.add_apply, Pi.zero_apply, add_zero]
  change (f a) x + laplacianSubPotential (g a) (Q a) (fun _ => 0) x = (f a) x
  rw [laplacianSubPotential_const]
  simp only [mul_zero, add_zero]

end HeatParametrix
