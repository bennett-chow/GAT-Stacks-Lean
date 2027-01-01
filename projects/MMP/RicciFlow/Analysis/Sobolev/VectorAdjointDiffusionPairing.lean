/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing
import RicciFlow.Analysis.Sobolev.VectorAdjointGeneratorLeibniz
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Completed scalar diffusion identity for the actual vector adjoint -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar diffusion identity uses the actual completed contraction and physical forcing. -/
def vectorAdjointDiffusionPairingContract (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) : Prop :=
  let L := (compact_tensor_l2_contraction g 1 0 (compactTangentTensorEquiv g Γ)).2.choose
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ), HasCompactSupport φ →
    ∃ hφL : MemLp φ 2 (riemannianVolumeMeasure I M g),
    ∃ hΔL : MemLp (laplacian (LeviCivita g) g φ) 2 (riemannianVolumeMeasure I M g),
      ∀ a : TensorH1Compl g 1 0,
        -vectorH1AdjointForm g hR hS a
          (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g
            (compactTangentMul φ hφ Γ)⟩) =
          ⟪L (TensorH1ComplToTensorL2 g 1 0 a),
            hΔL.toLp (laplacian (LeviCivita g) g φ)⟫_ℝ + ⟪F a, hφL.toLp φ⟫_ℝ

open private contractL2 contraction_scalar_pair tensor_scalar_core from
  RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma laplacian_compact (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hc : HasCompactSupport φ) :
    HasCompactSupport (laplacian (LeviCivita g) g φ) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hn
  exact hx (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
    (notMem_tsupport_iff_eventuallyEq.mp hn)).1

/-- Rewrite the completed vector adjoint as scalar diffusion and its actual physical forcing. -/
theorem vector_adjoint_diffusion_pairing (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hS : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hA : ∀ x, A.val x =
      -vectorReconstructionAt x (rawTensorConnLap g 1 0
        (fun y => (compactTangentTensorEquiv g Γ).toSection y) x) +
      ricciSharp g x (Γ.val x) + metricScalarAt g x • Γ.val x) :
    vectorAdjointDiffusionPairingContract g hR hS Γ A := by
  intro φ hφ hc
  let L := (compact_tensor_l2_contraction g 1 0 (compactTangentTensorEquiv g Γ)).2.choose
  let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
  obtain ⟨hφL, Y, hY, hYraw, hYsupp, hF⟩ :=
    (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.2.2 φ hφ hc
  let Δ := laplacian (LeviCivita g) g φ
  have hΔ : ContMDiff I 𝓘(ℝ) ∞ Δ := contMDiff_laplacian_leviCivita g hφ
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hΔL : MemLp Δ 2 (riemannianVolumeMeasure I M g) :=
    hΔ.continuous.memLp_of_hasCompactSupport (laplacian_compact g φ hc)
  refine ⟨hφL, hΔL, ?_⟩
  intro a
  let G := (vector_adjoint_compact_generator g hR hS (compactTangentMul φ hφ Γ)).choose
  have hG : G = compactTangentMul φ hφ A - compactTangentMul Δ hΔ Γ - (2 : ℝ) • Y := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    change G.val x = φ x • A.val x - Δ x • Γ.val x - (2 : ℝ) • Y.val x
    rw [(vector_adjoint_compact_generator g hR hS
      (compactTangentMul φ hφ Γ)).choose_spec.1.1 x]
    have he := vector_adjoint_generator_leibniz g φ hφ Γ x
    dsimp only at he
    rw [← hA x, ← hYraw x] at he
    exact he
  have hp := (vector_adjoint_compact_generator g hR hS
    (compactTangentMul φ hφ Γ)).choose_spec.1.2.2 a
  change vectorH1AdjointForm g hR hS a
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g
      (compactTangentMul φ hφ Γ)⟩) =
      ⟪TensorH1ComplToTensorL2 g 1 0 a, (compactTangentTensorEquiv g G : TensorL2 1 0 g)⟫_ℝ
    at hp
  rw [hG, map_sub, map_sub, map_smul, UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul,
    inner_sub_right, inner_sub_right, real_inner_smul_right] at hp
  have hL := contraction_scalar_pair g 1 0 (compactTangentTensorEquiv g Γ) Δ hΔ hΔL
    (TensorH1ComplToTensorL2 g 1 0 a)
  rw [tensor_scalar_core] at hL
  change ⟪L (TensorH1ComplToTensorL2 g 1 0 a), hΔL.toLp Δ⟫_ℝ = _ at hL
  have hFa : ⟪F a, hφL.toLp φ⟫_ℝ = _ := hF a
  rw [hp, hL, hFa]
  ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
