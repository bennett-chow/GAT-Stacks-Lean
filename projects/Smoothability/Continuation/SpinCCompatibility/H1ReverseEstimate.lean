import Continuation.SpinCCompatibility.H1ReverseBound
import Continuation.SpinCCompatibility.ChiralCutoffDiracEnergy
import Continuation.SpinCCompatibility.GraphReverseEnergy
import Smoothability.Topology.TangentSpinorH1LowerEstimate
import Continuation.SpinCCompatibility.GraphEnergyBound
import Continuation.SpinCCompatibility.H1EnergyCompatibility

/-! # Reverse H1 estimate from the accepted intrinsic elliptic bound -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance h1ReverseEstimate_positive_norm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance h1ReverseEstimate_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance h1ReverseEstimate_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance h1ReverseEstimate_negative_norm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance h1ReverseEstimate_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance h1ReverseEstimate_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance H1ReverseEstimate_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance H1ReverseEstimate_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance H1ReverseEstimate_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance H1ReverseEstimate_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance H1ReverseEstimate_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance H1ReverseEstimate_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance H1ReverseEstimate_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance H1ReverseEstimate_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance H1ReverseEstimate_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance H1ReverseEstimate_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance H1ReverseEstimate_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance H1ReverseEstimate_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance H1ReverseEstimate_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1ReverseEstimate_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1ReverseEstimate_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

/-- The original elliptic estimate restricted to the actual smooth chiral inclusion. -/
theorem exists_positiveOriginal_lower_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber,
        ‖s.positiveSpinorH1Embedding ψ‖ ≤ C *
          (‖s.spinorL2Embedding (s.smoothSpinorH1Dirac (s.nativePositiveSpinorInclusion ψ))‖ +
            ‖s.positiveSpinorL2Embedding ψ‖) := by
  obtain ⟨C, hC⟩ := s.exists_norm_spinorH1_le_dirac_add_L2
  refine ⟨C, C.coe_nonneg, fun ψ => ?_⟩
  let u : s.SmoothSpinorH1 := s.nativePositiveSpinorInclusion ψ
  have h := hC (s.spinorH1Embedding u)
  rw [s.spinorH1Dirac_embedding, s.spinorH1ToL2_embedding] at h
  have h1 : ‖s.positiveSpinorH1Embedding ψ‖ = ‖s.spinorH1Embedding u‖ :=
    congrArg norm (s.positiveSpinorH1Embedding_apply ψ)
  have h2 : ‖s.positiveSpinorL2Embedding ψ‖ =
      ‖s.spinorL2Embedding (s.smoothSpinorH1ToL2 u)‖ :=
    congrArg norm (s.positiveSpinorL2Embedding_apply ψ)
  rw [h1, h2]
  exact h

/-- The original chiral L2 norm is bounded by the donor's literal H1 graph. -/
theorem positiveL2_norm_le_graph
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    ‖s.positiveSpinorL2Embedding ψ‖ ≤
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ)‖ := by
  borelize M
  exact (positiveL2Embedding_norm s ψ).symm.le.trans
    (WithLp.norm_fst_le _ (graphMap I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ)))

/-- Reverse norm comparison uses the accepted intrinsic elliptic estimate and literal graph. -/
theorem exists_positiveH1_reverse_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber,
        ‖s.positiveSpinorH1Embedding ψ‖ ≤
          B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ)‖ := by
  let C : ℝ := (exists_positiveOriginal_lower_bound s).choose
  have hC := (exists_positiveOriginal_lower_bound s).choose_spec.1
  have hlow := (exists_positiveOriginal_lower_bound s).choose_spec.2
  let B : ℝ := (exists_positiveDirac_graph_bound s ρ a b ha hb).choose
  have hB := (exists_positiveDirac_graph_bound s ρ a b ha hb).choose_spec.1
  have hD := (exists_positiveDirac_graph_bound s ρ a b ha hb).choose_spec.2
  refine ⟨C * (B + 1), mul_nonneg hC (by linarith), fun ψ => ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (hD ψ) (positiveL2_norm_le_graph s ρ a b ha hb ψ)) hC
  have hscale (n : ℝ) : C * (B * n + n) = (C * (B + 1)) * n := by ring
  exact (hlow ψ).trans (h.trans_eq (hscale _))

/-- The original elliptic estimate restricted to the actual smooth chiral inclusion. -/
theorem exists_negativeOriginal_lower_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber,
        ‖s.negativeSpinorH1Embedding ψ‖ ≤ C *
          (‖s.spinorL2Embedding (s.smoothSpinorH1Dirac (s.nativeNegativeSpinorInclusion ψ))‖ +
            ‖s.negativeSpinorL2Embedding ψ‖) := by
  obtain ⟨C, hC⟩ := s.exists_norm_spinorH1_le_dirac_add_L2
  refine ⟨C, C.coe_nonneg, fun ψ => ?_⟩
  let u : s.SmoothSpinorH1 := s.nativeNegativeSpinorInclusion ψ
  have h := hC (s.spinorH1Embedding u)
  rw [s.spinorH1Dirac_embedding, s.spinorH1ToL2_embedding] at h
  have h1 : ‖s.negativeSpinorH1Embedding ψ‖ = ‖s.spinorH1Embedding u‖ :=
    congrArg norm (s.negativeSpinorH1Embedding_apply ψ)
  have h2 : ‖s.negativeSpinorL2Embedding ψ‖ =
      ‖s.spinorL2Embedding (s.smoothSpinorH1ToL2 u)‖ :=
    congrArg norm (s.negativeSpinorL2Embedding_apply ψ)
  rw [h1, h2]
  exact h

/-- The original chiral L2 norm is bounded by the donor's literal H1 graph. -/
theorem negativeL2_norm_le_graph
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    ‖s.negativeSpinorL2Embedding ψ‖ ≤
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ)‖ := by
  borelize M
  exact (negativeL2Embedding_norm s ψ).symm.le.trans
    (WithLp.norm_fst_le _ (graphMap I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ)))

/-- Reverse norm comparison uses the accepted intrinsic elliptic estimate and literal graph. -/
theorem exists_negativeH1_reverse_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber,
        ‖s.negativeSpinorH1Embedding ψ‖ ≤
          B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ)‖ := by
  let C : ℝ := (exists_negativeOriginal_lower_bound s).choose
  have hC := (exists_negativeOriginal_lower_bound s).choose_spec.1
  have hlow := (exists_negativeOriginal_lower_bound s).choose_spec.2
  let B : ℝ := (exists_negativeDirac_graph_bound s ρ a b ha hb).choose
  have hB := (exists_negativeDirac_graph_bound s ρ a b ha hb).choose_spec.1
  have hD := (exists_negativeDirac_graph_bound s ρ a b ha hb).choose_spec.2
  refine ⟨C * (B + 1), mul_nonneg hC (by linarith), fun ψ => ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (hD ψ) (negativeL2_norm_le_graph s ρ a b ha hb ψ)) hC
  have hscale (n : ℝ) : C * (B * n + n) = (C * (B + 1)) * n := by ring
  exact (hlow ψ).trans (h.trans_eq (hscale _))

end Smoothability.SpinSpinCCompatibility
