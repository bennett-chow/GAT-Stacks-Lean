import Continuation.SpinCCompatibility.ChiralCutoffH1Bound
import Continuation.SpinCCompatibility.GraphEnergyBound
import Continuation.SpinCCompatibility.H1EnergyCompatibility

/-! # Forward bounded comparison with the actual finite-cutoff H1 graph -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance h1Forward_positive_norm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance h1Forward_positive_inner : InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Forward_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Forward_negative_norm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance h1Forward_negative_inner : InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance h1Forward_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance H1ForwardBound_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance H1ForwardBound_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance H1ForwardBound_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance H1ForwardBound_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance H1ForwardBound_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance H1ForwardBound_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance H1ForwardBound_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance H1ForwardBound_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance H1ForwardBound_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance H1ForwardBound_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance H1ForwardBound_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance H1ForwardBound_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance H1ForwardBound_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1ForwardBound_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1ForwardBound_local_15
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

/-- A uniform bound into the donor's literal H1 graph, proved from the accepted intrinsic norm. -/
theorem exists_positiveH1_forward_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber,
        ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ)‖ ≤
          B * ‖s.positiveSpinorH1Embedding ψ‖ := by
  borelize M
  choose C hC hbound using fun j =>
    exists_positiveCutoffCoordinates_H1_bound s (a j) (b j) (ρ j) (ha j) (hb j)
  let B := 1 + ∑ j : J × Option (Fin (Module.finrank ℝ V)), C j.1
  have hB : 0 ≤ B := add_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => hC j.1))
  refine ⟨B, hB, fun ψ => ?_⟩
  have hl2 : ‖positiveSmoothL2Equiv s ψ‖ ≤ ‖s.positiveSpinorH1Embedding ψ‖ := by
    have h := positiveH1Embedding_norm_sq s ψ
    have he := sq_nonneg
      (Spin4.ConnectionH1Comparison4.connectionEnergyNorm
        (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
          s.metric (positiveSmoothSectionEquiv s ψ))
    have hn := (Spin4.positiveSmoothEmbedding
      (spinCCocycle s.smoothFrameLiftCover) s.metric).norm_map (positiveSmoothL2Equiv s ψ)
    nlinarith [norm_nonneg (positiveSmoothL2Equiv s ψ),
      norm_nonneg (s.positiveSpinorH1Embedding ψ)]
  exact graph_norm_le_of_chart_energy_bound I s.metric ρ a b ha hb
    (positiveSmoothL2Equiv s ψ) _ (norm_nonneg _) C hC hl2 (fun j => hbound j ψ)

/-- A uniform bound into the donor's literal H1 graph, proved from the accepted intrinsic norm. -/
theorem exists_negativeH1_forward_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber,
        ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ)‖ ≤
          B * ‖s.negativeSpinorH1Embedding ψ‖ := by
  borelize M
  choose C hC hbound using fun j =>
    exists_negativeCutoffCoordinates_H1_bound s (a j) (b j) (ρ j) (ha j) (hb j)
  let B := 1 + ∑ j : J × Option (Fin (Module.finrank ℝ V)), C j.1
  have hB : 0 ≤ B := add_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => hC j.1))
  refine ⟨B, hB, fun ψ => ?_⟩
  have hl2 : ‖negativeSmoothL2Equiv s ψ‖ ≤ ‖s.negativeSpinorH1Embedding ψ‖ := by
    have h := negativeH1Embedding_norm_sq s ψ
    have he := sq_nonneg
      (Spin4.ConnectionH1Comparison4.connectionEnergyNorm
        (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
          s.metric (negativeSmoothSectionEquiv s ψ))
    have hn := (Spin4.negativeSmoothEmbedding
      (spinCCocycle s.smoothFrameLiftCover) s.metric).norm_map (negativeSmoothL2Equiv s ψ)
    nlinarith [norm_nonneg (negativeSmoothL2Equiv s ψ),
      norm_nonneg (s.negativeSpinorH1Embedding ψ)]
  exact graph_norm_le_of_chart_energy_bound I s.metric ρ a b ha hb
    (negativeSmoothL2Equiv s ψ) _ (norm_nonneg _) C hC hl2 (fun j => hbound j ψ)

/-- The original completed chiral domain maps continuously to the literal donor H1 graph. -/
def positiveH1Map : s.spinorH1PositiveSubspace →L[ℂ]
    H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb := by
  borelize M
  exact ((smoothEmbeddingH1 I s.metric ρ a b ha hb).comp
    ( positiveSmoothL2Equiv s).toLinearMap).extendOfNorm s.positiveSpinorH1Embedding

/-- The extension agrees with the genuine smooth bundle map. -/
theorem positiveH1Map_embedding
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    positiveH1Map s ρ a b ha hb (s.positiveSpinorH1Embedding ψ) =
      smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ) := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact LinearMap.extendOfNorm_eq s.denseRange_positiveSpinorH1Embedding
    ⟨(exists_positiveH1_forward_bound s ρ a b ha hb).choose,
      (exists_positiveH1_forward_bound s ρ a b ha hb).choose_spec.2⟩ ψ

/-- The original completed chiral domain maps continuously to the literal donor H1 graph. -/
def negativeH1Map : s.spinorH1NegativeSubspace →L[ℂ]
    H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb := by
  borelize M
  exact ((smoothEmbeddingH1 I s.metric ρ a b ha hb).comp
    ( negativeSmoothL2Equiv s).toLinearMap).extendOfNorm s.negativeSpinorH1Embedding

/-- The extension agrees with the genuine smooth bundle map. -/
theorem negativeH1Map_embedding
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    negativeH1Map s ρ a b ha hb (s.negativeSpinorH1Embedding ψ) =
      smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ) := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact LinearMap.extendOfNorm_eq s.denseRange_negativeSpinorH1Embedding
    ⟨(exists_negativeH1_forward_bound s ρ a b ha hb).choose,
      (exists_negativeH1_forward_bound s ρ a b ha hb).choose_spec.2⟩ ψ

end Smoothability.SpinSpinCCompatibility
