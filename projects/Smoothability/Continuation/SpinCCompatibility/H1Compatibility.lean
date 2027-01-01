import Continuation.SpinCCompatibility.H1ForwardBound
import Continuation.SpinCCompatibility.H1ReverseEstimate

/-! # Equivalence of the actual intrinsic and finite-cutoff H1 completions -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance h1Compatibility_positive_norm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance h1Compatibility_positive_inner : InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Compatibility_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance h1Compatibility_negative_norm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance h1Compatibility_negative_inner : InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance h1Compatibility_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance H1Compatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance H1Compatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance H1Compatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance H1Compatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance H1Compatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance H1Compatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance H1Compatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance H1Compatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance H1Compatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance H1Compatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance H1Compatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance H1Compatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance H1Compatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1Compatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance H1Compatibility_local_15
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

private theorem positiveH1ForwardNormBound :
    ∃ B : ℝ, ∀ ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ)‖ ≤
        B * ‖s.positiveSpinorH1Embedding ψ‖ :=
  ⟨(exists_positiveH1_forward_bound s ρ a b ha hb).choose,
    (exists_positiveH1_forward_bound s ρ a b ha hb).choose_spec.2⟩

private theorem positiveH1InverseNormBound :
    ∃ B : ℝ, ∀ ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
      ‖s.positiveSpinorH1Embedding ((positiveSmoothL2Equiv s).symm ψ)‖ ≤
        B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  refine ⟨(exists_positiveH1_reverse_bound s ρ a b ha hb).choose, fun ψ => ?_⟩
  have h := (exists_positiveH1_reverse_bound s ρ a b ha hb).choose_spec.2
    ((positiveSmoothL2Equiv s).symm ψ)
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- Equivalence of the original completed sector with the donor's literal finite-chart H1 domain. -/
def positiveH1Equiv : s.spinorH1PositiveSubspace ≃L[ℂ]
    H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact (positiveSmoothL2Equiv s).extend s.positiveSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb)
    s.denseRange_positiveSpinorH1Embedding (positiveH1ForwardNormBound s ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (positiveH1InverseNormBound s ρ a b ha hb)

/-- The completed domain equivalence retains the actual smooth bundle identification. -/
theorem positiveH1Equiv_embedding
    (ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber) :
    positiveH1Equiv s ρ a b ha hb (s.positiveSpinorH1Embedding ψ) =
      smoothEmbeddingH1 I s.metric ρ a b ha hb (positiveSmoothL2Equiv s ψ) := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact LinearEquiv.extend_eq (positiveSmoothL2Equiv s) s.positiveSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb)
    s.denseRange_positiveSpinorH1Embedding (positiveH1ForwardNormBound s ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (positiveH1InverseNormBound s ρ a b ha hb) ψ

/-- The inverse acts on the donor's original dense domain by the inverse genuine fiber map. -/
theorem positiveH1Equiv_symm_embedding
    (ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    (positiveH1Equiv s ρ a b ha hb).symm (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
      s.positiveSpinorH1Embedding ((positiveSmoothL2Equiv s).symm ψ) := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact LinearEquiv.extend_symm_eq (positiveSmoothL2Equiv s) s.positiveSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb)
    s.denseRange_positiveSpinorH1Embedding (positiveH1ForwardNormBound s ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (positiveH1InverseNormBound s ρ a b ha hb) ψ

private theorem negativeH1ForwardNormBound :
    ∃ B : ℝ, ∀ ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber,
      ‖smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ)‖ ≤
        B * ‖s.negativeSpinorH1Embedding ψ‖ :=
  ⟨(exists_negativeH1_forward_bound s ρ a b ha hb).choose,
    (exists_negativeH1_forward_bound s ρ a b ha hb).choose_spec.2⟩

private theorem negativeH1InverseNormBound :
    ∃ B : ℝ, ∀ ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
      ‖s.negativeSpinorH1Embedding ((negativeSmoothL2Equiv s).symm ψ)‖ ≤
        B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  refine ⟨(exists_negativeH1_reverse_bound s ρ a b ha hb).choose, fun ψ => ?_⟩
  have h := (exists_negativeH1_reverse_bound s ρ a b ha hb).choose_spec.2
    ((negativeSmoothL2Equiv s).symm ψ)
  simpa only [LinearEquiv.apply_symm_apply] using h

/-- Equivalence of the original completed sector with the donor's literal finite-chart H1 domain. -/
def negativeH1Equiv : s.spinorH1NegativeSubspace ≃L[ℂ]
    H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact (negativeSmoothL2Equiv s).extend s.negativeSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb)
    s.denseRange_negativeSpinorH1Embedding (negativeH1ForwardNormBound s ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (negativeH1InverseNormBound s ρ a b ha hb)

/-- The completed domain equivalence retains the actual smooth bundle identification. -/
theorem negativeH1Equiv_embedding
    (ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber) :
    negativeH1Equiv s ρ a b ha hb (s.negativeSpinorH1Embedding ψ) =
      smoothEmbeddingH1 I s.metric ρ a b ha hb (negativeSmoothL2Equiv s ψ) := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact LinearEquiv.extend_eq (negativeSmoothL2Equiv s) s.negativeSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb)
    s.denseRange_negativeSpinorH1Embedding (negativeH1ForwardNormBound s ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (negativeH1InverseNormBound s ρ a b ha hb) ψ

/-- The inverse acts on the donor's original dense domain by the inverse genuine fiber map. -/
theorem negativeH1Equiv_symm_embedding
    (ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    (negativeH1Equiv s ρ a b ha hb).symm (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
      s.negativeSpinorH1Embedding ((negativeSmoothL2Equiv s).symm ψ) := by
  borelize M
  let _ : CompleteSpace (H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb) := h1Complete I s.metric ρ a b ha hb
  exact LinearEquiv.extend_symm_eq (negativeSmoothL2Equiv s) s.negativeSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb)
    s.denseRange_negativeSpinorH1Embedding (negativeH1ForwardNormBound s ρ a b ha hb)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb)
    (negativeH1InverseNormBound s ρ a b ha hb) ψ

end Smoothability.SpinSpinCCompatibility
