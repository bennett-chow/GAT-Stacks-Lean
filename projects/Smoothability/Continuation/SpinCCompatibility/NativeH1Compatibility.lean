import Continuation.SpinCCompatibility.CompletionIntertwining
import Continuation.SpinCCompatibility.H1Compatibility
import Continuation.SpinCCompatibility.NativeSmoothLinear

/-! # The genuine native Dirac extension on the actual donor H1 completion -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance nativeH1Compatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance nativeH1Compatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeH1Compatibility_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance nativeH1Compatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance nativeH1Compatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance nativeH1Compatibility_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance NativeH1Compatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeH1Compatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeH1Compatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeH1Compatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeH1Compatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeH1Compatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeH1Compatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeH1Compatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeH1Compatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeH1Compatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeH1Compatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeH1Compatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeH1Compatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeH1Compatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeH1Compatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [T2Space M]
private local instance nativeH1Borel : MeasurableSpace M := borel M
private local instance nativeH1BorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

/-- The literal native smooth output has a genuine bound for the actual donor graph norm. -/
theorem exists_positiveNativeSmoothDirac_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
        ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
          (positiveNativeSmoothDirac s ψ)‖ ≤ B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  exact exists_native_smooth_bound (positiveSmoothL2Equiv s) s.positiveSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (positiveH1Equiv s ρ a b ha hb)
    (negativeL2Equiv s).toContinuousLinearEquiv s.positiveSpinorH1Dirac
    ((Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap.comp
      (positiveNativeSmoothDirac s))
    (positiveH1Equiv_embedding s ρ a b ha hb) (positiveNativeSmoothDirac_embedding s)

/-- The native Dirac extension is constructed from the literal native smooth operator
and its proved graph bound, on the donor's original H1 and L2 carriers. -/
def positiveNativeH1Dirac : H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb →L[ℂ]
    Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric := by
  exact ((Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover)
    s.metric).toLinearMap.comp (positiveNativeSmoothDirac s)).extendOfNorm
      (smoothEmbeddingH1 I s.metric ρ a b ha hb)

/-- The constructed completion retains the literal native smooth formula. -/
theorem positiveNativeH1Dirac_smooth
    (ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    positiveNativeH1Dirac s ρ a b ha hb (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
      Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (positiveNativeSmoothDirac s ψ) := by
  let _ : CompleteSpace (Spin4.NegativeL2Space
      (spinCCocycle s.smoothFrameLiftCover) s.metric) :=
    HermitianSectionL2.l2CompleteSpace I
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric)
  exact native_extension_smooth (positiveSmoothL2Equiv s) s.positiveSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (positiveH1Equiv s ρ a b ha hb)
    (negativeL2Equiv s).toContinuousLinearEquiv s.positiveSpinorH1Dirac
    ((Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap.comp
      (positiveNativeSmoothDirac s))
    (positiveH1Equiv_embedding s ρ a b ha hb) (positiveNativeSmoothDirac_embedding s)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb) ψ

/-- Actual completed native operators intertwine on the whole original domain. -/
theorem positiveNativeH1Dirac_intertwines (u : s.spinorH1PositiveSubspace) :
    positiveNativeH1Dirac s ρ a b ha hb (positiveH1Equiv s ρ a b ha hb u) =
      negativeL2Equiv s (s.positiveSpinorH1Dirac u) := by
  let _ : CompleteSpace (Spin4.NegativeL2Space
      (spinCCocycle s.smoothFrameLiftCover) s.metric) :=
    HermitianSectionL2.l2CompleteSpace I
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric)
  exact native_extension_intertwines (positiveSmoothL2Equiv s) s.positiveSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (positiveH1Equiv s ρ a b ha hb)
    (negativeL2Equiv s).toContinuousLinearEquiv s.positiveSpinorH1Dirac
    ((Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap.comp
      (positiveNativeSmoothDirac s))
    (positiveH1Equiv_embedding s ρ a b ha hb) (positiveNativeSmoothDirac_embedding s)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb) u

/-- Conjugacy is a theorem about the independently extended native formula. -/
theorem positiveNativeH1Dirac_eq_conjugate :
    positiveNativeH1Dirac s ρ a b ha hb =
      (negativeL2Equiv s).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (s.positiveSpinorH1Dirac.comp
          (positiveH1Equiv s ρ a b ha hb).symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro u
  change positiveNativeH1Dirac s ρ a b ha hb u =
    negativeL2Equiv s (s.positiveSpinorH1Dirac ((positiveH1Equiv s ρ a b ha hb).symm u))
  have h := positiveNativeH1Dirac_intertwines s ρ a b ha hb
    ((positiveH1Equiv s ρ a b ha hb).symm u)
  exact (congrArg (positiveNativeH1Dirac s ρ a b ha hb)
    ((positiveH1Equiv s ρ a b ha hb).apply_symm_apply u)).symm.trans h

/-- Any continuous operator with the literal donor smooth restriction equals this extension.
NativeNamedChoiceCompatibility uses this characterization
to identify the original generic choice. -/
theorem positiveNativeH1Dirac_unique
    (D : H1 (F := Spin4.positiveSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
      I s.metric ρ a b ha hb →L[ℂ]
      Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    (hD : ∀ ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
      D (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
          (positiveNativeSmoothDirac s ψ)) :
    D = positiveNativeH1Dirac s ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb).induction ?_
    (isClosed_eq D.continuous (positiveNativeH1Dirac s ρ a b ha hb).continuous) u
  rintro _ ⟨ψ, rfl⟩
  exact (hD ψ).trans (positiveNativeH1Dirac_smooth s ρ a b ha hb ψ).symm

/-- The literal native smooth output has a genuine bound for the actual donor graph norm. -/
theorem exists_negativeNativeSmoothDirac_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
        ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
          (negativeNativeSmoothDirac s ψ)‖ ≤ B * ‖smoothEmbeddingH1 I s.metric ρ a b ha hb ψ‖ := by
  exact exists_native_smooth_bound (negativeSmoothL2Equiv s) s.negativeSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (negativeH1Equiv s ρ a b ha hb)
    (positiveL2Equiv s).toContinuousLinearEquiv s.negativeSpinorH1Dirac
    ((Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap.comp
      (negativeNativeSmoothDirac s))
    (negativeH1Equiv_embedding s ρ a b ha hb) (negativeNativeSmoothDirac_embedding s)

/-- The native Dirac extension is constructed from the literal native smooth operator
and its proved graph bound, on the donor's original H1 and L2 carriers. -/
def negativeNativeH1Dirac : H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb →L[ℂ]
    Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric := by
  exact ((Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover)
    s.metric).toLinearMap.comp (negativeNativeSmoothDirac s)).extendOfNorm
      (smoothEmbeddingH1 I s.metric ρ a b ha hb)

/-- The constructed completion retains the literal native smooth formula. -/
theorem negativeNativeH1Dirac_smooth
    (ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) :
    negativeNativeH1Dirac s ρ a b ha hb (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
      Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (negativeNativeSmoothDirac s ψ) := by
  let _ : CompleteSpace (Spin4.PositiveL2Space
      (spinCCocycle s.smoothFrameLiftCover) s.metric) :=
    HermitianSectionL2.l2CompleteSpace I
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric)
  exact native_extension_smooth (negativeSmoothL2Equiv s) s.negativeSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (negativeH1Equiv s ρ a b ha hb)
    (positiveL2Equiv s).toContinuousLinearEquiv s.negativeSpinorH1Dirac
    ((Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap.comp
      (negativeNativeSmoothDirac s))
    (negativeH1Equiv_embedding s ρ a b ha hb) (negativeNativeSmoothDirac_embedding s)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb) ψ

/-- Actual completed native operators intertwine on the whole original domain. -/
theorem negativeNativeH1Dirac_intertwines (u : s.spinorH1NegativeSubspace) :
    negativeNativeH1Dirac s ρ a b ha hb (negativeH1Equiv s ρ a b ha hb u) =
      positiveL2Equiv s (s.negativeSpinorH1Dirac u) := by
  let _ : CompleteSpace (Spin4.PositiveL2Space
      (spinCCocycle s.smoothFrameLiftCover) s.metric) :=
    HermitianSectionL2.l2CompleteSpace I
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric)
  exact native_extension_intertwines (negativeSmoothL2Equiv s) s.negativeSpinorH1Embedding
    (smoothEmbeddingH1 I s.metric ρ a b ha hb) (negativeH1Equiv s ρ a b ha hb)
    (positiveL2Equiv s).toContinuousLinearEquiv s.negativeSpinorH1Dirac
    ((Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric).toLinearMap.comp
      (negativeNativeSmoothDirac s))
    (negativeH1Equiv_embedding s ρ a b ha hb) (negativeNativeSmoothDirac_embedding s)
    (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb) u

/-- Conjugacy is a theorem about the independently extended native formula. -/
theorem negativeNativeH1Dirac_eq_conjugate :
    negativeNativeH1Dirac s ρ a b ha hb =
      (positiveL2Equiv s).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (s.negativeSpinorH1Dirac.comp
          (negativeH1Equiv s ρ a b ha hb).symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro u
  change negativeNativeH1Dirac s ρ a b ha hb u =
    positiveL2Equiv s (s.negativeSpinorH1Dirac ((negativeH1Equiv s ρ a b ha hb).symm u))
  have h := negativeNativeH1Dirac_intertwines s ρ a b ha hb
    ((negativeH1Equiv s ρ a b ha hb).symm u)
  exact (congrArg (negativeNativeH1Dirac s ρ a b ha hb)
    ((negativeH1Equiv s ρ a b ha hb).apply_symm_apply u)).symm.trans h

/-- Any continuous operator with the literal donor smooth restriction equals this extension.
NativeNamedChoiceCompatibility uses this characterization
to identify the original generic choice. -/
theorem negativeNativeH1Dirac_unique
    (D : H1 (F := Spin4.negativeSpinors)
      («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
      I s.metric ρ a b ha hb →L[ℂ]
      Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    (hD : ∀ ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric,
      D (smoothEmbeddingH1 I s.metric ρ a b ha hb ψ) =
        Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
          (negativeNativeSmoothDirac s ψ)) :
    D = negativeNativeH1Dirac s ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro u
  refine (denseRange_smoothEmbeddingH1 I s.metric ρ a b ha hb).induction ?_
    (isClosed_eq D.continuous (negativeNativeH1Dirac s ρ a b ha hb).continuous) u
  rintro _ ⟨ψ, rfl⟩
  exact (hD ψ).trans (negativeNativeH1Dirac_smooth s ρ a b ha hb ψ).symm

end Smoothability.SpinSpinCCompatibility
