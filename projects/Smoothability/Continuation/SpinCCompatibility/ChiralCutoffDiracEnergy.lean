import Continuation.SpinCCompatibility.CutoffDiracEnergy
import Continuation.SpinCCompatibility.LinearCoordinateEnergy

/-! # The actual chiral cutoff energy bound, with both original fiber norms retained -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance reverse_chiralCutoff_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance reverse_chiralCutoff_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance reverse_chiralCutoff_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance reverse_chiralCutoff_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance reverse_chiralCutoff_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance reverse_chiralCutoff_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance ChiralCutoffDiracEnergy_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance ChiralCutoffDiracEnergy_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance ChiralCutoffDiracEnergy_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance ChiralCutoffDiracEnergy_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance ChiralCutoffDiracEnergy_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance ChiralCutoffDiracEnergy_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralCutoffDiracEnergy_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance ChiralCutoffDiracEnergy_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance ChiralCutoffDiracEnergy_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance ChiralCutoffDiracEnergy_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance ChiralCutoffDiracEnergy_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance ChiralCutoffDiracEnergy_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance ChiralCutoffDiracEnergy_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralCutoffDiracEnergy_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralCutoffDiracEnergy_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The donor's literal cutoff energy controls the original native Dirac of that cutoff. -/
theorem exists_positiveCutoff_Dirac_energy_bound
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber,
        ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac
          (originalSmoothCutoff s κ (s.nativePositiveSpinorInclusion ψ)))‖ ^ 2 ≤
        B * ∫ y, ‖chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ) y‖ ^ 2 +
          ‖fderiv ℝ (chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ)) y‖ ^ 2 := by
  let U := (modelEquiv.symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (Spin4.positiveSpinors.subtypeL.restrictScalars ℝ)
  obtain ⟨B, hB, hbound⟩ := exists_originalCutoff_Dirac_energy_bound s a b κ ha hb
  refine ⟨B * ‖U‖ ^ 2, mul_nonneg hB (sq_nonneg _), fun ψ => ?_⟩
  let f := chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ)
  let g := originalCutoffCoordinates s a b κ (s.nativePositiveSpinorInclusion ψ)
  have hf : ContDiff ℝ ∞ f :=
    chartCoordinates_contDiff I a b κ.contMDiff ha hb (positiveSmoothSectionEquiv s ψ)
  have hfc : HasCompactSupport f :=
    chartCoordinates_hasCompactSupport I a b ha (positiveSmoothSectionEquiv s ψ)
  have hg : ContDiff ℝ ∞ g := originalCutoffCoordinates_contDiff s a b κ ha hb
    (s.toH1SpinorSection (s.nativePositiveSpinorInclusion ψ))
  have hgc : HasCompactSupport g := originalCutoffCoordinates_hasCompactSupport s a b κ ha
    (s.toH1SpinorSection (s.nativePositiveSpinorInclusion ψ))
  have he (y : EuStd) : (LinearIsometry.id : S →ₗᵢ[ℝ] S) (g y) = U (f y) := by
    change g y = modelEquiv.symm ((f y : Spin4.positiveSpinors) : Spin4.SpinorFiber)
    rw [show ((f y : Spin4.positiveSpinors) : Spin4.SpinorFiber) = modelEquiv (g y) from
      positiveCutoffCoordinates_coe s a b κ hb ψ y, ContinuousLinearEquiv.symm_apply_apply]
  have hfv : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hgv : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hgd : MemLp (fderiv ℝ g) 2 volume :=
    (hg.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hgc.fderiv ℝ)
  have hi := integral_coordinate_embedding_energy_le ((LinearIsometry.id : S →ₗᵢ[ℝ] S)) U
    (f := f) (g := g) he (hf.differentiable (by simp)) (hg.differentiable (by simp))
    hfv hfd hgv hgd
  exact (hbound (s.nativePositiveSpinorInclusion ψ)).trans
    ((mul_le_mul_of_nonneg_left hi hB).trans_eq (by ring))

/-- The donor's literal cutoff energy controls the original native Dirac of that cutoff. -/
theorem exists_negativeCutoff_Dirac_energy_bound
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber,
        ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac
          (originalSmoothCutoff s κ (s.nativeNegativeSpinorInclusion ψ)))‖ ^ 2 ≤
        B * ∫ y, ‖chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ) y‖ ^ 2 +
          ‖fderiv ℝ (chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ)) y‖ ^ 2 := by
  let U := (modelEquiv.symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (Spin4.negativeSpinors.subtypeL.restrictScalars ℝ)
  obtain ⟨B, hB, hbound⟩ := exists_originalCutoff_Dirac_energy_bound s a b κ ha hb
  refine ⟨B * ‖U‖ ^ 2, mul_nonneg hB (sq_nonneg _), fun ψ => ?_⟩
  let f := chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ)
  let g := originalCutoffCoordinates s a b κ (s.nativeNegativeSpinorInclusion ψ)
  have hf : ContDiff ℝ ∞ f :=
    chartCoordinates_contDiff I a b κ.contMDiff ha hb (negativeSmoothSectionEquiv s ψ)
  have hfc : HasCompactSupport f :=
    chartCoordinates_hasCompactSupport I a b ha (negativeSmoothSectionEquiv s ψ)
  have hg : ContDiff ℝ ∞ g := originalCutoffCoordinates_contDiff s a b κ ha hb
    (s.toH1SpinorSection (s.nativeNegativeSpinorInclusion ψ))
  have hgc : HasCompactSupport g := originalCutoffCoordinates_hasCompactSupport s a b κ ha
    (s.toH1SpinorSection (s.nativeNegativeSpinorInclusion ψ))
  have he (y : EuStd) : (LinearIsometry.id : S →ₗᵢ[ℝ] S) (g y) = U (f y) := by
    change g y = modelEquiv.symm ((f y : Spin4.negativeSpinors) : Spin4.SpinorFiber)
    rw [show ((f y : Spin4.negativeSpinors) : Spin4.SpinorFiber) = modelEquiv (g y) from
      negativeCutoffCoordinates_coe s a b κ hb ψ y, ContinuousLinearEquiv.symm_apply_apply]
  have hfv : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hgv : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hgd : MemLp (fderiv ℝ g) 2 volume :=
    (hg.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hgc.fderiv ℝ)
  have hi := integral_coordinate_embedding_energy_le ((LinearIsometry.id : S →ₗᵢ[ℝ] S)) U
    (f := f) (g := g) he (hf.differentiable (by simp)) (hg.differentiable (by simp))
    hfv hfd hgv hgd
  exact (hbound (s.nativeNegativeSpinorInclusion ψ)).trans
    ((mul_le_mul_of_nonneg_left hi hB).trans_eq (by ring))

end Smoothability.SpinSpinCCompatibility
