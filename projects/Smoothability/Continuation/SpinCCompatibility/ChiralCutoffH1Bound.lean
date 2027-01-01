import Continuation.SpinCCompatibility.OriginalCutoffH1Bound
import Continuation.SpinCCompatibility.LinearCoordinateEnergy

/-! # The actual chiral cutoff energy bound, with both original fiber norms retained -/

noncomputable section
open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
private local instance chiralCutoff_positive_norm : NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
private local instance chiralCutoff_positive_inner : InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
private local instance chiralCutoff_positive_real : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
private local instance chiralCutoff_negative_norm : NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
private local instance chiralCutoff_negative_inner : InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
private local instance chiralCutoff_negative_real : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance ChiralCutoffH1Bound_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance ChiralCutoffH1Bound_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance ChiralCutoffH1Bound_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance ChiralCutoffH1Bound_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance ChiralCutoffH1Bound_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance ChiralCutoffH1Bound_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralCutoffH1Bound_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance ChiralCutoffH1Bound_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance ChiralCutoffH1Bound_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance ChiralCutoffH1Bound_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance ChiralCutoffH1Bound_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance ChiralCutoffH1Bound_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance ChiralCutoffH1Bound_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralCutoffH1Bound_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance ChiralCutoffH1Bound_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Actual donor chiral cutoff energy is uniformly controlled by the accepted H1 norm. -/
theorem exists_positiveCutoffCoordinates_H1_bound
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ : ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber,
      (∫ y, ‖chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ) y‖ ^ 2 +
        ‖fderiv ℝ (chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ)) y‖ ^ 2) ≤
          C * ‖s.positiveSpinorH1Embedding ψ‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_originalCutoffCoordinates_H1_bound s a b κ ha hb
  let U := modelEquiv.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨‖U‖ ^ 2 * C, mul_nonneg (sq_nonneg _) hC, fun ψ => ?_⟩
  let Ψ : s.SmoothSpinorH1 := s.nativePositiveSpinorInclusion ψ
  let f := originalCutoffCoordinates s a b κ (s.toH1SpinorSection Ψ)
  let g := chartCoordinatesLinear I a b κ (positiveSmoothSectionEquiv s ψ)
  let e : Spin4.positiveSpinors →ₗᵢ[ℝ] Spin4.SpinorFiber :=
    ⟨Spin4.positiveSpinors.subtype.restrictScalars ℝ, fun _ => rfl⟩
  have he : ∀ y, e (g y) = U (f y) :=
    positiveCutoffCoordinates_coe s a b κ hb ψ
  have hf : ContDiff ℝ ∞ f :=
    originalCutoffCoordinates_contDiff s a b κ ha hb (s.toH1SpinorSection Ψ)
  have hfc : HasCompactSupport f :=
    originalCutoffCoordinates_hasCompactSupport s a b κ ha (s.toH1SpinorSection Ψ)
  have hg : ContDiff ℝ ∞ g :=
    chartCoordinates_contDiff I a b κ.contMDiff ha hb (positiveSmoothSectionEquiv s ψ)
  have hgc : HasCompactSupport g :=
    chartCoordinates_hasCompactSupport I a b ha (positiveSmoothSectionEquiv s ψ)
  have hfv : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hgv : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hgd : MemLp (fderiv ℝ g) 2 volume :=
    (hg.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hgc.fderiv ℝ)
  have h := integral_coordinate_embedding_energy_le (μ := volume) (f := f) (g := g) e U he
    (hf.differentiable (by simp)) (hg.differentiable (by simp)) hfv hfd hgv hgd
  have hnorm : ‖s.positiveSpinorH1Embedding ψ‖ = ‖Ψ‖ := by
    change ‖(s.positiveSpinorH1Embedding ψ : s.SpinorH1)‖ = _
    rw [s.positiveSpinorH1Embedding_apply]
    exact s.spinorH1Embedding.norm_map Ψ
  rw [hnorm]
  exact h.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hbound Ψ) (sq_nonneg ‖U‖))

/-- Actual donor chiral cutoff energy is uniformly controlled by the accepted H1 norm. -/
theorem exists_negativeCutoffCoordinates_H1_bound
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ : ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber,
      (∫ y, ‖chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ) y‖ ^ 2 +
        ‖fderiv ℝ (chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ)) y‖ ^ 2) ≤
          C * ‖s.negativeSpinorH1Embedding ψ‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_originalCutoffCoordinates_H1_bound s a b κ ha hb
  let U := modelEquiv.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨‖U‖ ^ 2 * C, mul_nonneg (sq_nonneg _) hC, fun ψ => ?_⟩
  let Ψ : s.SmoothSpinorH1 := s.nativeNegativeSpinorInclusion ψ
  let f := originalCutoffCoordinates s a b κ (s.toH1SpinorSection Ψ)
  let g := chartCoordinatesLinear I a b κ (negativeSmoothSectionEquiv s ψ)
  let e : Spin4.negativeSpinors →ₗᵢ[ℝ] Spin4.SpinorFiber :=
    ⟨Spin4.negativeSpinors.subtype.restrictScalars ℝ, fun _ => rfl⟩
  have he : ∀ y, e (g y) = U (f y) :=
    negativeCutoffCoordinates_coe s a b κ hb ψ
  have hf : ContDiff ℝ ∞ f :=
    originalCutoffCoordinates_contDiff s a b κ ha hb (s.toH1SpinorSection Ψ)
  have hfc : HasCompactSupport f :=
    originalCutoffCoordinates_hasCompactSupport s a b κ ha (s.toH1SpinorSection Ψ)
  have hg : ContDiff ℝ ∞ g :=
    chartCoordinates_contDiff I a b κ.contMDiff ha hb (negativeSmoothSectionEquiv s ψ)
  have hgc : HasCompactSupport g :=
    chartCoordinates_hasCompactSupport I a b ha (negativeSmoothSectionEquiv s ψ)
  have hfv : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hfc
  have hfd : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hfc.fderiv ℝ)
  have hgv : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  have hgd : MemLp (fderiv ℝ g) 2 volume :=
    (hg.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hgc.fderiv ℝ)
  have h := integral_coordinate_embedding_energy_le (μ := volume) (f := f) (g := g) e U he
    (hf.differentiable (by simp)) (hg.differentiable (by simp)) hfv hfd hgv hgd
  have hnorm : ‖s.negativeSpinorH1Embedding ψ‖ = ‖Ψ‖ := by
    change ‖(s.negativeSpinorH1Embedding ψ : s.SpinorH1)‖ = _
    rw [s.negativeSpinorH1Embedding_apply]
    exact s.spinorH1Embedding.norm_map Ψ
  rw [hnorm]
  exact h.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hbound Ψ) (sq_nonneg ‖U‖))

end Smoothability.SpinSpinCCompatibility
