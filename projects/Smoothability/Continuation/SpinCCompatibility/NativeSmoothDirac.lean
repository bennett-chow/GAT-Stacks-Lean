import Continuation.SpinCCompatibility.SmoothSectionCompatibility
import Smoothability.Topology.ComplexNativeSection

/-! # Native Dirac operators on the actual smooth section modules -/

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance NativeSmoothDirac_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeSmoothDirac_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeSmoothDirac_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeSmoothDirac_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeSmoothDirac_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeSmoothDirac_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeSmoothDirac_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeSmoothDirac_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeSmoothDirac_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeSmoothDirac_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeSmoothDirac_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeSmoothDirac_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeSmoothDirac_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeSmoothDirac_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeSmoothDirac_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


/-- Bundle the accepted actual positive Dirac operator on its original smooth sections. -/
def positiveOriginalSmoothDirac :
    ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber →ₗ[ℂ]
      ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber where
  toFun ψ := ⟨s.positiveSpinorDirac ψ, s.contMDiff_positiveSpinorDirac ψ ψ.contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact s.positiveSpinorDirac_add x ψ φ
      ((ψ.contMDiff x).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact s.positiveSpinorDirac_complex_smul x ψ
      ((ψ.contMDiff x).mdifferentiableAt (by simp)) z

/-- For every donor smooth section, its native operator equals the original smooth operator. -/
theorem nativeDiracPlus_smooth_inverse
    (ψ : ContMDiffSection I Spin4.positiveSpinors ∞
      (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber) (x : M) :
    Spin4.bundleDiracPlus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover) ψ x =
      negativeSmoothSectionEquiv s
        (positiveOriginalSmoothDirac s ((positiveSmoothSectionEquiv s).symm ψ)) x := by
  have h := nativeDiracPlus_intertwines s ((positiveSmoothSectionEquiv s).symm ψ) x
    ((((positiveSmoothSectionEquiv s).symm ψ).contMDiff x).mdifferentiableAt (by simp))
  change _ = negativeFiberEquiv s x
    (s.positiveSpinorDirac ((positiveSmoothSectionEquiv s).symm ψ) x)
  simpa only [positiveSmoothSectionEquiv_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] using h

/-- Smoothness of the literal donor native output follows from the proved compatibility. -/
theorem contMDiff_nativeDiracPlus
    (ψ : ContMDiffSection I Spin4.positiveSpinors ∞
      (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.negativeSpinors)) ∞
      (fun x => (⟨x, Spin4.bundleDiracPlus (spinCConnectionForms s.smoothFrameLiftCover)
        s.metric (metricCoframe s.smoothFrameLiftCover) ψ x⟩ :
        TotalSpace Spin4.negativeSpinors
          (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)) := by
  apply (negativeSmoothSectionEquiv s
    (positiveOriginalSmoothDirac s ((positiveSmoothSectionEquiv s).symm ψ))).contMDiff.congr
  intro x
  exact congrArg (fun v => (⟨x, v⟩ : TotalSpace Spin4.negativeSpinors
    (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber))
      (nativeDiracPlus_smooth_inverse s ψ x)

/-- Bundle the accepted actual negative Dirac operator on its original smooth sections. -/
def negativeOriginalSmoothDirac :
    ContMDiffSection I E((-1)) ∞ (s.chiralSpinorCore (-1)).Fiber →ₗ[ℂ]
      ContMDiffSection I E(1) ∞ (s.chiralSpinorCore 1).Fiber where
  toFun ψ := ⟨s.negativeSpinorDirac ψ, s.contMDiff_negativeSpinorDirac ψ ψ.contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact s.negativeSpinorDirac_add x ψ φ
      ((ψ.contMDiff x).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact s.negativeSpinorDirac_complex_smul x ψ
      ((ψ.contMDiff x).mdifferentiableAt (by simp)) z

/-- For every donor smooth section, its native operator equals the original smooth operator. -/
theorem nativeDiracMinus_smooth_inverse
    (ψ : ContMDiffSection I Spin4.negativeSpinors ∞
      (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber) (x : M) :
    Spin4.bundleDiracMinus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover) ψ x =
      positiveSmoothSectionEquiv s
        (negativeOriginalSmoothDirac s ((negativeSmoothSectionEquiv s).symm ψ)) x := by
  have h := nativeDiracMinus_intertwines s ((negativeSmoothSectionEquiv s).symm ψ) x
    ((((negativeSmoothSectionEquiv s).symm ψ).contMDiff x).mdifferentiableAt (by simp))
  change _ = positiveFiberEquiv s x
    (s.negativeSpinorDirac ((negativeSmoothSectionEquiv s).symm ψ) x)
  simpa only [negativeSmoothSectionEquiv_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] using h

/-- Smoothness of the literal donor native output follows from the proved compatibility. -/
theorem contMDiff_nativeDiracMinus
    (ψ : ContMDiffSection I Spin4.negativeSpinors ∞
      (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, Spin4.positiveSpinors)) ∞
      (fun x => (⟨x, Spin4.bundleDiracMinus (spinCConnectionForms s.smoothFrameLiftCover)
        s.metric (metricCoframe s.smoothFrameLiftCover) ψ x⟩ :
        TotalSpace Spin4.positiveSpinors
          (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)) := by
  apply (positiveSmoothSectionEquiv s
    (negativeOriginalSmoothDirac s ((negativeSmoothSectionEquiv s).symm ψ))).contMDiff.congr
  intro x
  exact congrArg (fun v => (⟨x, v⟩ : TotalSpace Spin4.positiveSpinors
    (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber))
      (nativeDiracMinus_smooth_inverse s ψ x)

end Smoothability.SpinSpinCCompatibility
