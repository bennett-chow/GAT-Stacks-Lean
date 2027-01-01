/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1Compact
public import Smoothability.Topology.TangentSpinorH1LowerEstimate
public import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-! # Original Dirac kernel and range from the actual compact inclusion -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff ENNReal
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M] (s : TangentSpinLift I M)
local instance kernelRangeAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance kernelRangeSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance kernelRangeBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance kernelRangeVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance kernelRangeSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance kernelRangeMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
/-- The original geometric Dirac operator on its intrinsic H1 completion
has finite complex-dimensional kernel and closed range. No cokernel claim
or maximal-adjoint regularity is included. -/
theorem finiteDimensional_ker_and_isClosed_range_spinorH1Dirac
    [BoundarylessManifold I M] :
    FiniteDimensional ℂ s.spinorH1Dirac.ker ∧
      IsClosed (s.spinorH1Dirac.range : Set s.SpinorL2) := by
  obtain ⟨C, hC⟩ := s.exists_norm_spinorH1_le_dirac_add_L2
  let K : s.SpinorH1 →L[ℂ] s.SpinorL2 := ((C : ℝ) : ℂ) • s.spinorH1ToL2
  have hK : IsCompactOperator K :=
    s.isCompactOperator_spinorH1ToL2.smul ((C : ℝ) : ℂ)
  have hCn : ‖((C : ℝ) : ℂ)‖ = (C : ℝ) := by
    rw [Complex.norm_real]
    exact Real.norm_of_nonneg C.property
  have hb (u : s.SpinorH1) : ‖u‖ ≤ (C : ℝ) * ‖s.spinorH1Dirac u‖ + ‖K u‖ := by
    simpa only [K, smul_apply, norm_smul, hCn, mul_add] using hC u
  exact ⟨s.spinorH1Dirac.finiteDimensional_ker_of_compact_estimate hK hb,
    s.spinorH1Dirac.isClosed_range_of_compact_estimate hK hb⟩

end Smoothability.TangentSpinLift
