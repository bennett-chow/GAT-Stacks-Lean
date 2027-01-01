import Continuation.SpinCCompatibility.OriginalCutoffRegularity
import Continuation.SpinCCompatibility.SupportedDiracEnergy
import Smoothability.Topology.TangentDiracChartOperator
import Continuation.SpinCCompatibility.CutoffEnergyEstimate
import Continuation.SpinCCompatibility.EuclideanHaarCompatibility

/-! # The actual cutoff Dirac output is bounded by chart energy -/

noncomputable section
open Bundle Filter MeasureTheory Set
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

local instance CutoffDiracEnergy_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance CutoffDiracEnergy_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance CutoffDiracEnergy_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance CutoffDiracEnergy_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance CutoffDiracEnergy_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance CutoffDiracEnergy_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffDiracEnergy_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance CutoffDiracEnergy_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance CutoffDiracEnergy_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance CutoffDiracEnergy_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance CutoffDiracEnergy_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance CutoffDiracEnergy_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance CutoffDiracEnergy_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffDiracEnergy_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance CutoffDiracEnergy_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Literal smooth cutoff multiplication on the original H1 dense domain. -/
def originalSmoothCutoff (κ : C^∞⟮I, M; ℝ⟯) : s.SmoothSpinorH1 →ₗ[ℂ] s.SmoothSpinorH1 where
  toFun ψ := ⟨fun x => κ x • s.toH1SpinorSection ψ x,
    κ.contMDiff.smul_section (s.toH1SpinorSection ψ).contMDiff⟩
  map_add' ψ φ := by
    apply ContMDiffSection.ext
    intro x
    exact smul_add (κ x) (s.toH1SpinorSection ψ x) (s.toH1SpinorSection φ x)
  map_smul' z ψ := by
    apply ContMDiffSection.ext
    intro x
    exact smul_comm (κ x) z (s.toH1SpinorSection ψ x)

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The actual original Dirac operator vanishes off the cutoff's closed support. -/
theorem originalSmoothCutoff_dirac_zero (κ : C^∞⟮I, M; ℝ⟯) (ψ : s.SmoothSpinorH1)
    (x : M) (hx : x ∉ tsupport (κ : M → ℝ)) :
    s.spinorDirac (s.toH1SpinorSection (originalSmoothCutoff s κ ψ)) x = 0 := by
  apply s.spinorDirac_eq_zero_of_eventuallyEq_zero
  filter_upwards [(isClosed_tsupport (κ : M → ℝ)).isOpen_compl.mem_nhds hx] with y hy
  change κ y • s.toH1SpinorSection ψ y = 0
  rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- The literal original cutoff coordinate energy controls its actual native Dirac output. -/
theorem exists_originalCutoff_Dirac_energy_bound
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : s.SmoothSpinorH1,
      ‖s.spinorL2Embedding (s.smoothSpinorH1Dirac (originalSmoothCutoff s κ ψ))‖ ^ 2 ≤
        B * ∫ y, ‖originalCutoffCoordinates s a b κ (s.toH1SpinorSection ψ) y‖ ^ 2 +
          ‖fderiv ℝ (originalCutoffCoordinates s a b κ (s.toH1SpinorSection ψ)) y‖ ^ 2 := by
  obtain ⟨B, hB, hbound⟩ := exists_supportedDirac_coordinate_energy_bound s a b
    (tsupport (κ : M → ℝ)) (isClosed_tsupport (κ : M → ℝ)).isCompact ha hb
  refine ⟨B, hB, fun ψ => ?_⟩
  apply hbound (originalSmoothCutoff s κ ψ)
    (originalCutoffCoordinates s a b κ (s.toH1SpinorSection ψ))
    (originalCutoffCoordinates_contDiff s a b κ ha hb (s.toH1SpinorSection ψ))
    (originalCutoffCoordinates_hasCompactSupport s a b κ ha (s.toH1SpinorSection ψ))
    (originalSmoothCutoff_dirac_zero s κ ψ)
  intro z hz
  unfold originalCutoffCoordinates
  rw [pushed_apply_of_mem I a _ (show toEuclidean z ∈ chartTargetEuclid (I := I) a from
    ⟨z, hz, rfl⟩), ContinuousLinearEquiv.symm_apply_apply]
  change κ ((extChartAt I a).symm z) • originalCoordinates s b ((extChartAt I a).symm z)
    (s.toH1SpinorSection ψ ((extChartAt I a).symm z)) =
      (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm z)
        (κ ((extChartAt I a).symm z) • s.toH1SpinorSection ψ ((extChartAt I a).symm z))
  rw [map_smul, originalCoordinates_real]

end Smoothability.SpinSpinCCompatibility
