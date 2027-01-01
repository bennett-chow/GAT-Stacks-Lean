import Continuation.SpinCCompatibility.CutoffDerivativeCompatibility
import Smoothability.Topology.TangentSpinorH1LinearCoordinates

/-! # Original smooth cutoff coordinates used by the donor H1 graph -/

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

local instance OriginalCutoffRegularity_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance OriginalCutoffRegularity_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance OriginalCutoffRegularity_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance OriginalCutoffRegularity_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance OriginalCutoffRegularity_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance OriginalCutoffRegularity_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance OriginalCutoffRegularity_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance OriginalCutoffRegularity_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance OriginalCutoffRegularity_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance OriginalCutoffRegularity_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance OriginalCutoffRegularity_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance OriginalCutoffRegularity_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance OriginalCutoffRegularity_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance OriginalCutoffRegularity_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance OriginalCutoffRegularity_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

omit [I.Boundaryless] [CompactSpace M] in
/-- The scalar cutoff makes the original chart coordinates globally smooth on the manifold. -/
theorem contMDiff_originalCutoffLocal (b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    ContMDiff I 𝓘(ℝ, S) ∞ (fun x => κ x • originalCoordinates s b x (ψ x)) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxb := hb (tsupport_smul_subset_left _ _ hx)
  have hψ := ((s.spinorConnectionChart b).contMDiffAt_section_iff hxb).mp
    ψ.contMDiff.contMDiffAt
  apply (κ.contMDiff.contMDiffAt.smul hψ).congr_of_eventuallyEq
  filter_upwards [(s.smoothFrameLiftCover.cover b).isOpen.mem_nhds hxb] with y hy
  exact congrArg (fun v : S => κ y • v)
    (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (s.spinorConnectionChart b) hy (ψ y))

omit [I.Boundaryless] in
/-- Exact original cutoff coordinates have support in the genuine compact Euclidean chart image. -/
theorem originalCutoffCoordinates_tsupport (a b : M) (κ : M → ℝ)
    (ha : tsupport κ ⊆ (chartAt H a).source) (ψ : ∀ x, s.spinorCore.Fiber x) :
    tsupport (originalCutoffCoordinates s a b κ ψ) ⊆
      (fun x => toEuclidean (extChartAt I a x)) '' tsupport κ :=
  pushed_tsupport_subset I a (isClosed_tsupport κ).isCompact ha
    (tsupport_smul_subset_left _ _)

/-- The literal zero extension is smooth, using the actual original smooth bundle atlas. -/
theorem originalCutoffCoordinates_contDiff (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b)
    (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    ContDiff ℝ ∞ (originalCutoffCoordinates s a b κ ψ) :=
  contDiff_pushed I a (isClosed_tsupport (κ : M → ℝ)).isCompact ha
    (tsupport_smul_subset_left _ _) (contMDiff_originalCutoffLocal s b κ hb ψ)

omit [I.Boundaryless] in
/-- Its compact support is inherited from the genuine scalar cutoff. -/
theorem originalCutoffCoordinates_hasCompactSupport (a b : M) (κ : M → ℝ)
    (ha : tsupport κ ⊆ (chartAt H a).source) (ψ : ∀ x, s.spinorCore.Fiber x) :
    HasCompactSupport (originalCutoffCoordinates s a b κ ψ) :=
  pushed_hasCompactSupport I a (isClosed_tsupport κ).isCompact ha
    (tsupport_smul_subset_left _ _)

omit [I.Boundaryless] [CompactSpace M] in
/-- The actual zero-extended cutoff is a scalar cutoff times the original raw pullback
everywhere. -/
theorem originalCutoffCoordinates_eq_smul (a b : M) (κ : M → ℝ)
    (ψ : ∀ x, s.spinorCore.Fiber x) :
    originalCutoffCoordinates s a b κ ψ = fun y => pushed I a κ y •
      originalCoordinates s b ((extChartAt I a).symm (toEuclidean.symm y))
        (ψ ((extChartAt I a).symm (toEuclidean.symm y))) := by
  classical
  funext y
  unfold originalCutoffCoordinates pushed
  split_ifs <;> simp only [zero_smul]

end Smoothability.SpinSpinCCompatibility
