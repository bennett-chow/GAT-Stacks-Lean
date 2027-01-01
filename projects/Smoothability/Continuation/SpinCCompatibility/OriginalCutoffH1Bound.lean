import Continuation.SpinCCompatibility.OriginalCutoffRegularity
import Continuation.SpinCCompatibility.CutoffEnergyEstimate
import Continuation.SpinCCompatibility.EuclideanHaarCompatibility

/-! # Original intrinsic H1 controls the literal donor cutoff coordinate energy -/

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

local instance OriginalCutoffH1Bound_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance OriginalCutoffH1Bound_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance OriginalCutoffH1Bound_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance OriginalCutoffH1Bound_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance OriginalCutoffH1Bound_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance OriginalCutoffH1Bound_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance OriginalCutoffH1Bound_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance OriginalCutoffH1Bound_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance OriginalCutoffH1Bound_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance OriginalCutoffH1Bound_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance OriginalCutoffH1Bound_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance OriginalCutoffH1Bound_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance OriginalCutoffH1Bound_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance OriginalCutoffH1Bound_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance OriginalCutoffH1Bound_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


open IndexTheory.Index.HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ V))

variable [I.Boundaryless]

variable [CompactSpace M]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- The donor's literal Euclidean cutoff coordinates have a uniform bound from original H1. -/
theorem exists_originalCutoffCoordinates_H1_bound
    (a b : M) (κ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (κ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (κ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : s.SmoothSpinorH1,
      (∫ y, ‖originalCutoffCoordinates s a b κ (s.toH1SpinorSection ψ) y‖ ^ 2 +
        ‖fderiv ℝ (originalCutoffCoordinates s a b κ (s.toH1SpinorSection ψ)) y‖ ^ 2) ≤
          C * ‖ψ‖ ^ 2 := by
  borelize V
  let K := tsupport (κ : M → ℝ)
  let L := toEuclidean (E := V)
  let U := L '' ((extChartAt I a) '' K)
  let μ := Measure.map L (Module.finBasis ℝ V).addHaar
  have hK : IsCompact K := (isClosed_tsupport (κ : M → ℝ)).isCompact
  have hKs : K ⊆ (extChartAt I a).source := by simpa only [extChartAt_source] using ha
  have hU : IsCompact U :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hKs)).image L.continuous
  let : μ.IsAddHaarMeasure := by
    dsimp only [μ]
    rw [(Module.finBasis ℝ V).map_addHaar L]
    infer_instance
  have hcutSmooth : ContDiff ℝ ∞ (pushed I a κ) :=
    contDiff_pushed I a hK ha subset_rfl κ.contMDiff
  have hcutSupport : HasCompactSupport (pushed I a κ) :=
    pushed_hasCompactSupport I a hK ha subset_rfl
  obtain ⟨B, hB, hcut⟩ := exists_cutoff_pointwise_energy_bound (F := S)
    hcutSmooth hcutSupport
  have hT : K ⊆ (trivializationAt V (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  obtain ⟨C, hC, hbound⟩ := s.exists_spinorH1_linearCoordinate_bound a b K hK hT hb
    (fun _ _ => BoundarylessManifold.isInteriorPoint) L U subset_rfl
  obtain ⟨c, hc, hvol⟩ := exists_volume_eq_smul_toEuclidean_haar (E := V)
  refine ⟨c * (B * C), mul_nonneg hc.le (mul_nonneg hB hC), fun ψ => ?_⟩
  let f : EuStd → S :=
    ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
      (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm) ∘ L.symm
  let g := originalCutoffCoordinates s a b κ (s.toH1SpinorSection ψ)
  have he : g = fun y => pushed I a κ y • f y := by
    dsimp only [g]
    rw [originalCutoffCoordinates_eq_smul]
    funext y
    exact congrArg (fun v : S => pushed I a κ y • v)
      (originalCoordinates_real s b _ _)
  have hgs : tsupport g ⊆ U := by
    simpa only [U, L, Set.image_image] using
      originalCutoffCoordinates_tsupport s a b κ ha (s.toH1SpinorSection ψ)
  have hg : ContDiff ℝ ∞ g :=
    originalCutoffCoordinates_contDiff s a b κ ha hb (s.toH1SpinorSection ψ)
  have hgc : HasCompactSupport g :=
    originalCutoffCoordinates_hasCompactSupport s a b κ ha (s.toH1SpinorSection ψ)
  have hgv : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgc
  have hgd : MemLp (fderiv ℝ g) 2 μ :=
    (hg.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hgc.fderiv ℝ)
  obtain ⟨hfv, hfd, henergy⟩ := hbound ψ
  change MemLp f 2 (μ.restrict U) at hfv
  change MemLp (fderiv ℝ f) 2 (μ.restrict U) at hfd
  change (∫ y in U, ‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2 ∂μ) ≤ C * ‖ψ‖ ^ 2 at henergy
  have hf (y : EuStd) (hy : y ∈ U) : DifferentiableAt ℝ f y := by
    obtain ⟨z, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have htarget : extChartAt I a x ∈ interior (extChartAt I a).target := by
      rw [(isOpen_extChartAt_target (I := I) a).interior_eq]
      exact (extChartAt I a).map_source (hKs hx)
    have hxb : (extChartAt I a).symm (extChartAt I a x) ∈ s.smoothFrameLiftCover.cover b := by
      rw [(extChartAt I a).left_inv (hKs hx)]
      exact hb hx
    have hf0 := s.contDiffAt_spinorConnectionChart_comp_symm a b (extChartAt I a x)
      htarget hxb (s.toH1SpinorSection ψ) (s.toH1SpinorSection ψ).contMDiff
    have hf1 : DifferentiableAt ℝ
        ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.toH1SpinorSection ψ x)) ∘ (extChartAt I a).symm)
        (L.symm (L (extChartAt I a x))) := by
      rw [L.symm_apply_apply]
      exact hf0.differentiableAt (by simp)
    exact hf1.comp _ L.symm.differentiableAt
  have hpoint (y : EuStd) (hy : y ∈ U) :
      ‖g y‖ ^ 2 + ‖fderiv ℝ g y‖ ^ 2 ≤ B * (‖f y‖ ^ 2 + ‖fderiv ℝ f y‖ ^ 2) :=
    hcut f g y (hf y hy) (Filter.Eventually.of_forall (congrFun he))
  have hbnd := integral_supported_energy_le hU.isClosed.measurableSet hgs hgv hgd hfv hfd hpoint
  have hmul := mul_le_mul_of_nonneg_left henergy hB
  have hμbound : (∫ y, ‖g y‖ ^ 2 + ‖fderiv ℝ g y‖ ^ 2 ∂μ) ≤ (B * C) * ‖ψ‖ ^ 2 := by
    exact hbnd.trans (by simpa only [mul_assoc] using hmul)
  change (∫ y, ‖g y‖ ^ 2 + ‖fderiv ℝ g y‖ ^ 2) ≤ _
  rw [hvol, integral_smul_measure, ENNReal.toReal_ofReal hc.le]
  exact (mul_le_mul_of_nonneg_left hμbound hc.le).trans_eq (by ring)

end Smoothability.SpinSpinCCompatibility
