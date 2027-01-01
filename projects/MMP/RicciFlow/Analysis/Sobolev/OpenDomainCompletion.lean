/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.OpenDomainTests
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm
import RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Pi

/-!
# The native minimal H¹ completion of an open Riemannian submanifold

Canonical compact-test extension induces an isometry of the native completions.
Its range is the existing ambient closed test domain, with the actual scalar L²
zero-extension diagram.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem scalarCore_ext (g : SmoothRiemannianMetric I M)
    {S T : SmoothCcTensorH1 g 0 0}
    (h : TensorRSField.scalar0 S.toCcTensor.toSection =
      TensorRSField.scalar0 T.toCcTensor.toSection) : S = T := by
  apply SmoothCcTensorH1.ext
  apply SmoothCcTensor.ext
  calc
    S.toCcTensor.toSection = (Tensor0SField.fromScalarField ∞
        (TensorRSField.scalar0 S.toCcTensor.toSection)
        (TensorRSField.scalar0_smooth S.toCcTensor.toSection)).toTensorRSField ∞ :=
      (TensorRSField.lift_scalar0 _).symm
    _ = (Tensor0SField.fromScalarField ∞
        (TensorRSField.scalar0 T.toCcTensor.toSection)
        (TensorRSField.scalar0_smooth T.toCcTensor.toSection)).toTensorRSField ∞ := by simp only [h]
    _ = T.toCcTensor.toSection := TensorRSField.lift_scalar0 _

private def openCore (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (S : SmoothCcTensorH1 (g.restrictOpen U) 0 0) : SmoothCcTensorH1 g 0 0 :=
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  let hz := zeroExtend_compactTest g U f (TensorRSField.scalar0_smooth _)
    (SmoothCcTensor.scalar0_hasCompactSupport (g.restrictOpen U) S.toCcTensor)
  ⟨SmoothCcTensor.ofScalar g ((Subtype.val : U → M).extend f 0) hz.1 hz.2.1⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem openCore_scalar (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (S : SmoothCcTensorH1 (g.restrictOpen U) 0 0) :
    TensorRSField.scalar0 (openCore g U S).toCcTensor.toSection =
      (Subtype.val : U → M).extend (TensorRSField.scalar0 S.toCcTensor.toSection) 0 := by
  simp only [openCore, SmoothCcTensor.scalar0_ofScalar]

private def openCoreLinear (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    SmoothCcTensorH1 (g.restrictOpen U) 0 0 →ₗ[ℝ] SmoothCcTensorH1 g 0 0 where
  toFun := openCore g U
  map_add' S T := by
    apply scalarCore_ext g
    simp only [openCore_scalar, SmoothCcTensorH1.toCcTensor_add,
      SmoothCcTensor.toSection_add, TensorRSField.scalar0_add]
    exact (Function.ExtendByZero.linearMap ℝ (Subtype.val : U → M)).map_add _ _
  map_smul' c S := by
    apply scalarCore_ext g
    simp only [openCore_scalar, SmoothCcTensorH1.toCcTensor_smul,
      SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul]
    exact (Function.ExtendByZero.linearMap ℝ (Subtype.val : U → M)).map_smul c _

private theorem openCore_inner (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (S T : SmoothCcTensorH1 (g.restrictOpen U) 0 0) :
    ⟪openCoreLinear g U S, openCoreLinear g U T⟫_ℝ = ⟪S, T⟫_ℝ := by
  have h := inner_scalarCore_zeroExtend g U
    (TensorRSField.scalar0 S.toCcTensor.toSection)
    (TensorRSField.scalar0 T.toCcTensor.toSection)
    (TensorRSField.scalar0_smooth _) (SmoothCcTensor.scalar0_hasCompactSupport _ _)
    (TensorRSField.scalar0_smooth _) (SmoothCcTensor.scalar0_hasCompactSupport _ _)
  rw [← SmoothCcTensorH1.eq_ofScalar_scalar0 (g.restrictOpen U) S,
    ← SmoothCcTensorH1.eq_ofScalar_scalar0 (g.restrictOpen U) T] at h
  exact h

private def openCoreIsometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    SmoothCcTensorH1 (g.restrictOpen U) 0 0 →ₗᵢ[ℝ] TensorH1Compl g 0 0 where
  toLinearMap := (smoothToTensorH1Compl g 0 0).toLinearMap.comp (openCoreLinear g U)
  norm_map' S := by
    change ‖(openCoreLinear g U S : TensorH1Compl g 0 0)‖ = ‖S‖
    rw [UniformSpace.Completion.norm_coe]
    exact ((openCoreLinear g U).isometryOfInner (openCore_inner g U)).norm_map S

/-- Canonical extension of the native minimal open-manifold H¹ completion. -/
def scalarOpenH1Isometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    TensorH1Compl (g.restrictOpen U) 0 0 →ₗᵢ[ℝ] TensorH1Compl g 0 0 := by
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  exact (openCoreIsometry g U).fromCompletion

private theorem scalarOpenH1Isometry_core (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (S : SmoothCcTensorH1 (g.restrictOpen U) 0 0) :
    scalarOpenH1Isometry g U
        (letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
          (Geometry.isSigmaCompact_of_isOpen I U.isOpen);
        smoothToTensorH1Compl (g.restrictOpen U) 0 0 S) =
      smoothToTensorH1Compl g 0 0 (openCore g U S) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  exact (openCoreIsometry g U).fromCompletion_apply_coe S

/-- The completion isometry extends the actual canonical compact scalar test. -/
theorem scalarOpenH1Isometry_ofScalar (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (f : U → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let z : M → ℝ := (Subtype.val : U → M).extend f 0
    let hz := zeroExtend_compactTest g U f hf hfc
    scalarOpenH1Isometry g U (smoothToTensorH1Compl (g.restrictOpen U) 0 0
        (⟨SmoothCcTensor.ofScalar (g.restrictOpen U) f hf hfc⟩ :
          SmoothCcTensorH1 (g.restrictOpen U) 0 0)) =
      smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g z hz.1 hz.2.1⟩ : SmoothCcTensorH1 g 0 0) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  rw [scalarOpenH1Isometry_core]
  apply congrArg (smoothToTensorH1Compl g 0 0)
  apply scalarCore_ext g
  simp only [openCore_scalar, SmoothCcTensor.scalar0_ofScalar]

/-- The range is closed because the source is the complete native H¹ space. -/
theorem isClosed_range_scalarOpenH1Isometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) : IsClosed (Set.range (scalarOpenH1Isometry g U)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  exact (scalarOpenH1Isometry g U).isometry.isClosedEmbedding.isClosed_range

/-- Both inclusions identify the range with the independently defined relative test domain. -/
theorem scalarOpenH1Isometry_range (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    LinearMap.range (scalarOpenH1Isometry g U).toLinearMap =
      scalarRelativeFormDomain g (U : Set M) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  apply le_antisymm
  · rintro b ⟨a, rfl⟩
    refine UniformSpace.Completion.induction_on a
      ((isClosed_scalarRelativeFormDomain g (U : Set M)).preimage
        (scalarOpenH1Isometry g U).continuous) ?_
    intro S
    change scalarOpenH1Isometry g U
      (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S) ∈ _
    rw [scalarOpenH1Isometry_core]
    apply (Submodule.span ℝ (scalarRelativeCore g (U : Set M))).le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨openCore g U S, ?_, rfl⟩
    rw [openCore_scalar]
    rw [(zeroExtend_compactTest g U (TensorRSField.scalar0 S.toCcTensor.toSection)
      (TensorRSField.scalar0_smooth _)
      (SmoothCcTensor.scalar0_hasCompactSupport (g.restrictOpen U) _)).2.2.1]
    rintro x ⟨y, _, rfl⟩
    exact y.property
  · apply Submodule.topologicalClosure_minimal
      (Submodule.span ℝ (scalarRelativeCore g (U : Set M))) ?_
      (isClosed_range_scalarOpenH1Isometry g U)
    apply Submodule.span_le.mpr
    rintro b ⟨S, hS, rfl⟩
    let f := TensorRSField.scalar0 S.toCcTensor.toSection
    have hf := TensorRSField.scalar0_smooth S.toCcTensor.toSection
    have hfc := SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor
    have hr := restrict_compactTest U f hf hfc hS
    let R : SmoothCcTensorH1 (g.restrictOpen U) 0 0 :=
      ⟨SmoothCcTensor.ofScalar (g.restrictOpen U) (fun x : U => f x) hr.1 hr.2.1⟩
    refine ⟨smoothToTensorH1Compl (g.restrictOpen U) 0 0 R, ?_⟩
    change scalarOpenH1Isometry g U
      (smoothToTensorH1Compl (g.restrictOpen U) 0 0 R) = _
    rw [scalarOpenH1Isometry_core]
    apply congrArg (smoothToTensorH1Compl g 0 0)
    apply scalarCore_ext g
    simp only [openCore_scalar, R, SmoothCcTensor.scalar0_ofScalar]
    exact hr.2.2.2

/-- The native open H¹ completion is canonically isometric to the existing relative domain. -/
def scalarOpenH1Equiv (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    TensorH1Compl (g.restrictOpen U) 0 0 ≃ₗᵢ[ℝ] scalarRelativeFormDomain g (U : Set M) := by
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  exact (scalarOpenH1Isometry g U).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (scalarOpenH1Isometry_range g U))

/-- The relative-domain equivalence has exactly the canonical ambient extension. -/
theorem scalarOpenH1Equiv_coe (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0,
      (scalarOpenH1Equiv g U a : TensorH1Compl g 0 0) = scalarOpenH1Isometry g U a := by
  intro a
  rfl

/-- The actual scalar realization commutes with the all-L² zero-extension map. -/
theorem scalarOpenH1Isometry_scalar (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0,
      tensor00ScalarL2Isometry g
        (TensorH1ComplToTensorL2 g 0 0 (scalarOpenH1Isometry g U a)) =
      scalarOpenL2Isometry g U (tensor00ScalarL2Isometry (g.restrictOpen U)
        (TensorH1ComplToTensorL2 (g.restrictOpen U) 0 0 a)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro a
  refine UniformSpace.Completion.ext'
    (((tensor00ScalarL2Isometry g).continuous.comp
      (TensorH1ComplToTensorL2 g 0 0).continuous).comp
        (scalarOpenH1Isometry g U).continuous)
    ((scalarOpenL2Isometry g U).continuous.comp
      ((tensor00ScalarL2Isometry (g.restrictOpen U)).continuous.comp
        (TensorH1ComplToTensorL2 (g.restrictOpen U) 0 0).continuous)) ?_ a
  intro S
  change tensor00ScalarL2Isometry g (TensorH1ComplToTensorL2 g 0 0
      (scalarOpenH1Isometry g U (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S))) =
    scalarOpenL2Isometry g U (tensor00ScalarL2Isometry (g.restrictOpen U)
      (TensorH1ComplToTensorL2 (g.restrictOpen U) 0 0
        (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S)))
  rw [scalarOpenH1Isometry_core,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  change tensor00ScalarL2Isometry g (SmoothCcTensor.toL2 _) =
    scalarOpenL2Isometry g U
      (tensor00ScalarL2Isometry (g.restrictOpen U) (SmoothCcTensor.toL2 _))
  rw [tensor00ScalarL2Isometry_toL2, tensor00ScalarL2Isometry_toL2]
  apply Lp.ext
  have hl := MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (openCore g U S).toCcTensor 2)
  have hr := scalarOpenL2Isometry_coe_of_ae g U
    ((SmoothCcTensor.memLp_scalar0 (g.restrictOpen U) S.toCcTensor 2).toLp _)
    (TensorRSField.scalar0 S.toCcTensor.toSection)
    (MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 (g.restrictOpen U) S.toCcTensor 2))
  have he : TensorRSField.scalar0 (openCore g U S).toCcTensor.toSection
      =ᵐ[riemannianVolumeMeasure I M g]
      (Subtype.val : U → M).extend (TensorRSField.scalar0 S.toCcTensor.toSection) 0 :=
    Filter.Eventually.of_forall (congrFun (openCore_scalar g U S))
  exact hl.trans (he.trans hr.symm)

/-- The ambient scalar representative of every extended H¹ element vanishes a.e. off U. -/
theorem scalarOpenH1Isometry_zero_off (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0,
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U →
        tensor00ScalarL2Isometry g
          (TensorH1ComplToTensorL2 g 0 0 (scalarOpenH1Isometry g U a)) x = 0 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro a
  rw [scalarOpenH1Isometry_scalar]
  exact scalarOpenL2Isometry_zero_off g U _

/-- The compact scalar test rule determines the completion isometry uniquely. -/
theorem exists_unique_scalarOpenH1Isometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∃! T : TensorH1Compl (g.restrictOpen U) 0 0 →ₗᵢ[ℝ] TensorH1Compl g 0 0,
      ∀ (f : U → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f),
        let z : M → ℝ := (Subtype.val : U → M).extend f 0
        ∃ (hz : ContMDiff I 𝓘(ℝ, ℝ) ∞ z) (hzc : HasCompactSupport z),
          T (smoothToTensorH1Compl (g.restrictOpen U) 0 0
            (⟨SmoothCcTensor.ofScalar (g.restrictOpen U) f hf hfc⟩ :
              SmoothCcTensorH1 (g.restrictOpen U) 0 0)) =
          smoothToTensorH1Compl g 0 0
            (⟨SmoothCcTensor.ofScalar g z hz hzc⟩ : SmoothCcTensorH1 g 0 0) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  refine ⟨scalarOpenH1Isometry g U, ?_, ?_⟩
  · intro f hf hfc
    exact ⟨(zeroExtend_compactTest g U f hf hfc).1,
      (zeroExtend_compactTest g U f hf hfc).2.1,
      scalarOpenH1Isometry_ofScalar g U f hf hfc⟩
  · intro T hT
    apply DFunLike.ext'
    refine UniformSpace.Completion.ext T.continuous
      (scalarOpenH1Isometry g U).continuous ?_
    intro S
    obtain ⟨hz, hzc, h⟩ := hT (TensorRSField.scalar0 S.toCcTensor.toSection)
      (TensorRSField.scalar0_smooth _)
      (SmoothCcTensor.scalar0_hasCompactSupport (g.restrictOpen U) S.toCcTensor)
    have hs := congrArg (smoothToTensorH1Compl (g.restrictOpen U) 0 0)
      (SmoothCcTensorH1.eq_ofScalar_scalar0 (g.restrictOpen U) S)
    change T (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S) =
      scalarOpenH1Isometry g U (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S)
    rw [hs, h]
    exact (scalarOpenH1Isometry_ofScalar g U _ _ _).symm

/-- Every element of the empty open-manifold completion extends to zero. -/
theorem scalarOpenH1Isometry_bot (g : SmoothRiemannianMetric I M) :
    let U : TopologicalSpace.Opens M := ⊥
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0, scalarOpenH1Isometry g U a = 0 := by
  intro U
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro a
  refine UniformSpace.Completion.ext' (scalarOpenH1Isometry g U).continuous
    continuous_const ?_ a
  intro S
  change scalarOpenH1Isometry g U (smoothToTensorH1Compl (g.restrictOpen U) 0 0 S) = 0
  rw [scalarOpenH1Isometry_core]
  have h : openCore g U S = 0 := by
    apply scalarCore_ext g
    simp only [openCore_scalar, SmoothCcTensorH1.toCcTensor_zero,
      SmoothCcTensor.toSection_zero, TensorRSField.scalar0_zero]
    funext x
    apply Function.extend_apply'
    rintro ⟨y, _⟩
    exact y.property
  rw [h, map_zero]

/-- For the full open subtype the canonical H¹ isometry is onto the ambient completion. -/
theorem scalarOpenH1Isometry_top_surjective (g : SmoothRiemannianMetric I M) :
    Function.Surjective (scalarOpenH1Isometry g ⊤) := by
  let : SigmaCompactSpace (⊤ : TopologicalSpace.Opens M) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (⊤ : TopologicalSpace.Opens M).isOpen)
  apply LinearMap.range_eq_top.mp
  rw [scalarOpenH1Isometry_range]
  exact scalarRelativeFormDomain_univ g

end DifferentialGeometry.Analysis.Sobolev
