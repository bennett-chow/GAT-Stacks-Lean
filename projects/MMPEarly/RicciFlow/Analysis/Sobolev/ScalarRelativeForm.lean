/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Projection
import RicciFlow.Analysis.Integration.L2.ScalarLift
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Native relative scalar H¹ test domains

The relative domain is the closed span of actual native rank-zero compact tests.
It equals the closure of single canonical smooth compact scalar lifts, with the
inherited native H¹ norm. No openness or energy-form construction is required.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual native rank-zero compact core supported in the specified set. -/
def scalarRelativeCore (g : SmoothRiemannianMetric I M) (D : Set M) :
    Set (TensorH1Compl g 0 0) :=
  {a | ∃ S : SmoothCcTensorH1 g 0 0,
    tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ D ∧
      smoothToTensorH1Compl g 0 0 S = a}

/-- Actual canonical compact scalar test images supported in the specified set. -/
def scalarCompactCore (g : SmoothRiemannianMetric I M) (D : Set M) :
    Set (TensorH1Compl g 0 0) :=
  {a | ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (hfc : HasCompactSupport f),
    tsupport f ⊆ D ∧ a = smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g f hf hfc⟩ : SmoothCcTensorH1 g 0 0)}

/-- Closed test-generated submodule of the existing native H¹ completion. -/
def scalarRelativeFormDomain (g : SmoothRiemannianMetric I M) (D : Set M) :
    Submodule ℝ (TensorH1Compl g 0 0) :=
  (Submodule.span ℝ (scalarRelativeCore g D)).topologicalClosure

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Scalar evaluation of a native compact rank-zero tensor has compact support. -/
theorem _root_.DifferentialGeometry.Integral.L2.SmoothCcTensor.scalar0_hasCompactSupport
    (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) :
    HasCompactSupport (TensorRSField.scalar0 S.toSection) := by
  apply HasCompactSupport.of_support_subset_isCompact S.hasCompactSupport
  intro x hx
  apply subset_tsupport S.toFun
  rw [Function.mem_support] at hx ⊢
  intro hzero
  apply hx
  unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
  change (S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
    (1 : ℝ)) Fin.elim0 = 0
  rw [hzero]
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Every actual native rank-zero core element is its canonical scalar lift. -/
theorem SmoothCcTensorH1.eq_ofScalar_scalar0 (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    S = (⟨SmoothCcTensor.ofScalar g (TensorRSField.scalar0 S.toCcTensor.toSection)
      (TensorRSField.scalar0_smooth S.toCcTensor.toSection)
      (SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor)⟩ :
      SmoothCcTensorH1 g 0 0) := by
  apply SmoothCcTensorH1.ext
  apply SmoothCcTensor.ext
  exact (TensorRSField.lift_scalar0 S.toCcTensor.toSection).symm

/-- The native supported core and canonical compact scalar-lift core agree exactly. -/
theorem scalarRelativeCore_eq_scalarCompactCore (g : SmoothRiemannianMetric I M)
    (D : Set M) : scalarRelativeCore g D = scalarCompactCore g D := by
  ext a
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨TensorRSField.scalar0 S.toCcTensor.toSection,
      TensorRSField.scalar0_smooth _, SmoothCcTensor.scalar0_hasCompactSupport g _, hS, ?_⟩
    exact congrArg (smoothToTensorH1Compl g 0 0) (SmoothCcTensorH1.eq_ofScalar_scalar0 g S)
  · rintro ⟨f, hf, hfc, hfD, rfl⟩
    refine ⟨⟨SmoothCcTensor.ofScalar g f hf hfc⟩, ?_, rfl⟩
    simpa only [SmoothCcTensor.scalar0_ofScalar] using hfD

private def scalarRelativeCoreSubmodule (g : SmoothRiemannianMetric I M) (D : Set M) :
    Submodule ℝ (TensorH1Compl g 0 0) where
  carrier := scalarRelativeCore g D
  zero_mem' := by
    refine ⟨0, ?_, map_zero _⟩
    simp
  add_mem' := by
    rintro a b ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    refine ⟨S + T, ?_, map_add _ _ _⟩
    simp only [SmoothCcTensorH1.toCcTensor_add, SmoothCcTensor.toSection_add,
      TensorRSField.scalar0_add]
    exact (tsupport_add _ _).trans (union_subset hS hT)
  smul_mem' := by
    rintro c a ⟨S, hS, rfl⟩
    refine ⟨c • S, ?_, map_smul _ _ _⟩
    simp only [SmoothCcTensorH1.toCcTensor_smul, SmoothCcTensor.toSection_smul,
      TensorRSField.scalar0_smul]
    exact (tsupport_smul_subset_right (fun _ : M => c) _).trans hS

/-- The defining closed span can equally be generated by canonical scalar lifts. -/
theorem scalarRelativeFormDomain_eq_closedSpan (g : SmoothRiemannianMetric I M)
    (D : Set M) : scalarRelativeFormDomain g D =
      (Submodule.span ℝ (scalarCompactCore g D)).topologicalClosure := by
  rw [scalarRelativeFormDomain, scalarRelativeCore_eq_scalarCompactCore]

/-- Finite linear spans introduce no new tests: the carrier is the single-test closure. -/
theorem scalarRelativeFormDomain_coe (g : SmoothRiemannianMetric I M) (D : Set M) :
    (scalarRelativeFormDomain g D : Set (TensorH1Compl g 0 0)) =
      closure (scalarCompactCore g D) := by
  have hspan : Submodule.span ℝ (scalarRelativeCore g D) = scalarRelativeCoreSubmodule g D :=
    Submodule.span_eq (scalarRelativeCoreSubmodule g D)
  rw [scalarRelativeFormDomain, hspan, Submodule.topologicalClosure_coe]
  exact congrArg closure (scalarRelativeCore_eq_scalarCompactCore g D)

/-- The relative domain carries the inherited complete native H¹ norm. -/
instance scalarRelativeFormDomain_completeSpace (g : SmoothRiemannianMetric I M)
    (D : Set M) : CompleteSpace (scalarRelativeFormDomain g D) := by
  unfold scalarRelativeFormDomain
  infer_instance

/-- The actual scalar realization remains injective on each relative domain. -/
theorem scalarRelativeFormDomain_scalarH1ToL2_injective
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    Function.Injective (fun a : scalarRelativeFormDomain g D => scalarH1ToL2 g a) := by
  intro a b hab
  exact Subtype.ext (scalarH1ToL2_injective g hab)

/-- Every relative element is approximated by one genuine smooth compact scalar test. -/
theorem scalarRelativeFormDomain_exists_smooth_approx
    (g : SmoothRiemannianMetric I M) (D : Set M) (a : TensorH1Compl g 0 0)
    (ha : a ∈ scalarRelativeFormDomain g D) (ε : ℝ) (hε : 0 < ε) :
    ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f),
      tsupport f ⊆ D ∧
      ‖a - smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g f hf hfc⟩ : SmoothCcTensorH1 g 0 0)‖ < ε := by
  rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe] at ha
  obtain ⟨b, ⟨f, hf, hfc, hfD, rfl⟩, hab⟩ := Metric.mem_closure_iff.mp ha ε hε
  exact ⟨f, hf, hfc, hfD, by simpa only [dist_eq_norm] using hab⟩

/-- The relative domain is closed in the full native H¹ topology. -/
theorem isClosed_scalarRelativeFormDomain (g : SmoothRiemannianMetric I M) (D : Set M) :
    IsClosed (scalarRelativeFormDomain g D : Set (TensorH1Compl g 0 0)) :=
  (Submodule.span ℝ (scalarRelativeCore g D)).isClosed_topologicalClosure

/-- A full H¹ sequence in the relative domain retains membership at its limit. -/
theorem scalarRelativeFormDomain_mem_of_tendsto (g : SmoothRiemannianMetric I M)
    (D : Set M) (a : ℕ → TensorH1Compl g 0 0) (b : TensorH1Compl g 0 0)
    (ha : ∀ n, a n ∈ scalarRelativeFormDomain g D) (hab : Tendsto a atTop (𝓝 b)) :
    b ∈ scalarRelativeFormDomain g D :=
  (isClosed_scalarRelativeFormDomain g D).mem_of_tendsto hab
    (Eventually.of_forall ha)

/-- H¹-Cauchy relative sequences converge as full sequences, retaining their scalar class. -/
theorem scalarRelativeFormDomain_exists_tendsto (g : SmoothRiemannianMetric I M)
    (D : Set M) (a : ℕ → TensorH1Compl g 0 0)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (ha : ∀ n, a n ∈ scalarRelativeFormDomain g D) (hc : CauchySeq a)
    (hu : Tendsto (fun n => scalarH1ToL2 g (a n)) atTop (𝓝 u)) :
    ∃ b ∈ scalarRelativeFormDomain g D,
      scalarH1ToL2 g b = u ∧ Tendsto a atTop (𝓝 b) := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨b, scalarRelativeFormDomain_mem_of_tendsto g D a b ha hb,
    tendsto_nhds_unique ((scalarH1ToL2 g).continuous.tendsto b |>.comp hb) hu, hb⟩

/-- The empty relative domain is the zero submodule. -/
@[simp] theorem scalarRelativeFormDomain_empty (g : SmoothRiemannianMetric I M) :
    scalarRelativeFormDomain g ∅ = ⊥ := by
  have hcore : scalarRelativeCoreSubmodule g ∅ = ⊥ := by
    apply le_antisymm ?_ bot_le
    rintro a ⟨S, hS, rfl⟩
    have hf : TensorRSField.scalar0 S.toCcTensor.toSection = 0 :=
      tsupport_eq_empty_iff.mp (Set.subset_empty_iff.mp hS)
    change smoothToTensorH1Compl g 0 0 S = 0
    apply scalarH1ToL2_injective g
    rw [map_zero, scalarH1ToL2_smoothToTensorH1Compl]
    simp only [hf, MemLp.toLp_zero]
  have hspan : Submodule.span ℝ (scalarRelativeCore g ∅) = scalarRelativeCoreSubmodule g ∅ :=
    Submodule.span_eq (scalarRelativeCoreSubmodule g ∅)
  rw [scalarRelativeFormDomain, hspan, hcore]
  exact isClosed_singleton.submodule_topologicalClosure_eq

/-- The full relative domain recovers the entire native H¹ completion. -/
@[simp] theorem scalarRelativeFormDomain_univ (g : SmoothRiemannianMetric I M) :
    scalarRelativeFormDomain g Set.univ = ⊤ := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  apply Dense.mono ?_ (UniformSpace.Completion.denseRange_coe
    (α := SmoothCcTensorH1 g 0 0))
  rintro a ⟨S, rfl⟩
  exact Submodule.subset_span ⟨S, subset_univ _, rfl⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
