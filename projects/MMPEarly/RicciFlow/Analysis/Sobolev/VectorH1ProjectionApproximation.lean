/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1CountableCore

/-!
# Native vector H¹ projection approximation

Orthogonal projections onto the constructed compact H¹ prefix spans converge in
the actual completion. The native forgetful map gives compatible L² convergence;
its norm defect records covariant energy. Physical integrals are used only for
actual compact tangent representatives.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Canonical coefficients in the actual finite H¹ span. -/
def vectorH1ProjectionCoeff (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ) :
    TensorH1Compl g 1 0 →L[ℝ] vectorH1CountableSpan g U n :=
  (vectorH1CountableSpan g U n).orthogonalProjectionOnto

/-- The native H¹ orthogonal projection onto the literal finite prefix span. -/
def vectorH1Projection (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ) :
    TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 :=
  (vectorH1CountableSpan g U n).starProjection

/-- The native completed covariant-energy defect. -/
def vectorH1Energy (g : SmoothRiemannianMetric I M) (A : TensorH1Compl g 1 0) : ℝ :=
  ‖A‖ ^ 2 - ‖TensorH1ComplToTensorL2 g 1 0 A‖ ^ 2

/-- Forgetting the covariant derivative contracts the actual completed norm. -/
theorem norm_vectorH1ToL2_le (g : SmoothRiemannianMetric I M) (A : TensorH1Compl g 1 0) :
    ‖TensorH1ComplToTensorL2 g 1 0 A‖ ≤ ‖A‖ := by
  refine UniformSpace.Completion.induction_on A
    (isClosed_le (TensorH1ComplToTensorL2 g 1 0).continuous.norm continuous_norm) ?_
  intro S
  change ‖TensorH1ComplToTensorL2 g 1 0 (smoothToTensorH1Compl g 1 0 S)‖ ≤
    ‖(S : TensorH1Compl g 1 0)‖
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

/-- Completed covariant energy is nonnegative, without a raw representative. -/
theorem vectorH1Energy_nonneg (g : SmoothRiemannianMetric I M) (A : TensorH1Compl g 1 0) :
    0 ≤ vectorH1Energy g A := by
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_vectorH1ToL2_le g A))

/-- Covariant energy is bounded by the actual H¹ norm squared. -/
theorem vectorH1Energy_le_norm_sq (g : SmoothRiemannianMetric I M)
    (A : TensorH1Compl g 1 0) : vectorH1Energy g A ≤ ‖A‖ ^ 2 :=
  sub_le_self _ (sq_nonneg _)

/-- The native completed energy is continuous. -/
theorem continuous_vectorH1Energy (g : SmoothRiemannianMetric I M) :
    Continuous (vectorH1Energy g) :=
  (continuous_norm.pow 2).sub ((TensorH1ComplToTensorL2 g 1 0).continuous.norm.pow 2)

/-- The coefficient is exactly the projection viewed in its actual span. -/
@[simp] theorem vectorH1ProjectionCoeff_val (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (A : TensorH1Compl g 1 0) :
    (vectorH1ProjectionCoeff g U n A).val = vectorH1Projection g U n A := rfl

/-- The actual H¹ residual is orthogonal to the finite trial span. -/
theorem vectorH1Projection_orthogonal (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (A : TensorH1Compl g 1 0) (v : vectorH1CountableSpan g U n) :
    ⟪A - vectorH1Projection g U n A, v.val⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero _ _ v.property

/-- The native H¹ projection is the best approximation in its actual span. -/
theorem vectorH1Projection_bestApproximation (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (A : TensorH1Compl g 1 0) (v : vectorH1CountableSpan g U n) :
    ‖A - vectorH1Projection g U n A‖ ≤ ‖A - v.val‖ := by
  rw [vectorH1Projection, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ v

/-- Pythagoras holds in the native H¹ inner product. -/
theorem vectorH1Projection_pythagoras (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (A : TensorH1Compl g 1 0) :
    ‖A‖ ^ 2 = ‖vectorH1Projection g U n A‖ ^ 2 + ‖A - vectorH1Projection g U n A‖ ^ 2 := by
  simpa only [vectorH1Projection, Submodule.starProjection_orthogonal_val] using
    Submodule.norm_sq_eq_add_norm_sq_starProjection A (vectorH1CountableSpan g U n)

/-- Native H¹ projections are idempotent. -/
@[simp] theorem vectorH1Projection_idempotent (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (A : TensorH1Compl g 1 0) :
    vectorH1Projection g U n (vectorH1Projection g U n A) = vectorH1Projection g U n A :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

/-- Native H¹ projection is norm-contracting. -/
theorem norm_vectorH1Projection_le (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ)
    (A : TensorH1Compl g 1 0) : ‖vectorH1Projection g U n A‖ ≤ ‖A‖ :=
  (vectorH1CountableSpan g U n).norm_starProjection_apply_le A

/-- Both compositions of nested projections give the smaller H¹ projection. -/
theorem vectorH1Projection_nested (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) {m n : ℕ} (hmn : m ≤ n)
    (A : TensorH1Compl g 1 0) :
    vectorH1Projection g U m (vectorH1Projection g U n A) = vectorH1Projection g U m A ∧
    vectorH1Projection g U n (vectorH1Projection g U m A) = vectorH1Projection g U m A := by
  constructor
  · exact congrArg (fun T : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 => T A)
      (Submodule.starProjection_comp_starProjection_of_le (vectorH1CountableSpan_mono g U hmn))
  · exact Submodule.starProjection_eq_self_iff.mpr
      (vectorH1CountableSpan_mono g U hmn (Submodule.starProjection_apply_mem _ _))

/-- Only the total H¹ residual norm is asserted monotone. -/
theorem vectorH1Projection_error_antitone (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (A : TensorH1Compl g 1 0) :
    Antitone (fun n => ‖A - vectorH1Projection g U n A‖) := by
  intro m n hmn
  exact vectorH1Projection_bestApproximation g U n A
    ⟨vectorH1Projection g U m A,
      vectorH1CountableSpan_mono g U hmn (Submodule.starProjection_apply_mem _ _)⟩

/-- Dense compact generators give whole-sequence convergence of their H¹ projections. -/
theorem tendsto_vectorH1Projection (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n))) (A : TensorH1Compl g 1 0) :
    Tendsto (fun n => vectorH1Projection g U n A) atTop (𝓝 A) := by
  apply Submodule.starProjection_tendsto_self _ (vectorH1CountableSpan_mono g U) A
  have hd : Dense (((⨆ n, vectorH1CountableSpan g U n) :
      Submodule ℝ (TensorH1Compl g 1 0)) : Set (TensorH1Compl g 1 0)) := by
    apply hU.mono
    rintro z ⟨i, rfl⟩
    exact (le_iSup (vectorH1CountableSpan g U) (i + 1))
      (Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩)
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mp hd).ge

/-- H¹ projection convergence gives genuine native L² convergence and simultaneous
H¹ norm, L² mass and completed covariant-energy recovery. -/
theorem vectorH1Projection_recovery (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (hU : DenseRange (fun n => compactVectorToH1 g (U n))) (A : TensorH1Compl g 1 0) :
    Tendsto (fun n => TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A)) atTop
      (𝓝 (TensorH1ComplToTensorL2 g 1 0 A)) ∧
    Tendsto (fun n => ‖vectorH1Projection g U n A - A‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A - A)‖ ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun n => vectorH1Energy g (vectorH1Projection g U n A - A)) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖vectorH1Projection g U n A‖ ^ 2) atTop (𝓝 (‖A‖ ^ 2)) ∧
    Tendsto (fun n => ‖TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A)‖ ^ 2)
      atTop (𝓝 (‖TensorH1ComplToTensorL2 g 1 0 A‖ ^ 2)) ∧
    Tendsto (fun n => vectorH1Energy g (vectorH1Projection g U n A)) atTop
      (𝓝 (vectorH1Energy g A)) := by
  have hp := tendsto_vectorH1Projection g U hU A
  have hl := (TensorH1ComplToTensorL2 g 1 0).continuous.tendsto A |>.comp hp
  have he : Tendsto (fun n => vectorH1Projection g U n A - A) atTop (𝓝 0) := by
    simpa only [sub_self] using hp.sub_const A
  have heL := (TensorH1ComplToTensorL2 g 1 0).continuous.tendsto 0 |>.comp he
  have heE := (continuous_vectorH1Energy g).tendsto 0 |>.comp he
  refine ⟨hl, ?_, ?_, ?_, hp.norm.pow 2, hl.norm.pow 2,
    (continuous_vectorH1Energy g).tendsto A |>.comp hp⟩
  · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using he.norm.pow 2
  · simpa only [Function.comp_def, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      using heL.norm.pow 2
  · simpa only [Function.comp_def, vectorH1Energy, map_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sub_self]
      using heE

/-- Physical mass density of an actual compact tangent field. -/
def vectorH1MassDensity (g : SmoothRiemannianMetric I M)
    (W : compactlySupportedSmoothTangentSections I M) (x : M) : ℝ :=
  g.inner x (W.val x) (W.val x)

/-- Physical Levi-Civita Hom-gradient density of an actual compact tangent field. -/
def vectorH1GradientDensity (g : SmoothRiemannianMetric I M)
    (W : compactlySupportedSmoothTangentSections I M) (x : M) : ℝ :=
  (MetricFiberData.hom (tangentMetricData g x).metric
    (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun W.val x).toLinearMap ((LeviCivita g).toFun W.val x).toLinearMap

omit [I.Boundaryless] in
/-- Compact tangent mass has the actual spatial integral domain. -/
theorem integrable_vectorH1MassDensity (g : SmoothRiemannianMetric I M)
    (W : compactlySupportedSmoothTangentSections I M) :
    Integrable (vectorH1MassDensity g W) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support W W

/-- Compact tangent covariant energy has the actual spatial integral domain. -/
theorem integrable_vectorH1GradientDensity (g : SmoothRiemannianMetric I M)
    (W : compactlySupportedSmoothTangentSections I M) :
    Integrable (vectorH1GradientDensity g W) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support W W

/-- Actual compact H¹ norm is physical mass plus covariant energy. -/
theorem norm_sq_compactVectorToH1 (g : SmoothRiemannianMetric I M)
    (W : compactlySupportedSmoothTangentSections I M) :
    ‖compactVectorToH1 g W‖ ^ 2 =
      (∫ x, vectorH1MassDensity g W x ∂riemannianVolumeMeasure I M g) +
      ∫ x, vectorH1GradientDensity g W x ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_compactVectorToH1 g W W

omit [I.Boundaryless] in
/-- Actual compact L² norm is physical mass. -/
theorem norm_sq_compactVectorToL2 (g : SmoothRiemannianMetric I M)
    (W : compactlySupportedSmoothTangentSections I M) :
    ‖compactVectorToL2 g W‖ ^ 2 =
      ∫ x, vectorH1MassDensity g W x ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_compactVectorToL2 g W W

/-- The completed energy defect agrees with actual covariant energy on compact fields. -/
theorem vectorH1Energy_compactVectorToH1 (g : SmoothRiemannianMetric I M)
    (W : compactlySupportedSmoothTangentSections I M) :
    vectorH1Energy g (compactVectorToH1 g W) =
      ∫ x, vectorH1GradientDensity g W x ∂riemannianVolumeMeasure I M g := by
  rw [vectorH1Energy, TensorH1ComplToTensorL2_compactVectorToH1,
    norm_sq_compactVectorToH1, norm_sq_compactVectorToL2]
  ring

/-- An actual compact smooth representative of the projected H¹ datum. -/
def vectorH1ProjectionField (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (n : ℕ) (A : TensorH1Compl g 1 0) : compactlySupportedSmoothTangentSections I M :=
  ⟨J n (vectorH1ProjectionCoeff g U n A), hJ n _⟩

/-- Actual compact error for an actual compact representative target. -/
def vectorH1ProjectionError (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (W : compactlySupportedSmoothTangentSections I M) (n : ℕ) :
    compactlySupportedSmoothTangentSections I M :=
  vectorH1ProjectionField g U J hJ n (compactVectorToH1 g W) - W

section Realization
variable (g : SmoothRiemannianMetric I M)
  (U : ℕ → compactlySupportedSmoothTangentSections I M)
  (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
  (hH : ∀ n (v : vectorH1CountableSpan g U n),
    smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val)

include hH

/-- Compact realization completes to exactly the native H¹ projection. -/
theorem compactVectorToH1_vectorH1ProjectionField (n : ℕ) (A : TensorH1Compl g 1 0) :
    compactVectorToH1 g (vectorH1ProjectionField g U J hJ n A) = vectorH1Projection g U n A :=
  hH n (vectorH1ProjectionCoeff g U n A)

/-- The finite coefficient realizing a projection is unique. -/
theorem vectorH1ProjectionCoeff_unique (n : ℕ) (A : TensorH1Compl g 1 0)
    (v : vectorH1CountableSpan g U n) :
    smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) =
      vectorH1Projection g U n A ↔ v = vectorH1ProjectionCoeff g U n A := by
  rw [hH]
  exact Subtype.ext_iff.symm

/-- Projected compact realization commutes with the actual native forgetful map. -/
theorem vectorH1Projection_toL2 (n : ℕ) (A : TensorH1Compl g 1 0) :
    TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A) =
      vectorCoreToL2 g (J n) (hJ n) (vectorH1ProjectionCoeff g U n A) := by
  exact (congrArg (TensorH1ComplToTensorL2 g 1 0)
    (hH n (vectorH1ProjectionCoeff g U n A))).symm.trans
      (TensorH1ComplToTensorL2_vectorCoreToTensorH1 g (J n) (hJ n) _)

/-- The actual compact error completes to the actual H¹ projection residual. -/
theorem compactVectorToH1_vectorH1ProjectionError
    (W : compactlySupportedSmoothTangentSections I M) (n : ℕ) :
    compactVectorToH1 g (vectorH1ProjectionError g U J hJ W n) =
      vectorH1Projection g U n (compactVectorToH1 g W) - compactVectorToH1 g W := by
  rw [vectorH1ProjectionError, map_sub, compactVectorToH1_vectorH1ProjectionField g U J hJ hH]

/-- Actual physical compact error integrals vanish, and projected physical mass
and covariant energy recover the target's mass and covariant energy. -/
theorem vectorH1Projection_physical_limits
    (hU : DenseRange (fun n => compactVectorToH1 g (U n)))
    (W : compactlySupportedSmoothTangentSections I M) :
    Tendsto (fun n => ∫ x, vectorH1MassDensity g (vectorH1ProjectionError g U J hJ W n) x
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, vectorH1GradientDensity g (vectorH1ProjectionError g U J hJ W n) x
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x,
      vectorH1MassDensity g (vectorH1ProjectionField g U J hJ n (compactVectorToH1 g W)) x
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, vectorH1MassDensity g W x ∂riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x,
      vectorH1GradientDensity g (vectorH1ProjectionField g U J hJ n (compactVectorToH1 g W)) x
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, vectorH1GradientDensity g W x ∂riemannianVolumeMeasure I M g)) := by
  obtain ⟨_, _, heL, heE, _, hpL, hpE⟩ := vectorH1Projection_recovery g U hU (compactVectorToH1 g W)
  have hm (V : compactlySupportedSmoothTangentSections I M) :
      (∫ x, vectorH1MassDensity g V x ∂riemannianVolumeMeasure I M g) =
        ‖TensorH1ComplToTensorL2 g 1 0 (compactVectorToH1 g V)‖ ^ 2 := by
    rw [TensorH1ComplToTensorL2_compactVectorToH1, norm_sq_compactVectorToL2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hm, compactVectorToH1_vectorH1ProjectionError g U J hJ hH] using heL
  · simpa only [← vectorH1Energy_compactVectorToH1,
      compactVectorToH1_vectorH1ProjectionError g U J hJ hH] using heE
  · simpa only [hm, compactVectorToH1_vectorH1ProjectionField g U J hJ hH] using hpL
  · simpa only [← vectorH1Energy_compactVectorToH1,
      compactVectorToH1_vectorH1ProjectionField g U J hJ hH] using hpE

end Realization

/-- Exact properties of one constructed264 compact tangent family. -/
def VectorH1ProjectionFamily (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)) : Prop :=
  DenseRange (fun n => compactVectorToH1 g (U n)) ∧
  DenseRange (fun n => compactVectorToL2 g (U n)) ∧
  (∀ n, Function.Injective (J n)) ∧
  (∀ n (v : vectorH1CountableSpan g U n),
    smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val) ∧
  (∀ n (v : vectorH1CountableSpan g U n),
    TensorH1ComplToTensorL2 g 1 0 v.val = vectorCoreToL2 g (J n) (hJ n) v) ∧
  Monotone (fun n => Set.range (fun v : vectorH1CountableSpan g U n =>
    smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v))) ∧
  Dense (⋃ n, Set.range (fun v : vectorH1CountableSpan g U n =>
    smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v))) ∧
  Monotone (fun n => Set.range (vectorCoreToL2 g (J n) (hJ n))) ∧
  Dense (⋃ n, Set.range (vectorCoreToL2 g (J n) (hJ n)))

/-- Geometry produces one compact H¹ trial family before arbitrary completed data;
its actual projections converge in H¹ and L² with vanishing covariant-energy error. -/
theorem exists_vectorH1Projection_family (g : SmoothRiemannianMetric I M) :
    ∃ U : ℕ → compactlySupportedSmoothTangentSections I M,
      ∃ (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)),
        VectorH1ProjectionFamily g U J hJ ∧
        ∀ A : TensorH1Compl g 1 0,
          Tendsto (fun n => vectorH1Projection g U n A) atTop (𝓝 A) ∧
          Tendsto (fun n => TensorH1ComplToTensorL2 g 1 0 (vectorH1Projection g U n A)) atTop
            (𝓝 (TensorH1ComplToTensorL2 g 1 0 A)) ∧
          Tendsto (fun n => vectorH1Energy g (vectorH1Projection g U n A - A)) atTop (𝓝 0) := by
  obtain ⟨U, hU, hUL, J, hJ, hJi, hH, hL, hm, hd, hmL, hdL⟩ :=
    exists_dense_vectorH1Core_family g
  refine ⟨U, J, hJ, ⟨hU, hUL, hJi, hH, hL, hm, hd, hmL, hdL⟩, ?_⟩
  intro A
  have hr := vectorH1Projection_recovery g U hU A
  exact ⟨tendsto_vectorH1Projection g U hU A, hr.1, hr.2.2.2.1⟩

end DifferentialGeometry.Integral.L2
