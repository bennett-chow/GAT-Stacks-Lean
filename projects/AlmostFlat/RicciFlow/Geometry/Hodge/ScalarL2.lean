/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.L2Completion
import DifferentialGeometry.Analysis.Elliptic.Operator.SmoothDenseLp
/-!
# Actual scalar L2 values of the zero-form completion

The zero-form Hilbert completion is identified isometrically with the existing
measured scalar L2 space for actual Riemannian volume. On smooth forms the map
is the genuine almost-everywhere class of the scalar function. Surjectivity
uses the pinned density theorem for actual smooth scalar functions; its
boundaryless-model hypothesis is retained. No vector-bundle measurable L2
identification in higher degrees is asserted here.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge
open DifferentialForm Analysis.Laplacian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Rebundle actual smooth zero-forms as the pinned scalar smooth core. -/
def zeroFormSmoothScalarEquiv (g : SmoothRiemannianMetric I M) :
    DifferentialForm I M 0 ≃ₗ[ℝ] SmoothScalar g :=
  zeroFormLinearEquiv.trans
    { toFun f := ⟨f, f.contMDiff⟩
      invFun f := f.toContMDiffMap
      left_inv f := by ext x; rfl
      right_inv f := by apply SmoothScalar.ext; rfl
      map_add' f h := by apply SmoothScalar.ext; rfl
      map_smul' c f := by apply SmoothScalar.ext; rfl }

variable [T2Space M] [CompactSpace M]
/-- Actual smooth zero-forms mapped to their measured scalar L2 classes. -/
def zeroFormLpLinear (g : SmoothRiemannianMetric I M) :
    DifferentialForm I M 0 →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (smoothToLpLin g).comp (zeroFormSmoothScalarEquiv g).toLinearMap

/-- The measured scalar norm agrees exactly with the normalized zero-form L2 norm. -/
theorem zeroFormLpLinear_norm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 0) : ‖zeroFormLpLinear g α‖ = ‖toFormL2 g 0 α‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖smoothToLpLin g (zeroFormSmoothScalarEquiv g α)‖^2 = _
  rw [SmoothScalar.norm_smoothToLp_sq, toFormL2_norm_sq, l2Pairing_apply]
  simp only [normalizedMetric_inner_zero]
  rfl

/-- The actual measured scalar value map on the zero-form completion. -/
def zeroFormL2ToLp (g : SmoothRiemannianMetric I M) :
    FormL2 g 0 →ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (zeroFormLpLinear g).extendOfIsometry (toFormL2_denseRange g 0) (zeroFormLpLinear_norm g)

/-- The extended map agrees with the actual scalar L2 class on the smooth core. -/
theorem zeroFormL2ToLp_smooth (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 0) :
    zeroFormL2ToLp g (toFormL2 g 0 α) = zeroFormLpLinear g α := by
  unfold zeroFormL2ToLp
  apply LinearMap.extendOfIsometry_eq

/-- Every measured scalar L2 class is represented in the actual zero-form completion. -/
theorem zeroFormL2ToLp_surjective [I.Boundaryless] (g : SmoothRiemannianMetric I M) :
    Function.Surjective (zeroFormL2ToLp g) := by
  have hd : DenseRange (zeroFormL2ToLp g) := by
    apply (denseRange_smoothToLp g).mono
    rintro _ ⟨f, rfl⟩
    refine ⟨toFormL2 g 0 ((zeroFormSmoothScalarEquiv g).symm f), ?_⟩
    rw [zeroFormL2ToLp_smooth]
    change smoothToLpLin g (zeroFormSmoothScalarEquiv g ((zeroFormSmoothScalarEquiv g).symm f)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  apply Set.range_eq_univ.mp
  rw [← (zeroFormL2ToLp g).isometry.isClosedEmbedding.isClosed_range.closure_eq]
  exact hd.closure_eq

/-- Isometric identification with the existing measured scalar L2 space. -/
def zeroFormL2LpEquiv [I.Boundaryless] (g : SmoothRiemannianMetric I M) :
    FormL2 g 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  LinearIsometryEquiv.ofSurjective (zeroFormL2ToLp g) (zeroFormL2ToLp_surjective g)
/-- Smooth zero-forms have their actual scalar function as almost-everywhere representative. -/
theorem zeroFormL2ToLp_smooth_ae (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 0) :
    (zeroFormL2ToLp g (toFormL2 g 0 α) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (zeroFormLinearEquiv α : M → ℝ) := by
  rw [zeroFormL2ToLp_smooth]
  exact MemLp.coeFn_toLp (zeroFormSmoothScalarEquiv g α).memLp_two

end DifferentialGeometry.Geometry.Hodge
