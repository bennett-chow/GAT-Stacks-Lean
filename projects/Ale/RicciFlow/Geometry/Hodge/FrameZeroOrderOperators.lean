/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoframeOperators
import RicciFlow.Geometry.Hodge.ScalarMultiplyL2
/-!
# Bounded zeroth-order ordinary-versus-parallel form operators

The actual exterior derivatives and codifferentials of the fixed metric coframes
supply the smooth coefficients of the ordinary-versus-parallel operator errors.
Their reciprocal-factorial coefficient sums extend continuously to the actual
geometric L2 completions and agree with the original smooth operators there.
These are fixed-geometry bounds, not collapse-uniform estimates. The alternating
map norm and the normalized form metric are kept distinct throughout.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M]

/-- The smooth zeroth-order exterior error, using actual coframe derivatives. -/
def coframeExteriorError [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M (k + 1) :=
  (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    (scalarMultiplyLinear (exteriorDerivative (coefficientRepresenter g X k v))).comp
      (formCoefficientLinear X k v)

/-- The smooth zeroth-order codifferential error, using actual coframe codifferentials. -/
def coframeCodifferentialError (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    DifferentialForm I M (k + 1) →ₗ[ℝ] DifferentialForm I M k :=
  ((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
    (scalarMultiplyLinear (codifferential g (coefficientRepresenter g X (k + 1) v))).comp
      (formCoefficientLinear X (k + 1) v)

variable [CompactSpace M]
private def rawCoefficientL2 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (k : ℕ) (v : Fin k → ι) : FormL2 g k →L[ℝ] FormL2 g 0 :=
  Real.sqrt (k.factorial : ℝ) •
    (PiLp.proj 2 (fun _ : Fin k → ι => FormL2 g 0) v).comp
      (coefficientL2Isometry g X hframe horth k).toContinuousLinearMap

private theorem rawCoefficientL2_smooth (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) :
    rawCoefficientL2 g X hframe horth k v (toFormL2 g k α) =
      toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v)) := by
  change Real.sqrt (k.factorial : ℝ) •
    coefficientL2Isometry g X hframe horth k (toFormL2 g k α) v = _
  rw [coefficientL2Isometry_apply_smooth]
  change Real.sqrt (k.factorial : ℝ) • ((Real.sqrt (k.factorial : ℝ))⁻¹ •
    toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v))) = _
  rw [smul_smul, mul_inv_cancel₀, one_smul]
  exact ne_of_gt (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos k)))

/-- The actual coframe exterior error extends continuously to geometric L2. -/
def coframeExteriorErrorL2 [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    FormL2 g k →L[ℝ] FormL2 g (k + 1) :=
  (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    (scalarMultiplyL2 g (exteriorDerivative (coefficientRepresenter g X k v))).comp
      (rawCoefficientL2 g X hframe horth k v)

/-- The actual coframe codifferential error extends continuously to geometric L2. -/
def coframeCodifferentialErrorL2 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) (k : ℕ) :
    FormL2 g (k + 1) →L[ℝ] FormL2 g k :=
  ((k + 1).factorial : ℝ)⁻¹ • ∑ v : Fin (k + 1) → ι,
    (scalarMultiplyL2 g (codifferential g (coefficientRepresenter g X (k + 1) v))).comp
      (rawCoefficientL2 g X hframe horth (k + 1) v)

/-- The completed exterior error preserves its actual smooth value. -/
theorem coframeExteriorErrorL2_smooth [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    coframeExteriorErrorL2 g X hframe horth k (toFormL2 g k α) =
      toFormL2 g (k + 1) (coframeExteriorError g X k α) := by
  simp only [coframeExteriorErrorL2, coframeExteriorError, _root_.smul_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply, LinearMap.comp_apply,
    rawCoefficientL2_smooth, scalarMultiplyL2_smooth, map_smul, _root_.map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

theorem coframeCodifferentialErrorL2_smooth
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) :
    coframeCodifferentialErrorL2 g X hframe horth k (toFormL2 g (k + 1) α) =
      toFormL2 g k (coframeCodifferentialError g X k α) := by
  simp only [coframeCodifferentialErrorL2, coframeCodifferentialError, _root_.smul_apply,
    _root_.sum_apply, ContinuousLinearMap.comp_apply, LinearMap.comp_apply,
    rawCoefficientL2_smooth, scalarMultiplyL2_smooth, map_smul, _root_.map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply]
  rfl
end DifferentialGeometry.Geometry.Hodge.Frame
