/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionCoefficients
import RicciFlow.Geometry.Connection.Bilinear
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic

/-! # The actual tensor synthesized from scalar mean projections

Scalar two-form components in a smooth output frame reconstruct an actual
smooth tangent-valued bilinear tensor. Applying the genuine scalar Hilbert
projection to each component therefore produces an actual tensor, with exact
component extraction and coefficient averaging.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Fintype ι]

private def curryTwo {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V [×2]→L[ℝ] W) : V →L[ℝ] V →L[ℝ] W :=
  (continuousMultilinearCurryFin1 ℝ V W).toContinuousLinearEquiv.toContinuousLinearMap.comp
    A.curryLeft

private theorem curryTwo_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V [×2]→L[ℝ] W) (v w : V) : curryTwo A v w = A ![v, w] := by
  change A (Fin.cons v (Fin.snoc 0 w)) = A ![v, w]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Synthesis of the actual tangent-valued alternating bilinear tensor from
its scalar two-form components in the supplied smooth output fields. -/
def frameTensor (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : ι → DifferentialForm I M 2) :
    Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯ := by
  refine ⟨fun x => ∑ k, curryTwo ((α k x).smulRight (X k x)).toContinuousMultilinearMap, ?_⟩
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply
  intro Z
  have hs (k : ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => α k x ![Y x, Z x]) := by
    convert contMDiff_apply_smooth_fields (α k) ![Y, Z] using 1
    funext x
    congr 1
    ext i
    fin_cases i <;> rfl
  have h := ContMDiff.sum_section (fun k (_ : k ∈ Finset.univ) =>
    (hs k).smul_section (X k).contMDiff)
  simpa only [sum_apply, curryTwo_apply, ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    ContinuousAlternatingMap.smulRight_apply, Pi.smul_apply, Pi.smul_apply'] using h

theorem frameTensor_apply
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : ι → DifferentialForm I M 2) (x : M) (v w : TangentSpace I x) :
    frameTensor X α x v w = ∑ k, α k x ![v, w] • X k x := by
  change (∑ k, curryTwo ((α k x).smulRight (X k x)).toContinuousMultilinearMap) v w = _
  simp only [sum_apply, curryTwo_apply,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    ContinuousAlternatingMap.smulRight_apply]

/-- Orthonormal output extraction recovers exactly the original scalar form.
No tangent-frame spanning assumption is needed for this identity. -/
theorem frameTensor_inner [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) (x : M) (v w : TangentSpace I x) (k : ι) :
    g.inner x (frameTensor X α x v w) (X k x) = α k x ![v, w] := by
  rw [frameTensor_apply, map_sum]
  simp only [sum_apply, map_smul, _root_.smul_apply, horth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

/-- The output components are determined by the actual synthesized tensor. -/
theorem frameTensor_injective [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0) :
    Function.Injective (frameTensor X) := by
  intro α β h
  funext k
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  have he := congrArg (fun T => g.inner x (T x (v 0) (v 1)) (X k x)) h
  rw [frameTensor_inner g X horth, frameTensor_inner g X horth] at he
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simpa only [hv] using he

variable [CompactSpace M] [DecidableEq ι]

/-- The actual tensor obtained by applying the genuine scalar Hilbert
mean projection to each output component. -/
def frameTensorMeanProjection (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) :
    Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯ :=
  frameTensor X (fun k => frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k)))

/-- Projecting the actual scalar components a second time leaves the tensor
unchanged, by idempotence of the genuine Hilbert projection. -/
theorem frameTensorMeanProjection_idempotent (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) :
    frameTensorMeanProjection g X hframe horth
      (fun k => frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (α k))) =
      frameTensorMeanProjection g X hframe horth α := by
  unfold frameTensorMeanProjection
  congr 1
  funext k
  apply toFormL2_injective g 2
  simp only [toFormL2_frameMeanProjection]
  exact Submodule.starProjection_eq_self_iff.mpr
    ((constantFrameFormsL2 g X hframe horth 2).starProjection_apply_mem _)

/-- Every tensor coefficient is the actual Riemannian mean of the original
ordered scalar component. -/
theorem frameTensorMeanProjection_coefficient (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 2) (x : M) (i j k : ι) :
    g.inner x (frameTensorMeanProjection g X hframe horth α x (X i x) (X j x)) (X k x) =
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
        integralSmooth g (formCoefficient X (α k) ![i, j]) := by
  rw [frameTensorMeanProjection, frameTensor_inner g X horth]
  have heq : (fun a : Fin 2 => X (![i, j] a) x) = ![X i x, X j x] := by
    ext a
    fin_cases a <;> rfl
  simpa only [formCoefficient_apply, heq] using
    formCoefficient_frameMeanProjection_smooth g X hframe horth (α k) ![i, j] x

/-- The synthesized mean tensor is genuinely parallel for the induced
type (1,2) connection when the output/tangent frame is parallel. -/
theorem bilinear_frameTensorMeanProjection_eq_zero (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0)
    (α : ι → DifferentialForm I M 2) (x : M) :
    D.bilinear (frameTensorMeanProjection g X hframe horth α) x = 0 := by
  apply D.bilinear_eq_zero_of_constant_frame_coefficients X hframe hD _
    (fun i j k => ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
      integralSmooth g (formCoefficient X (α k) ![i, j])) _ x
  intro y i j
  rw [frameTensorMeanProjection, frameTensor_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have heq : (fun a : Fin 2 => X (![i, j] a) y) = ![X i y, X j y] := by
    ext a
    fin_cases a <;> rfl
  simpa only [formCoefficient_apply, heq] using
    formCoefficient_frameMeanProjection_smooth g X hframe horth (α k) ![i, j] y

end DifferentialGeometry.Geometry.Hodge.Frame
