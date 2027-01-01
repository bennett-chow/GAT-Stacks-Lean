/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameEndomorphismNorm

/-! # Actual synthesis is unchanged by an orthonormal change of output frame

The fields and scalar components use the same constant coefficients. Actual
orthonormality supplies the inverse output transport; no matrix action or
tensor transformation is assumed independently of these geometric data.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [FiniteDimensional ℝ E] [T2Space M] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem sum_form_apply {k : ℕ} (α : ι → DifferentialForm I M k) (c : ι → ℝ)
    (x : M) (v : Fin k → TangentSpace I x) :
    (∑ i, c i • α i) x v = ∑ i, c i * α i x v := by
  let ev : DifferentialForm I M k →ₗ[ℝ] ℝ :=
    { toFun a := a x v
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change ev (∑ i, c i • α i) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (Y : κ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hXorth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
  (A : κ → ι → ℝ) (hY : ∀ i x, Y i x = ∑ j, A i j • X j x)

omit [FiniteDimensional ℝ E] [T2Space M] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
include hY in
/-- The actual metric coframe has the same constant output-coordinate change. -/
theorem coefficientRepresenter_one_change_fields (a : κ) :
    coefficientRepresenter g Y 1 (fun _ => a) =
      ∑ j, A a j • coefficientRepresenter g X 1 (fun _ => j) := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [sum_form_apply]
  simp only [coefficientRepresenter_apply, Matrix.det_fin_one]
  rw [hY, map_sum]
  simp only [sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, Matrix.of_apply]

include hXorth hYframe hYorth hY in
/-- Actual synthesis of a tangent endomorphism is unchanged when both its
orthonormal output fields and scalar one-form components are rotated together. -/
theorem frameEndomorphism_change_frame (α : ι → DifferentialForm I M 1) :
    frameEndomorphism Y (fun i => ∑ j, A i j • α j) = frameEndomorphism X α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  have he (i : κ) :
      g.inner x (frameEndomorphism Y (fun i => ∑ j, A i j • α j) x v) (Y i x) =
        g.inner x (frameEndomorphism X α x v) (Y i x) := by
    rw [frameEndomorphism_inner g Y hYorth, toCotangent_apply, sum_form_apply, hY, map_sum]
    simp only [map_smul, frameEndomorphism_inner g X hXorth, toCotangent_apply, smul_eq_mul]
  calc
    _ = ∑ i, g.inner x (frameEndomorphism Y (fun i => ∑ j, A i j • α j) x v) (Y i x) •
        Y i x := (sum_inner_smul_eq g Y hYframe hYorth x _).symm
    _ = ∑ i, g.inner x (frameEndomorphism X α x v) (Y i x) • Y i x := by simp only [he]
    _ = _ := sum_inner_smul_eq g Y hYframe hYorth x _

include hXorth hYframe hYorth hY in
/-- The same simultaneous change preserves the actual synthesized type (1,2)
tensor on arbitrary tangent arguments. -/
theorem frameTensor_change_frame (α : ι → DifferentialForm I M 2) :
    frameTensor Y (fun i => ∑ j, A i j • α j) = frameTensor X α := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have he (i : κ) :
      g.inner x (frameTensor Y (fun i => ∑ j, A i j • α j) x v w) (Y i x) =
        g.inner x (frameTensor X α x v w) (Y i x) := by
    rw [frameTensor_inner g Y hYorth, sum_form_apply, hY, map_sum]
    simp only [map_smul, frameTensor_inner g X hXorth, smul_eq_mul]
  calc
    _ = ∑ i, g.inner x (frameTensor Y (fun i => ∑ j, A i j • α j) x v w) (Y i x) •
        Y i x := (sum_inner_smul_eq g Y hYframe hYorth x _).symm
    _ = ∑ i, g.inner x (frameTensor X α x v w) (Y i x) • Y i x := by simp only [he]
    _ = _ := sum_inner_smul_eq g Y hYframe hYorth x _

end DifferentialGeometry.Geometry.Hodge.Frame
