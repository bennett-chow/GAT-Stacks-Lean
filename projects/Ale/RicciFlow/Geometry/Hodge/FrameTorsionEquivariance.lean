/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorNaturality
import RicciFlow.Geometry.Hodge.FrameCorrectionEquivariance
import RicciFlow.Geometry.Hodge.FrameTorsionProjection

/-! # Actual torsion, its mean and its fluctuation respect the frame action

The derivative of a genuine metric isometry acts on the original smooth frame
by constant coefficients. Exterior differentiation of its actual coframe and
true scalar Hilbert projection then give all-slot equivariance of actual
torsion and its mean and complement. No smallness or variational assumptions
are needed for these exact laws.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (Φ : M ≃ₘ⟮I, I⟯ M)
  (hmetric : ∀ x v w,
    g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
  (A : ι → ι → ℝ)
  (hAX : ∀ i x, mfderiv I I Φ x (X i x) = ∑ j, A i j • X j (Φ x))

omit [CompactSpace M] [FiniteDimensional ℝ E] [T2Space M] [DecidableEq ι] in
include hmetric hAX in
private theorem exists_rotated_coframe :
    ∃ Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∀ i x, Y i x = ∑ j, A i j • X j x) ∧
      (∀ i x, mfderiv I I Φ x (X i x) = Y i (Φ x)) ∧
      (∀ i, frameTorsionForm g Y i = ∑ j, A i j • frameTorsionForm g X j) ∧
      ∀ i, pullback Φ Φ.contMDiff (frameTorsionForm g Y i) = frameTorsionForm g X i := by
  let Y (i : ι) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ∑ j, A i j • X j
  have hY (i : ι) (y : M) : Y i y = ∑ j, A i j • X j y := by
    change (ContMDiffSection.coeAddHom I E ∞ (TangentSpace I) (∑ j, A i j • X j)) y = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hXY (i : ι) (y : M) : mfderiv I I Φ y (X i y) = Y i (Φ y) := by rw [hY, hAX]
  have hrot (i : ι) : frameTorsionForm g Y i = ∑ j, A i j • frameTorsionForm g X j := by
    unfold frameTorsionForm
    rw [coefficientRepresenter_one_change_fields g X Y A hY]
    change exteriorDerivativeLinearMap 1 (∑ j, A i j • coefficientRepresenter g X 1
      (fun _ => j)) = _
    simp only [map_sum, map_smul]
    rfl
  have hp (i : ι) : pullback Φ Φ.contMDiff (frameTorsionForm g Y i) = frameTorsionForm g X i := by
    unfold frameTorsionForm
    rw [exteriorDerivative_pullback, coefficientRepresenter_one_pullback g X Y Φ hmetric hXY]
  exact ⟨Y, hY, hXY, hrot, hp⟩

include hmetric hAX in
/-- The genuine tensor mean of the coframe exterior derivative has actual
equivariance in both input slots and the output under the constant frame action. -/
theorem mfderiv_torsionMeanProjection_eq (x : M) (v w : TangentSpace I x) :
    mfderiv I I Φ x
        (frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x v w) =
      frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) (Φ x)
        (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  obtain ⟨Y, hY, hXY, hrot, hp⟩ := exists_rotated_coframe g X Φ hmetric A hAX
  have hYframe := isLocalFrameOn_of_mfderiv_eq X Y hframe Φ hXY
  have hYorth := orthonormalFrame_of_mfderiv_isometry g g X Y horth Φ Φ.surjective hmetric hXY
  have hm : frameTensorMeanProjection g Y hYframe hYorth (frameTorsionForm g Y) =
      frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) := by
    rw [funext hrot]
    exact frameTensorMeanProjection_change_frame g X hframe horth Y hYframe hYorth A hY _
  have h := mfderiv_frameTensorMeanProjection_pullback g X hframe horth Y hYframe hYorth
    Φ hmetric hXY (frameTorsionForm g Y) x v w
  simpa only [hp, hm] using h

variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
  (hD : ∀ i x, D (X i) x = 0)

omit [CompactSpace M] in
include hframe horth hmetric hAX hD in
/-- A parallel frame with constant derivative action makes the actual
connection torsion equivariant; connection invariance is not an input. -/
theorem mfderiv_torsion_eq_of_constant_frame_action (x : M) (v w : TangentSpace I x) :
    mfderiv I I Φ x (D.torsion x v w) =
      D.torsion (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  obtain ⟨Y, hY, hXY, hrot, hp⟩ := exists_rotated_coframe g X Φ hmetric A hAX
  have hYframe := isLocalFrameOn_of_mfderiv_eq X Y hframe Φ hXY
  have hYorth := orthonormalFrame_of_mfderiv_isometry g g X Y horth Φ Φ.surjective hmetric hXY
  have ht : frameTensor Y (frameTorsionForm g Y) = frameTensor X (frameTorsionForm g X) := by
    rw [funext hrot]
    exact frameTensor_change_frame g X Y horth hYframe hYorth A hY _
  have h := mfderiv_frameTensor_pullback X Y Φ Φ.contMDiff hXY (frameTorsionForm g Y) x v w
  simpa only [hp, ht, frameTensor_torsionForm g D X hframe horth hD] using h

include hmetric hAX hD in
/-- The actual torsion minus its genuine tensor mean has the same all-slot
equivariance, with no substitute for the actual Hilbert projection. -/
theorem mfderiv_torsionMeanComplement_eq (x : M) (v w : TangentSpace I x) :
    mfderiv I I Φ x ((D.torsion x -
        frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) x) v w) =
      (D.torsion (Φ x) -
        frameTensorMeanProjection g X hframe horth (frameTorsionForm g X) (Φ x))
        (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  simp only [_root_.sub_apply, map_sub]
  rw [mfderiv_torsion_eq_of_constant_frame_action g X hframe horth Φ hmetric A hAX D hD,
    mfderiv_torsionMeanProjection_eq g X hframe horth Φ hmetric A hAX]

end DifferentialGeometry.Geometry.Hodge.Frame
