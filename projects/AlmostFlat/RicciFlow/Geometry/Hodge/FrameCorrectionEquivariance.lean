/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCorrectionPullback
import RicciFlow.Geometry.Hodge.FrameSynthesisChange
import RicciFlow.Geometry.Manifold.FrameImage

/-! # Equivariance of the actual synthesized coframe correction

A genuine smooth metric isometry carrying an orthonormal frame into a constant
rotation preserves the actual tangent endomorphism synthesized from the unique
smooth coframe correction. Rotation of the scalar correctors is proved by
linearity of the actual variational equation; isometric pullback and the actual
small-torsion uniqueness theorem identify them. No action on a hypothetical
corrector or supplied commutation law is used.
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
  (X Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hXframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (hXorth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
  (Φ : M ≃ₘ⟮I, I⟯ M)
  (hmetric : ∀ x v w,
    g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
  (hXY : ∀ i x, mfderiv I I Φ x (X i x) = Y i (Φ x))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless]
  [Fintype ι] [DecidableEq ι] in
include hmetric hXY in
/-- The actual metric coframes of derivative-related fields are related by
genuine scalar pullback under the metric isometry. -/
theorem coefficientRepresenter_one_pullback (i : ι) :
    pullback Φ Φ.contMDiff (coefficientRepresenter g Y 1 (fun _ => i)) =
      coefficientRepresenter g X 1 (fun _ => i) := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    coefficientRepresenter_apply, Matrix.det_fin_one, Matrix.of_apply, Function.comp_apply]
  rw [← hXY, hmetric]

include hmetric in
/-- A smooth metric isometry whose derivative changes the full orthonormal
frame by constant coefficients commutes with the genuine synthesized coframe
correction. The explicit analytic bounds are precisely those of the proved
smooth uniqueness theorem. -/
theorem mfderiv_coframeCorrection_eq [NeZero (Module.finrank ℝ E)]
    (A : ι → ι → ℝ)
    (hAX : ∀ i x, mfderiv I I Φ x (X i x) = ∑ j, A i j • X j (Φ x))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)
    (P b : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ f : C^∞⟮I, M; ℝ⟯, integralSmooth g (f^2) ≤
      P * l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
        (exteriorDerivative (zeroFormLinearEquiv.symm f)) + b * (integralSmooth g f)^2)
    (hsmall : 9 * (3 * (Fintype.card ι : ℝ)^4 +
      (Fintype.card ι : ℝ)^6) * t^2 * P ≤ 1 / 2)
    (hprojection : 36 * (5 * (Fintype.card ι : ℝ)^5 +
      (Fintype.card ι : ℝ)^6) * t^2 * (8 * (P + 1)) ≤ 1 / 2)
    (α : ι → smoothMeanZeroFrameForms g X hXframe hXorth 1)
    (hα : ∀ i (β : smoothMeanZeroFrameForms g X hXframe hXorth 1),
      frameProjectedPairing g X hXframe hXorth 0
        (coefficientRepresenter g X 1 (fun _ => i) + (α i).val) β.val = 0)
    (x : M) (v : TangentSpace I x) :
    mfderiv I I Φ x (frameEndomorphism X (fun i => (α i).val) x v) =
      frameEndomorphism X (fun i => (α i).val) (Φ x) (mfderiv I I Φ x v) := by
  let Y (i : ι) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ∑ j, A i j • X j
  have hY (i : ι) (y : M) : Y i y = ∑ j, A i j • X j y := by
    change (ContMDiffSection.coeAddHom I E ∞ (TangentSpace I) (∑ j, A i j • X j)) y = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hXY (i : ι) (y : M) : mfderiv I I Φ y (X i y) = Y i (Φ y) := by
    rw [hY, hAX]
  have hYframe := isLocalFrameOn_of_mfderiv_eq X Y hXframe Φ hXY
  have hYorth := orthonormalFrame_of_mfderiv_isometry g g X Y hXorth Φ Φ.surjective hmetric hXY
  let a (i : ι) : DifferentialForm I M 1 := ∑ j, A i j • (α j).val
  have hm (i : ι) : a i ∈ smoothMeanZeroFrameForms g Y hYframe hYorth 1 := by
    apply (mem_smoothMeanZeroFrameForms_change_frame g X Y hXframe hXorth hYframe hYorth
      A hY (a i)).mp
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (α j).property
  have ha (i : ι) (β : smoothMeanZeroFrameForms g Y hYframe hYorth 1) :
      frameProjectedPairing g Y hYframe hYorth 0
        (coefficientRepresenter g Y 1 (fun _ => i) + a i) β.val = 0 := by
    have hmβ := (mem_smoothMeanZeroFrameForms_change_frame g X Y hXframe hXorth
      hYframe hYorth A hY β.val).mpr β.property
    rw [← frameProjectedPairing_change_frame g X hXframe hXorth Y hYframe hYorth A hY,
      coefficientRepresenter_one_change_fields g X Y A hY]
    change frameProjectedPairing g X hXframe hXorth 0
      ((∑ j, A i j • coefficientRepresenter g X 1 (fun _ => j)) +
        ∑ j, A i j • (α j).val) β.val = 0
    rw [← Finset.sum_add_distrib]
    simp only [← smul_add, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    exact Finset.sum_eq_zero (fun j _ => by rw [hα j ⟨β.val, hmβ⟩, mul_zero])
  have hp (i : ι) : pullback Φ Φ.contMDiff (a i) = (α i).val := by
    apply pullback_smooth_projectedCorrection_eq g X Y hXframe hXorth hYframe hYorth
      Φ hmetric hXY D hD ht hT P b hP0 hP (k := 0)
      (by norm_num; exact hsmall) (by norm_num; exact hprojection)
      (coefficientRepresenter g Y 1 (fun _ => i)) ⟨a i, hm i⟩ (ha i) (α i)
    intro β
    rw [coefficientRepresenter_one_pullback g X Y Φ hmetric hXY]
    exact hα i β
  calc
    _ = mfderiv I I Φ x (frameEndomorphism X (fun i => pullback Φ Φ.contMDiff (a i)) x v) :=
      by simp only [hp]
    _ = frameEndomorphism Y a (Φ x) (mfderiv I I Φ x v) :=
      mfderiv_frameEndomorphism_pullback X Y Φ Φ.contMDiff hXY a x v
    _ = _ := by
      rw [show frameEndomorphism Y a = frameEndomorphism X (fun i => (α i).val) from
        frameEndomorphism_change_frame g X Y hXorth hYframe hYorth A hY _]

end DifferentialGeometry.Geometry.Hodge.Frame
