/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTorsionForms
/-!
# Exact fluctuation cancellation in the projected exterior derivative

Actual coefficient differentiation and Riemannian integration by parts express
Pi_2 d alpha through the frame divergences and actual torsion forms. If alpha
has zero coefficient means, the constant torsion projection contributes zero,
leaving only the torsion fluctuation. Combined with the separately proved
fluctuation trace formula, every coefficient in this source is linear in the
fluctuation. The norm estimate is a subsequent Cauchy--Schwarz consumer; this
module claims the exact geometric identities, not an assumed projection formula.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

include hframe horth in
/-- Actual one-form differentiation in the metric coframe, with its actual torsion forms. -/
theorem exteriorDerivative_one_coefficient_eq_frameTorsion
    (α : DifferentialForm I M 1) (i j : ι) :
    formCoefficient X (exteriorDerivative α) ![i, j] =
      directionalDerivative (X i) (oneFormCoefficient g X α j) -
        directionalDerivative (X j) (oneFormCoefficient g X α i) +
          ∑ a, formCoefficient X (frameTorsionForm g X a) ![i, j] *
            oneFormCoefficient g X α a := by
  ext x
  have hv : (fun z => X (![i, j] z) x) = ![X i x, X j x] := by
    ext z; fin_cases z <;> rfl
  change exteriorDerivative α x (fun z => X (![i, j] z) x) = _
  rw [hv, exteriorDerivative_one_apply_frame g X α,
    oneForm_apply_eq_sum_coefficients g X hframe horth]
  have heval : ((∑ a, formCoefficient X (frameTorsionForm g X a) ![i, j] *
      oneFormCoefficient g X α a) : C^∞⟮I, M; ℝ⟯) x =
      ∑ a, formCoefficient X (frameTorsionForm g X a) ![i, j] x *
        oneFormCoefficient g X α a x := by
    exact map_sum (ContMDiffMap.evalRingHom x) _ _
  change _ = directionalDerivative (X i) (oneFormCoefficient g X α j) x -
    directionalDerivative (X j) (oneFormCoefficient g X α i) x + _
  rw [heval]
  simp only [frameTorsionForm_apply g X horth, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

variable [CompactSpace M]
private theorem integral_derivative
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    integralSmooth g (directionalDerivative Z f) = -integralSmooth g (divergence g Z * f) := by
  have h := integralSmooth_derivative_mul g Z f 1
  have hz : directionalDerivative Z (1 : C^∞⟮I, M; ℝ⟯) = 0 := by
    ext x
    change mfderiv I 𝓘(ℝ) (fun _ : M => (1 : ℝ)) x (Z x) = 0
    rw [mfderiv_const]
    rfl
  simpa only [mul_one, one_mul, hz, mul_zero, map_zero, neg_zero, zero_sub, mul_comm] using h

/-- Coefficients of the actual mean exterior derivative are exact divergence/torsion integrals. -/
theorem formCoefficient_frameMeanProjection_exteriorDerivative
    (α : DifferentialForm I M 1) (i j : ι) (x : M) :
    formCoefficient X (frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (exteriorDerivative α))) ![i, j] x =
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * integralSmooth g
        (-divergence g (X i) * oneFormCoefficient g X α j +
          divergence g (X j) * oneFormCoefficient g X α i +
            ∑ a, formCoefficient X (frameTorsionForm g X a) ![i, j] *
              oneFormCoefficient g X α a) := by
  rw [formCoefficient_frameMeanProjection_smooth,
    exteriorDerivative_one_coefficient_eq_frameTorsion g X hframe horth,
    map_add, map_sub, integral_derivative, integral_derivative]
  rw [map_add, map_add]
  have hn : integralSmooth g (-divergence g (X i) * oneFormCoefficient g X α j) =
      -integralSmooth g (divergence g (X i) * oneFormCoefficient g X α j) := by
    rw [neg_mul, map_neg]
  rw [hn]
  ring

/-- Mean-zero corrections eliminate the constant torsion part of the projected derivative. -/
theorem formCoefficient_frameMeanProjection_exteriorDerivative_of_meanZero
    (α : smoothMeanZeroFrameForms g X hframe horth 1) (i j : ι) (x : M) :
    formCoefficient X (frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (exteriorDerivative α.val))) ![i, j] x =
      ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ * integralSmooth g
        (-divergence g (X i) * oneFormCoefficient g X α.val j +
          divergence g (X j) * oneFormCoefficient g X α.val i +
            ∑ a, formCoefficient X
              (frameMeanComplement g X hframe horth 2 (frameTorsionForm g X a)) ![i, j] *
              oneFormCoefficient g X α.val a) := by
  have hmean (a : ι) : integralSmooth g (oneFormCoefficient g X α.val a) = 0 := by
    have hc : oneFormCoefficient g X α.val a = formCoefficient X α.val (fun _ => a) := by
      ext y
      simp only [oneFormCoefficient_apply, formCoefficient_apply]
    rw [hc]
    exact (mem_smoothMeanZeroFrameForms_iff g X hframe horth α.val).mp α.property _
  have hzero (a : ι) : integralSmooth g
      (formCoefficient X (frameMeanProjection g X hframe horth 2
        (toFormL2 g 2 (frameTorsionForm g X a))) ![i, j] * oneFormCoefficient g X α.val a) = 0 := by
    let c := formCoefficient X (frameMeanProjection g X hframe horth 2
      (toFormL2 g 2 (frameTorsionForm g X a))) ![i, j] x
    have hc : formCoefficient X (frameMeanProjection g X hframe horth 2
        (toFormL2 g 2 (frameTorsionForm g X a))) ![i, j] = ContMDiffMap.const c := by
      ext y
      exact formCoefficient_frameMeanProjection_const g X hframe horth _ _ y x
    rw [hc]
    change integralSmooth g (c • oneFormCoefficient g X α.val a) = 0
    rw [map_smul, hmean, smul_zero]
  have he (a : ι) : integralSmooth g
      (formCoefficient X (frameMeanComplement g X hframe horth 2
        (frameTorsionForm g X a)) ![i, j] * oneFormCoefficient g X α.val a) =
      integralSmooth g
        (formCoefficient X (frameTorsionForm g X a) ![i, j] * oneFormCoefficient g X α.val a) := by
    have hc : formCoefficient X (frameMeanComplement g X hframe horth 2
        (frameTorsionForm g X a)) ![i, j] =
        formCoefficient X (frameTorsionForm g X a) ![i, j] -
          formCoefficient X (frameMeanProjection g X hframe horth 2
            (toFormL2 g 2 (frameTorsionForm g X a))) ![i, j] := by
      change formCoefficientLinear X 2 ![i, j]
        (frameTorsionForm g X a - frameMeanProjection g X hframe horth 2
          (toFormL2 g 2 (frameTorsionForm g X a))) = _
      exact map_sub _ _ _
    rw [hc, sub_mul, map_sub, hzero, sub_zero]
  rw [formCoefficient_frameMeanProjection_exteriorDerivative]
  simp only [map_add, _root_.map_sum, he]

end DifferentialGeometry.Geometry.Hodge.Frame
