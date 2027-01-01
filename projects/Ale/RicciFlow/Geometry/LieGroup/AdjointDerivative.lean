/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointAction
import RicciFlow.Geometry.LieGroup.OneParameterSmooth
import RicciFlow.Analysis.Calculus.VectorField.PullbackDerivative
import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartLieBracket

/-! # Infinitesimal adjoint action

Right translation transports an invariant vector field by the actual adjoint
map. In identity-centered coordinates, differentiating this transport equation
identifies the derivative with the canonical tangent Lie bracket.
-/

noncomputable section
open Bundle Manifold Filter Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

private def rightTranslationInChart (v : GroupLieAlgebra I G) (t : ℝ) (z : E) : E :=
  extChartAt I (1 : G) ((extChartAt I (1 : G)).symm z * oneParameterCurve v t)

private theorem contDiffAt_rightTranslationInChart (v : GroupLieAlgebra I G) :
    ContDiffAt ℝ 2 (Function.uncurry (rightTranslationInChart v))
      (0, extChartAt I (1 : G) 1) := by
  have hs : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I (1 : G)).symm
      (extChartAt I (1 : G) 1) :=
    (contMDiffWithinAt_extChartAt_symm_target_self (1 : G)).contMDiffAt
      (extChartAt_target_mem_nhds _)
  have hp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
      (fun p : ℝ × E => (extChartAt I (1 : G)).symm p.2 * oneParameterCurve v p.1)
      (0, extChartAt I (1 : G) 1) :=
    (hs.comp (0, extChartAt I (1 : G) 1) contMDiffAt_snd).mul
      ((contMDiff_oneParameterCurve v).contMDiffAt.comp
        (0, extChartAt I (1 : G) 1) contMDiffAt_fst)
  have hbase : (extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1) *
      oneParameterCurve v 0 = 1 := by simp only [extChartAt_to_inv, oneParameterCurve_zero, one_mul]
  have hc := (contMDiffAt_extChartAt (I := I) (x := (1 : G)) (n := ∞)).comp_of_eq
    hp hbase
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hc
  exact hc.contDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)

omit [FiniteDimensional ℝ E] in
private theorem rightTranslationInChart_zero (v : GroupLieAlgebra I G) :
    rightTranslationInChart v 0 =ᶠ[𝓝 (extChartAt I (1 : G) 1)] id := by
  filter_upwards [extChartAt_target_mem_nhds (I := I) (1 : G)] with z hz
  simp only [rightTranslationInChart, oneParameterCurve_zero, mul_one, id_eq]
  exact (extChartAt I (1 : G)).right_inv hz

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_rightTranslationInChart (v : GroupLieAlgebra I G) :
    ∀ᶠ z in 𝓝 (extChartAt I (1 : G) 1),
      HasDerivAt (fun t => rightTranslationInChart v t z)
        ((chartESectionRepr (I := I) (1 : G) (mulInvariantVectorField v) ∘
          (extChartAt I (1 : G)).symm) z) 0 := by
  filter_upwards [extChartAt_target_mem_nhds (I := I) (1 : G)] with z hz
  have hsrc : (extChartAt I (1 : G)).symm z ∈ (chartAt H (1 : G)).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I (1 : G)).map_target hz
  have hγ := isMIntegralCurve_mul_left (isMIntegralCurve_oneParameterCurve v)
    ((extChartAt I (1 : G)).symm z) 0
  have hsrc' : (extChartAt I (1 : G)).symm z * oneParameterCurve v 0 ∈
      (chartAt H (1 : G)).source := by simpa only [oneParameterCurve_zero, mul_one] using hsrc
  have hchart := (mdifferentiableAt_extChartAt (I := I) hsrc').hasMFDerivAt.comp 0 hγ
  have hd := hchart.hasFDerivAt.hasDerivAt
  convert! hd using 1
  change chartESectionRepr (I := I) (1 : G) (mulInvariantVectorField v)
      ((extChartAt I (1 : G)).symm z) = _
  rw [chartE_section_repr_apply, TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
  change _ = mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G))
    ((extChartAt I (1 : G)).symm z * oneParameterCurve v 0)
    ((1 : ℝ) • mulInvariantVectorField v
      ((extChartAt I (1 : G)).symm z * oneParameterCurve v 0))
  erw [oneParameterCurve_zero, mul_one]
  rw [one_smul]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space G] in
set_option backward.isDefEq.respectTransparency false in
private theorem fderiv_rightTranslation_chart_adjoint (g : G)
    (hg : g ∈ (chartAt H (1 : G)).source) (w : GroupLieAlgebra I G) :
    fderiv ℝ (fun z : E => extChartAt I (1 : G) ((extChartAt I (1 : G)).symm z * g))
        (extChartAt I (1 : G) 1) (adjointContinuous (I := I) g w) =
      chartESectionRepr (I := I) (1 : G) (mulInvariantVectorField w) g := by
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I (1 : G)).symm
      (extChartAt I (1 : G) 1) :=
    (ContMDiffWithinAt.contMDiffAt
      (contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := ∞) (1 : G))
      (extChartAt_target_mem_nhds _)).mdifferentiableAt (by simp)
  have hsder : mfderiv 𝓘(ℝ, E) I (extChartAt I (1 : G)).symm
      (extChartAt I (1 : G) 1) = ContinuousLinearMap.id ℝ E := by
    simpa only [I.range_eq_univ, mfderivWithin_univ] using!
      (mfderivWithin_range_extChartAt_symm (I := I) (x := (1 : G)))
  have hr : MDifferentiableAt I I (fun h : G => h * g)
      ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)) :=
    (contMDiff_mul_right (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (1 : G))
      ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1) * g) := by
    simpa only [extChartAt_to_inv, one_mul] using mdifferentiableAt_extChartAt (I := I) hg
  have hcomp := hc.hasMFDerivAt.comp (extChartAt I (1 : G) 1)
    (hr.hasMFDerivAt.comp (extChartAt I (1 : G) 1) hs.hasMFDerivAt)
  have hd : fderiv ℝ
      (fun z : E => extChartAt I (1 : G) ((extChartAt I (1 : G)).symm z * g))
      (extChartAt I (1 : G) 1) =
      ((mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G))
        ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1) * g)).comp
        ((mfderiv I I (fun h : G => h * g)
          ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1))).comp
          (mfderiv 𝓘(ℝ, E) I (extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1)))) := by
    apply HasFDerivAt.fderiv
    exact hcomp.hasFDerivAt
  rw [hsder] at hd
  have he := congrArg (fun T : E →L[ℝ] E => T (adjointContinuous (I := I) g w)) hd
  change _ = mfderiv I 𝓘(ℝ, E) (extChartAt I (1 : G))
    ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1) * g)
    (mfderiv I I (fun h : G => h * g)
      ((extChartAt I (1 : G)).symm (extChartAt I (1 : G) 1))
      (adjointContinuous (I := I) g w)) at he
  erw [extChartAt_to_inv, one_mul] at he
  erw [mfderiv_mul_right_adjoint] at he
  rw [chartE_section_repr_apply, TangentBundle.continuousLinearMapAt_trivializationAt hg]
  exact he

private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the actual adjoint action along the constructed one-parameter
subgroup gives the canonical tangent Lie bracket. -/
theorem hasDerivAt_adjoint_oneParameter_apply (v w : GroupLieAlgebra I G) :
    HasDerivAt (F := E)
      (fun t => adjointContinuous (I := I) (oneParameterCurve v t) w)
      (show E from (⁅v, w⁆ : GroupLieAlgebra I G)) 0 := by
  let e := extChartAt I (1 : G)
  let V : E → E := chartESectionRepr (I := I) (1 : G) (mulInvariantVectorField v) ∘ e.symm
  let W : E → E := chartESectionRepr (I := I) (1 : G) (mulInvariantVectorField w) ∘ e.symm
  let P : ℝ → E := fun t => adjointContinuous (I := I) (oneParameterCurve v t) w
  have hint : e 1 ∈ interior e.target := by
    rw [(isOpen_extChartAt_target (I := I) (1 : G)).interior_eq]
    exact e.map_source (mem_extChartAt_source _)
  have hW : DifferentiableAt ℝ W (e 1) :=
    (mdifferentiableAt_section_iff_chartE_fderiv I 1 (mulInvariantVectorField w)
      (mem_chart_source H 1) (FiberBundle.mem_baseSet_trivializationAt' 1) hint).mp
      ((contMDiff_mulInvariantVectorField_smooth w).mdifferentiableAt (by simp))
  have hAd : ContDiff (F := E →L[ℝ] E) ℝ ∞ (fun t : ℝ =>
      (adjointContinuous (I := I) (oneParameterCurve v t) : E →L[ℝ] E)) :=
    (contMDiff_adjointContinuous.comp (contMDiff_oneParameterCurve v)).contDiff
  have hP : DifferentiableAt ℝ P 0 :=
    ((hAd.differentiable (by simp)) 0).clm_apply (G := E) (H := E)
      (differentiableAt_const (show E from w))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), oneParameterCurve v t ∈ (chartAt H (1 : G)).source :=
    (continuous_oneParameterCurve v).continuousAt.eventually
      (by
        change (chartAt H (1 : G)).source ∈ 𝓝 (oneParameterCurve v 0)
        rw [oneParameterCurve_zero]
        exact chart_source_mem_nhds H (1 : G))
  have htransport : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ (rightTranslationInChart v t) (e 1) (P t) =
        W (rightTranslationInChart v t (e 1)) := by
    filter_upwards [hev] with t ht
    have ht' : oneParameterCurve v t ∈ e.source := by
      simpa only [e, extChartAt_source] using ht
    change fderiv ℝ (rightTranslationInChart v t) (e 1) (P t) =
      chartESectionRepr (I := I) (1 : G) (mulInvariantVectorField w)
        (e.symm (e (e.symm (e 1) * oneParameterCurve v t)))
    rw [e.left_inv (mem_extChartAt_source _), one_mul, e.left_inv ht']
    exact fderiv_rightTranslation_chart_adjoint (oneParameterCurve v t) ht w
  have hd := VectorField.hasDerivAt_of_transport (contDiffAt_rightTranslationInChart v)
    (hasDerivAt_rightTranslationInChart v) (rightTranslationInChart_zero v) hW hP htransport
  have hbr := mlieBracket_eq_chart_fderiv_diff_at_center (I := I) (1 : G)
    (mulInvariantVectorField v) (mulInvariantVectorField w) hint
  have hval (u : GroupLieAlgebra I G) :
      (chartESectionRepr (I := I) (1 : G) (mulInvariantVectorField u) ∘ e.symm) (e 1) = u := by
    simp only [Function.comp_apply, e, extChartAt_to_inv, chartE_section_repr_apply]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H 1),
      mfderiv_extChartAt_self]
    change mulInvariantVectorField u (1 : G) = u
    exact mulInvariantVectorField_one u
  have hbracket : VectorField.lieBracket ℝ V W (e 1) =
      (show E from (⁅v, w⁆ : GroupLieAlgebra I G)) := by
    unfold VectorField.lieBracket
    have hv : V (e 1) = (show E from v) := hval v
    have hw : W (e 1) = (show E from w) := hval w
    rw [hv, hw]
    simpa only [DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv_apply,
      mulInvariantVectorField_one, ← GroupLieAlgebra.bracket_def] using hbr.symm
  exact hbracket ▸ hd

end LieGroup
