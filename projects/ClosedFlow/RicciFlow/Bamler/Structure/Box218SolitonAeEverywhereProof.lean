/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218FlowSolitonPotentialSplit
import DifferentialGeometry.Bundle.Section
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Box 2.18, child (P1-c): the soliton identity a.e. ⇒ everywhere

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18, (2.19), l.748–752.
`Box218SolitonAeEverywhereStatement` (`Box218FlowSolitonPotentialSplit.lean:138`) is proved here
(`box218SolitonAeEverywhere`).

*Proof.* Fix `p` and `v, w ∈ T_pC`; extend them to smooth vector fields `Y, W` on `C`
(`ContMDiffSection.exists_eq_at`). The function
`b ↦ Ric(Y, W)(b) + ∇²h(Y, W)(b) - c g(Y, W)(b)` is smooth: `Ric(Y, W)` by
`ricciTensor_pairing_contMDiff`, `∇²h(Y, W) = g(∇_Y ∇h, W)` by `hessFun_eq_cov_local` with
`∇h` smooth (`gradFun_contMDiff_total_section`) and `∇_Y ∇h` smooth (`covApply_contMDiff`), and
`g(·, ·)` of smooth fields by `contMDiff_g_inner_of_smooth_sections`. Its nonzero set is open and
`vol_g`-null (it lies in the exceptional set of the a.e. hypothesis), hence empty because
`vol_g` charges nonempty open sets (`riemannianVolumeMeasure_isOpenPosMeasure`). Evaluate at `p`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

universe u

/-- **(P1-c) `Box218SolitonAeEverywhereStatement`.** On a smooth Riemannian manifold `(C, g)`,
if `h` is smooth and `Ric_g + ∇²_g h = c g` holds at `vol_g`-a.e. point, it holds everywhere. -/
theorem box218SolitonAeEverywhere : Box218SolitonAeEverywhereStatement.{u} := by
  intro m C _ _ _ _ _ g h c hh hae p v w
  obtain ⟨Y, hYp⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 m) (n := (⊤ : ℕ∞))
    (F := EuclideanSpace ℝ (Fin m)) (V := (TangentSpace (𝓡 m) : C → Type _)) p v
  obtain ⟨W, hWp⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 m) (n := (⊤ : ℕ∞))
    (F := EuclideanSpace ℝ (Fin m)) (V := (TangentSpace (𝓡 m) : C → Type _)) p w
  set D : C → ℝ := fun b =>
    ricciTensor g b (Y b) (W b) + hessFun g h b (Y b) (W b) - c * g.inner b (Y b) (W b)
    with hD_def
  have hcont : Continuous D := by
    have hRic := ricciTensor_pairing_contMDiff (I := 𝓡 m) g Y.contMDiff W.contMDiff
    have hgrad := gradFun_contMDiff_total_section (I := 𝓡 m) g hh
    have hcovY := covApply_contMDiff (cov := LeviCivita (I := 𝓡 m) g) Y.contMDiff hgrad
    have hHess := contMDiff_g_inner_of_smooth_sections (I := 𝓡 m) g ⟨_, hcovY⟩ W
    have hInner := contMDiff_g_inner_of_smooth_sections (I := 𝓡 m) g Y W
    have hHessEq : (fun b => hessFun g h b (Y b) (W b)) =
        fun b => g.inner b (covApply (LeviCivita (I := 𝓡 m) g) (fun b => Y b)
          (fun b => gradFun (I := 𝓡 m) g h b) b) (W b) := by
      funext b
      exact hessFun_eq_cov_local (I := 𝓡 m) g isOpen_univ hh.contMDiffOn (mem_univ b)
        (Y b) (W b)
    refine (hRic.continuous.add ?_).sub (continuous_const.mul hInner.continuous)
    rw [hHessEq]
    exact hHess.continuous
  have hbad : riemannianVolumeMeasure (𝓡 m) C g {b | ¬∀ v w : TangentSpace (𝓡 m) b,
      ricciTensor g b v w + hessFun g h b v w = c * g.inner b v w} = 0 := ae_iff.1 hae
  have hsub : {b | D b ≠ 0} ⊆ {b | ¬∀ v w : TangentSpace (𝓡 m) b,
      ricciTensor g b v w + hessFun g h b v w = c * g.inner b v w} := by
    intro b hb hP
    apply hb
    change ricciTensor g b (Y b) (W b) + hessFun g h b (Y b) (W b) -
      c * g.inner b (Y b) (W b) = 0
    rw [hP (Y b) (W b), sub_self]
  have hnull : riemannianVolumeMeasure (𝓡 m) C g {b | D b ≠ 0} = 0 :=
    measure_mono_null hsub hbad
  have : (riemannianVolumeMeasure (𝓡 m) C g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure _
  have hempty : {b | D b ≠ 0} = ∅ :=
    ((isOpen_ne_fun hcont continuous_const).measure_eq_zero_iff _).1 hnull
  have hp : D p = 0 := by
    by_contra hne
    have hmem : p ∈ {b | D b ≠ 0} := hne
    rw [hempty] at hmem
    exact hmem
  have hp' : ricciTensor g p v w + hessFun g h p v w - c * g.inner p v w = 0 := by
    rw [← hYp, ← hWp]
    exact hp
  linarith

/-- **(R2) `Box218ShrinkerPotentialStatement`** over (P1-a1) positivity and (P1-b) the a.e.
identity, with (P1-c) proved here (`box218SolitonAeEverywhere`). -/
theorem box218ShrinkerPotential_of_posAe (hpos : Box218FlowDensityPosStatement)
    (hae : Box218FlowSolitonAeStatement) : Box218ShrinkerPotentialStatement :=
  box218ShrinkerPotential_of_flowLeaves hpos hae box218SolitonAeEverywhere.{0}

end RicciFlow.Bamler.Structure
