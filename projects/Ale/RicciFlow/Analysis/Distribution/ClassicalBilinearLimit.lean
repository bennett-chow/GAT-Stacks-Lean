/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Distribution.ClassicalDirectionalEquation
import RicciFlow.Analysis.Distribution.WeakDirectionalLimit
import RicciFlow.Topology.UniformSpace.LocallyUniformComposition
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # The weak equation of an actual classical structure limit

Only the actual smooth one-forms need regularity. The structure tensors and
residual need locally uniform limits; their combination equals the actual
antisymmetric derivative. No continuity premise on each residual separately,
prior weak equation, Lie structure, or replacement coefficient norm is used.
-/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ContDiff
namespace MeasureTheory
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure P} [IsAddHaarMeasure μ]

/-- Actual C1 approximate structure equations give the exact weak bilinear
equation for the continuous limit, with the original coefficient topology. -/
theorem weak_bilinear_equation_of_classical_approximation
    {U : Set P} (hU : IsOpen U)
    {omega : ℕ → P → P →L[ℝ] E} {omegaLim : P → P →L[ℝ] E}
    {B : ℕ → P → E →L[ℝ] E →L[ℝ] E} {BLim : E →L[ℝ] E →L[ℝ] E}
    {r : ℕ → P → P → P → E}
    (homega : ∀ n, ContDiffOn ℝ 1 (omega n) U)
    (homegaLim : TendstoLocallyUniformlyOn omega omegaLim atTop U)
    (hBLim : TendstoLocallyUniformlyOn B (fun _ => BLim) atTop U)
    (hrLim : ∀ u v, TendstoLocallyUniformlyOn (fun n x => r n x u v)
      (fun _ => 0) atTop U)
    (hstructure : ∀ n, ∀ x ∈ U, ∀ u v,
      fderiv ℝ (omega n) x u v - fderiv ℝ (omega n) x v u =
        -(B n x (omega n x u) (omega n x v) + r n x u v)) :
    ∀ u v, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, (fderiv ℝ φ y u) • omegaLim y v -
        (fderiv ℝ φ y v) • omegaLim y u ∂μ) =
      ∫ y, φ y • BLim (omegaLim y u) (omegaLim y v) ∂μ := by
  intro u v
  let d := fun n x => fderiv ℝ (omega n) x u v - fderiv ℝ (omega n) x v u
  have hc : ContinuousOn omegaLim U :=
    homegaLim.continuousOn (Eventually.of_forall fun n => (homega n).continuousOn).frequently
  have hd (n : ℕ) : ContinuousOn (d n) U := by
    have hh := (homega n).continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((hh.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((hh.clm_apply continuousOn_const).clm_apply continuousOn_const)
  let N : ((E →L[ℝ] E →L[ℝ] E) × (P →L[ℝ] E)) × E → E :=
    fun z => -(z.1.1 (z.1.2 u) (z.1.2 v) + z.2)
  have hN : Continuous N := by unfold N; fun_prop
  have hlim := ((hBLim.prodMk homegaLim).prodMk (hrLim u v)).continuous_comp
    ((continuousOn_const.prodMk hc).prodMk continuousOn_const) hN
  have hdlim : TendstoLocallyUniformlyOn d
      (fun x => -BLim (omegaLim x u) (omegaLim x v)) atTop U := by
    have hh : TendstoLocallyUniformlyOn
        (fun n x => -(B n x (omega n x u) (omega n x v) + r n x u v))
        (fun x => -BLim (omegaLim x u) (omegaLim x v)) atTop U := by
      simpa only [N, add_zero] using hlim
    exact hh.congr (fun n x hx => (hstructure n x hx u v).symm)
  have hw := weak_directional_difference_of_locally_uniform_limit
    (fun n => (homega n).continuousOn.clm_apply continuousOn_const)
    (fun n => (homega n).continuousOn.clm_apply continuousOn_const) hd
    (homegaLim.continuous_comp hc (show Continuous (fun A : P →L[ℝ] E => A v) by fun_prop))
    (homegaLim.continuous_comp hc (show Continuous (fun A : P →L[ℝ] E => A u) by fun_prop))
    hdlim u v (μ := μ) (fun n => by
      apply weak_directional_difference_of_contDiffOn hU
        ((homega n).clm_apply contDiffOn_const) ((homega n).clm_apply contDiffOn_const)
      intro x hx
      have hh := (homega n).differentiableOn_one.differentiableAt (hU.mem_nhds hx)
      rw [fderiv_clm_apply hh (differentiableAt_const v),
        fderiv_clm_apply hh (differentiableAt_const u)]
      simp [d])
  simpa only [smul_neg, integral_neg, neg_neg] using hw

end MeasureTheory
