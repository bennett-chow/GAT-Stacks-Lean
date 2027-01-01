/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Distribution.WeakDirectionalLimit
import RicciFlow.Topology.UniformSpace.LocallyUniformComposition

/-! # Limits of approximate bilinear structure equations

Both the one-form and its bilinear structure tensor may vary. Locally uniform
convergence of these actual coefficients, together with a vanishing residual,
gives the exact weak equation. No derivative convergence or prior weak equation
for the limit is assumed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace MeasureTheory
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure P} [IsLocallyFiniteMeasure μ]

/-- Approximate weak structure equations with varying actual bilinear
coefficients converge to the exact equation for the limiting one-form. The
residual is tested separately in each pair of fixed directions. -/
theorem weak_bilinear_equation_of_locally_uniform_limit
    {U : Set P} {omega : ℕ → P → P →L[ℝ] E} {omegaLim : P → P →L[ℝ] E}
    {B : ℕ → P → E →L[ℝ] E →L[ℝ] E} {BLim : E →L[ℝ] E →L[ℝ] E}
    {r : ℕ → P → P → P → E}
    (homega : ∀ n, ContinuousOn (omega n) U)
    (hB : ∀ n, ContinuousOn (B n) U)
    (hr : ∀ n u v, ContinuousOn (fun x => r n x u v) U)
    (homegaLim : TendstoLocallyUniformlyOn omega omegaLim atTop U)
    (hBLim : TendstoLocallyUniformlyOn B (fun _ => BLim) atTop U)
    (hrLim : ∀ u v, TendstoLocallyUniformlyOn (fun n x => r n x u v)
      (fun _ => 0) atTop U)
    (hweak : ∀ n u v, ∀ φ : P → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ y, (fderiv ℝ φ y u) • omega n y v -
          (fderiv ℝ φ y v) • omega n y u ∂μ) =
        ∫ y, φ y • (B n y (omega n y u) (omega n y v) + r n y u v) ∂μ) :
    ∀ u v, ∀ φ : P → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ y, (fderiv ℝ φ y u) • omegaLim y v -
          (fderiv ℝ φ y v) • omegaLim y u ∂μ) =
        ∫ y, φ y • BLim (omegaLim y u) (omegaLim y v) ∂μ := by
  intro u v
  have hc : ContinuousOn omegaLim U :=
    homegaLim.continuousOn (Eventually.of_forall homega).frequently
  let N : ((E →L[ℝ] E →L[ℝ] E) × (P →L[ℝ] E)) × E → E :=
    fun z => -(z.1.1 (z.1.2 u) (z.1.2 v) + z.2)
  have hN : Continuous N := by unfold N; fun_prop
  have hsource : ∀ n, ContinuousOn
      (fun x => -(B n x (omega n x u) (omega n x v) + r n x u v)) U :=
    fun n => hN.comp_continuousOn (((hB n).prodMk (homega n)).prodMk (hr n u v))
  have hsourceLim : TendstoLocallyUniformlyOn
      (fun n x => -(B n x (omega n x u) (omega n x v) + r n x u v))
      (fun x => -BLim (omegaLim x u) (omegaLim x v)) atTop U := by
    simpa only [N, add_zero] using
      ((hBLim.prodMk homegaLim).prodMk (hrLim u v)).continuous_comp
        ((continuousOn_const.prodMk hc).prodMk continuousOn_const) hN
  have hlim := weak_directional_difference_of_locally_uniform_limit
    (fun n => (homega n).clm_apply continuousOn_const)
    (fun n => (homega n).clm_apply continuousOn_const) hsource
    (homegaLim.continuous_comp hc (show Continuous (fun A : P →L[ℝ] E => A v) by fun_prop))
    (homegaLim.continuous_comp hc (show Continuous (fun A : P →L[ℝ] E => A u) by fun_prop))
    hsourceLim u v (μ := μ) (fun n φ hφ hφc hs => by
      simpa only [smul_neg, integral_neg, neg_neg] using hweak n u v φ hφ hφc hs)
  simpa only [smul_neg, integral_neg, neg_neg] using hlim

end MeasureTheory
