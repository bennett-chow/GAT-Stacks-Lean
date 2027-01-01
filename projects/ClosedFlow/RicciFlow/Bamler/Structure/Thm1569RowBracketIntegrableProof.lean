/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ScalarChartPullbackProof

/-! # Theorem 15.69, (Sc-2a1-ii): the row bracket defect is eventually integrable

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613).

`Thm1569RowBracketIntegrableStatement` (`Thm1569ScalarChartPullbackProof.lean:123`, frozen) is
proved here (`thm1569RowBracketIntegrable`): once `[T - τ₀, T]` lies in the row time interval
(`thm1569_eventually_slab`), the row kernel is an evolving heat kernel on that slab, so the
potential `f = kernelPotential` at time `T - τ₀` is smooth (`kernelPotential_contMDiff`), hence
so is the Perelman bracket (`perelmanDifferentialBracket_contMDiff`). The defect
`|bracket - W|` is then continuous on the compact row manifold, so Borel measurable and
integrable against the probability measure `ν_{p,T; T - τ₀}`.

`thm1569ScalarChartPullback_of_thm931` closes (Sc-2a1) over (Sc-2a1-i) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- On a row whose time interval contains `[T - τ₀, T]`, `τ₀ > 0`, the row bracket defect
`|τ₀(2Δf - |∇f|² + R) + f - n - W|` at time `T - τ₀` is continuous. -/
theorem thm1569RowBracketDefect_continuous {Y : ℝ} (X : LimitRow.{u} E Y) (W : ℝ) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hslab : Icc (X.T - τ₀) X.T ⊆ X.D.carrier) :
    Continuous (thm1569RowBracketDefect X W τ₀) := by
  have hlt : X.T - τ₀ < X.T := sub_lt_self _ hτ₀
  have hK := X.kernel _ _ hlt hslab
  have hb := perelmanDifferentialBracket_contMDiff (X.S.base.metric (X.T - τ₀)) τ₀
    (kernelPotential_contMDiff hK le_rfl hlt le_rfl X.p)
  exact (hb.continuous.sub continuous_const).abs

/-- **(Sc-2a1-ii) `Thm1569RowBracketIntegrableStatement`**, proved: eventually the slab
`[T - τ₀, T]` is a row time interval, the defect is continuous on the compact row manifold and
`ν_{p,T; T - τ₀}` is a probability measure. -/
theorem thm1569RowBracketIntegrable : Thm1569RowBracketIntegrableStatement.{u} E := by
  intro _ Y X hX W τ₀ hτ₀
  filter_upwards [thm1569_eventually_slab hX hτ₀] with k hk
  have hlt : (X k).T - τ₀ < (X k).T := sub_lt_self _ hτ₀
  have hK := (X k).kernel _ _ hlt hk
  have hc := thm1569RowBracketDefect_continuous (X k) W hτ₀ hk
  have : IsProbabilityMeasure (conjugateKernelMeasure (X k).S.base.metric (X k).K (X k).T
      (X k).p ((X k).T - τ₀)) :=
    hK.isProbabilityMeasure_conjugate le_rfl hlt.le le_rfl _
  exact ⟨hc.measurable, hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩

/-- **(Sc-2a1) `Thm1569ScalarChartPullbackStatement` over (Sc-2a1-i) alone.** -/
theorem thm1569ScalarChartPullback_of_thm931
    (h931 : Thm1569ScalarChartThm931Statement.{u} E) :
    Thm1569ScalarChartPullbackStatement.{u} E :=
  thm1569ScalarChartPullback_of_children h931 thm1569RowBracketIntegrable

end RicciFlow.Bamler.Structure
