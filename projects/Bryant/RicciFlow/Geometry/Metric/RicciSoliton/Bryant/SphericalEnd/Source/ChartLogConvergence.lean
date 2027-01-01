/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Smooth compact convergence of positive logarithmic densities in chart coordinates -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence

/-- Smooth compact convergence is preserved by taking the logarithm on the open
domain of eventual smoothness and positivity. Both functions and all actual
coordinate derivatives converge on compact subsets. -/
theorem CInfLocConvergesOn.log {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {U : Set (ℝ × M)} (hU : IsOpen U)
    {F : ℕ → ℝ × M → ℝ} {f : ℝ × M → ℝ} (h : CInfLocConvergesOn (n := d) U F f)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ f U) (hp : ∀ x ∈ U, 0 < f x)
    (hF : ∀ᶠ n in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (F n) U ∧
      ∀ x ∈ U, 0 < F n x) :
    CInfLocConvergesOn (n := d) U (fun n x => Real.log (F n x)) (fun x => Real.log (f x)) := by
  have hlog : ContDiffOn ℝ ∞ Real.log (Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun _ hx => ne_of_gt hx
  constructor
  · let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) M
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro L hLU hL
    by_cases hne : L.Nonempty
    · obtain ⟨p,hpL,hmin⟩ := hL.exists_isMinOn hne (hf.continuousOn.mono hLU)
      obtain ⟨q,hqL,hmax⟩ := hL.exists_isMaxOn hne (hf.continuousOn.mono hLU)
      have hc := half_pos (hp p (hLU hpL))
      let R := Icc (f p / 2) (f q + 1)
      have huc : UniformContinuousOn Real.log R := isCompact_Icc.uniformContinuousOn_of_continuous
        (hlog.continuousOn.mono fun _ hz => hc.trans_le hz.1)
      have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp h.1 L hLU hL
      rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
      intro ε hε
      obtain ⟨δ,hδ,hδu⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      filter_upwards [hu δ hδ, hu (min (f p / 2) 1) (lt_min hc zero_lt_one)] with n hn hb x hx
      have hh := hb x hx
      rw [Real.dist_eq,abs_lt] at hh
      have hminx : f p ≤ f x := isMinOn_iff.mp hmin x hx
      have hmaxx : f x ≤ f q := isMaxOn_iff.mp hmax x hx
      have ht : f x ∈ R := ⟨(half_le_self (hp p (hLU hpL)).le).trans hminx,
        by linarith⟩
      have htx : F n x ∈ R := by
        have hlo := le_min_iff.mp (le_refl (min (f p / 2) 1))
        exact ⟨by linarith [hh.2,hlo.1],by linarith [hh.1,hlo.2]⟩
      exact hδu _ ht _ htx (hn x hx)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact tendstoUniformlyOn_empty
  · intro c hc
    let D := c.target ∩ c.symm ⁻¹' U
    have hD : IsOpen D := c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
    obtain ⟨N,hN⟩ := eventually_atTop.mp hF
    rw [← mapCInfConvergenceOnCompacts_shift_iff _ _ _ N]
    have hb := (h.2 c hc).comp_tendsto_atTop (tendsto_add_atTop_nat N)
    apply hb.comp_of_finiteDimensional hD isOpen_Ioi (mapCInfConvergence_const Real.log)
    · intro n
      exact contMDiffOn_iff_contDiffOn.mp ((hN (n+N) (by omega)).1.comp
        (hc.mono inter_subset_left) fun _ hz => hz.2)
    · exact contMDiffOn_iff_contDiffOn.mp (hf.comp (hc.mono inter_subset_left) fun _ hz => hz.2)
    · exact fun _ => hlog
    · exact hlog
    · exact fun z hz => hp _ hz.2
    · exact fun n z hz => (hN (n+N) (by omega)).2 _ hz.2

end Bamler.MetricFlow.SmoothConvergence
