/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarNashFloorOnTerminalBalls
import RicciFlow.VolumeDichotomy.ClosedWindowChartNashFromLimitPotential
import RicciFlow.Bamler.MetricFlow.StarDimension

/-! # A single pointed entropy bound for the original poles on all comparison windows -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The same Nash budget precedes every chart, its subsequence, its point and its
positive physical age. The tail is uniform on the specified bounded range of ages. -/
theorem original_one_nash_budget_on_all_window_charts
    (dim : 2 ≤ Module.finrank ℝ E) {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ B : ℝ, ∀ {a b : ℝ} (_ : b ≤ 0)
      (_ : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
      (σ : ℕ → ℕ) (_ : StrictMono σ)
      (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
        ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
          (Option.map σ)) ∅) (x : K.lim.Carrier) (t : ℝ) (_ : t ∈ interior K.lim.times)
      (_ : t < 0),
      ∀ᶠ i in atTop, ∀ ht : t ∈ (K.chart i).times, ∀ age ∈ Ioc (0 : ℝ) B,
        -Y ≤ pointedNashEntropy (P.metric (σ i)) (P.originalKernel (σ i))
          (t - age) t (((K.chart i).slice ⟨t,ht⟩ (K.toCarrier i x)).val) := by
  classical
  obtain ⟨Y,pos,budget⟩ := P.original_one_nash_budget_on_all_terminal_balls vanish good
  refine ⟨Y,pos,?_⟩
  intro B a b hb htimes σ hσ K x t ht neg
  let R := restrictFamily P.poleRows (Ioo a b) none
  let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
  let M := -Real.log (v (t,x)) - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0-t))
  have cap : -Real.log (v (t,x)) - (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * (0-t)) ≤ M := le_rfl
  obtain ⟨R₀,_,one,_,loc⟩ := P.eventually_localize_original_potential_sublevel_and_bound_nash
    dim (-t) B (M+1)
  let β : ℝ≥0 := ⟨Real.sqrt B,Real.sqrt_nonneg _⟩
  let R₁ := max R₀ (2 * β)
  have room : (β : ℝ) ≤ (R₁ : ℝ) / 2 := by
    have z : 2 * (β : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast (le_max_right R₀ (2*β))
    linarith only [z]
  have time : t ∈ Ico (0 - (-t)) 0 := ⟨by simp,neg⟩
  let k (i : ℕ) := if hs : t ∈ (K.chart i).times then P.sliceKernelDensity t (σ i)
    (((K.chart i).slice ⟨t,hs⟩ (K.toCarrier i x)).val) else 0
  have positive : 0 < v (t,x) :=
    (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1.2 (t,x) ht
  have limit : Tendsto k atTop (𝓝 (v (t,x))) :=
    (P.original_window_actual_density_converges hb htimes σ hσ K).tendsto_at
      (show (t,x) ∈ {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} from ht)
  let c := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (0 - t))
  have logs := (((Real.continuousAt_log positive.ne').tendsto.comp limit).neg.sub_const c)
  have gap : -Real.log (v (t,x)) - c < M + 1 := lt_of_le_of_lt cap (lt_add_one M)
  filter_upwards [hσ.tendsto_atTop.eventually loc,
    hσ.tendsto_atTop.eventually (budget R₁ (one.trans (le_max_left _ _))),
    logs.eventually (Iio_mem_nhds gap)] with i row larger close hi age hage
  let z : (P.poleRows (some (σ i))).flow.SpaceTime :=
    ⟨⟨t,((K.chart i).times_subset hi).2⟩,(K.chart i).slice ⟨t,hi⟩ (K.toCarrier i x)⟩
  have physical : kernelPotential (P.metric (σ i)) (P.originalKernel (σ i)) t 0
      (P.pole (σ i)) z.point.val ≤ M + 1 := by
    change -Real.log (P.sliceKernelDensity t (σ i) z.point.val) - c ≤ M + 1
    simpa only [k,dite_eq_left hi] using (show -Real.log (k i) - c < M + 1 from close).le
  obtain ⟨base,inside⟩ := row
  obtain ⟨large,transfer⟩ := larger
  have hz := (inside z time physical).1
  have inBig := starBall_mono (x := P.terminalRow (σ i)) (le_max_left R₀ (2*β)) large
    (mem_iUnion.mpr ⟨base,hz⟩)
  rw [starBall_eq_parabolicBall large] at inBig
  have ageBound : Real.sqrt age ∈ Ioc (0 : ℝ) ((R₁ : ℝ)/2) :=
    ⟨Real.sqrt_pos.mpr hage.1,(Real.sqrt_le_sqrt hage.2).trans room⟩
  simpa only [Real.sq_sqrt hage.1.le] using transfer z inBig (Real.sqrt age) ageBound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
