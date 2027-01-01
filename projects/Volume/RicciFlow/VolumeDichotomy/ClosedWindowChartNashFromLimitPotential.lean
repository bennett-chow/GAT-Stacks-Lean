/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalNashFromDistinguishedPotential
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveSmoothDensity

/-! # Uniform original Nash floor at every chart pole of bounded limiting potential -/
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
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Choose the entropy floor before choosing the window, the extraction, the chart, the
spacetime pole, or the test age. The pole's true limiting distinguished potential suffices.
Only the index at which the prescribed chart realizes the bound depends on that pole. -/
theorem uniform_window_chart_nash_of_distinguished_potential
    (dim : 2 ≤ Module.finrank ℝ E) (A B M : ℝ) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ {a b : ℝ} (_ : b ≤ h)
      (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
      (σ : ℕ → ℕ) (_ : StrictMono σ)
      (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
        ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
          (Option.map σ)) ∅) (x : K.lim.Carrier) (t : ℝ) (_ : t ∈ interior K.lim.times)
      (_ : t ∈ Ico (h - A) h),
      let R := restrictFamily P.poleRows (Ioo a b) none
      let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
      let v := pullFun K.lim id (nonterminalDensity hI R.conjugate);
      (-Real.log (v (t,x)) - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (h - t))) ≤ M →
      ∀ᶠ i in atTop, ∀ ht : t ∈ (K.chart i).times, ∀ age ∈ Ioc (0 : ℝ) B,
        -Y ≤ pointedNashEntropy (P.metric (σ i)) (P.originalKernel (σ i))
          (t - age) t (((K.chart i).slice ⟨t,ht⟩ (K.toCarrier i x)).val) := by
  classical
  obtain ⟨R₀,Y,_,pos,floor⟩ := P.eventually_localize_original_potential_sublevel_and_bound_nash
    dim A B (M + 1)
  refine ⟨Y,pos,?_⟩
  intro a b hb htimes σ hσ K x t ht time R hI v cap
  let k (i : ℕ) := if hs : t ∈ (K.chart i).times then P.sliceKernelDensity t (σ i)
    (((K.chart i).slice ⟨t,hs⟩ (K.toCarrier i x)).val) else 0
  have positive : 0 < v (t,x) :=
    (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1.2 (t,x) ht
  have limit : Tendsto k atTop (𝓝 (v (t,x))) :=
    (P.original_window_actual_density_converges hb htimes σ hσ K).tendsto_at
      (show (t,x) ∈ {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} from ht)
  let c := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (h - t))
  have logs := (((Real.continuousAt_log positive.ne').tendsto.comp limit).neg.sub_const c)
  have gap : -Real.log (v (t,x)) - c < M + 1 := lt_of_le_of_lt cap (lt_add_one M)
  filter_upwards [hσ.tendsto_atTop.eventually floor,logs.eventually (Iio_mem_nhds gap)]
    with i row close hi age hage
  let z : (P.poleRows (some (σ i))).flow.SpaceTime :=
    ⟨⟨t,((K.chart i).times_subset hi).2⟩,(K.chart i).slice ⟨t,hi⟩ (K.toCarrier i x)⟩
  have physical : kernelPotential (P.metric (σ i)) (P.originalKernel (σ i)) t h
      (P.pole (σ i)) z.point.val ≤ M + 1 := by
    change -Real.log (P.sliceKernelDensity t (σ i) z.point.val) - c ≤ M + 1
    simpa only [k,dite_eq_left hi] using (show -Real.log (k i) - c < M + 1 from close).le
  exact (row.choose_spec z time physical).2 age hage

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
