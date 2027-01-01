/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineDefectContinuity
import RicciFlow.VolumeDichotomy.ClosedStrongLineGramEnergy
import RicciFlow.VolumeDichotomy.ClosedStrongLinePhysicalBands
import RicciFlow.VolumeDichotomy.ClosedIntermediatePoleEnergy

/-! # Strong splitting at intermediate closed poles after averaging -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On each fixed strict-past band the unit-gradient defect tends to zero
for the kernels based at intermediate poles, averaged over the actual later
conjugate probability. Each row may choose its own intermediate time. -/
theorem closedStrongLine_gram_defect_at_intermediate_poles
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ)
    {s d : ℝ} (hsd : s ≤ d) (hdh : d < h) (T : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, T n ∈ Icc d h ∧ s < T n) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    let defect (n : ℕ) (t : ℝ) (x : N) := |normGradSqFun (g n t) (y n 0 t) x - 1|
    Tendsto (fun n => ∫⁻ z, ∫⁻ t in Icc s d,
      ∫⁻ x, ENNReal.ofReal (defect n t x) ∂conjugateKernelMeasure (g n) (K n) (T n) z t
        ∂volume ∂conjugateKernelMeasure (g n) (K n) h (p n) (T n)) atTop (𝓝 0) := by
  intro K split defect
  obtain ⟨ε,hε,inc⟩ := closedStrongLine_exists_band hsd hdh
  have near := strongSplitting_gramError_tendsto_on_fixed_band g K p
    (.of_forall (closedStrongLineAdmissibleDefect_pos δ))
    (closedStrongLineAdmissibleDefect_tendsto hlim) y split hε.1 0 0
  have cont := closedStrongLine_eventually_continuous_defects hh g hg p hlim y hε split
  have late := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (-s))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ≥0∞))
    tendsto_const_nhds near (.of_forall fun _ => bot_le)
  filter_upwards [cont,late,ht] with n hc hn htime
  have hs : s ∈ (closedPoleSlab n h hh).carrier := by
    change -((n : ℝ)+1) ≤ s ∧ s ≤ h
    exact ⟨by linarith,hsd.trans hdh.le⟩
  have top : h ∈ (closedPoleSlab n h hh).carrier := ⟨hs.1.trans hs.2,le_rfl⟩
  have kernel := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
    (hg n).locallySmooth s hs h top hs.2
  have move := closedKernel_average_spacetime_error kernel ((hg n).locallySmooth s hs h top hs.2)
    le_rfl htime.2 htime.1.1 htime.1.2 le_rfl (p n) (defect n)
    (hc.1.mono (prod_mono inc Subset.rfl)) (fun _ _ x => abs_nonneg _)
  rw [move.2]
  simp only [splittingGramError,inv_one,one_pow,ENNReal.ofReal_one,one_mul,ite_true]
  exact lintegral_mono_set inc

end RicciFlow.VolumeDichotomy
