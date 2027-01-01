/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianMixedGoodPoles

/-! # Vanishing real splitting energies on the same physical transition rows -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Near each specified chart point, choose a single sequence of original poles
on which both splitting defects vanish. It works for every later choice of
horizontal test and Fourier mode. -/
theorem closedStrongLine_exists_poles_with_vanishing_real_energies
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {J : Set ℝ} (R : MetricFlowPair J)
    (φ : R.flow.RegularChart) (t : φ.times) (acc : IsLeftAccumulationTime R.times t.val)
    {s : ℝ} (hst : s < t.val) (hth : t.val < h) (x₀ : φ.Carrier)
    (ξ : ℕ → ℕ) (hξ : Tendsto ξ atTop atTop) :
    let H (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ c : RegularSliceComparison (φ.metric t.val) x₀ (fun i => g (ξ i) t.val)
        (fun i => conjugateKernelMeasure (g (ξ i)) (H (ξ i)) h (p (ξ i)) t.val)
        (fun B => (R.conjugate.probability ⟨t.val,φ.times_subset t.property⟩ : Measure _).real
          (φ.slice t '' B)), ∀ x : c.domain,
    let n (i : ℕ) := ξ (c.seq i)
    let ν i (z : N) r := conjugateKernelMeasure (g (n i)) (H (n i)) t.val z r
    ∃ z : ℕ → c.domain, Tendsto z atTop (𝓝 x) ∧
      Tendsto (fun i => ∫ r in s..t.val, ∫ w, |normGradSqFun (g (n i) r) (y (n i) 0 r) w-1|
        ∂ν i (c.embed i (z i)) r) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ r in s..t.val, ∫ w, normSq0S (g (n i) r) w 2
        (hessTensorAt (g (n i) r) (y (n i) 0 r) w) ∂ν i (c.embed i (z i)) r) atTop (𝓝 0) := by
  intro H split c x n ν
  obtain ⟨z,hz,gram,hess⟩ := closedStrongLine_exists_poles_with_vanishing_gram_and_hessian
    hh g hg p hlim y R φ t acc hst hth x₀ ξ hξ split c x
  have late : Tendsto n atTop atTop := hξ.comp c.strict.tendsto_atTop
  obtain ⟨ε,hε,band⟩ := closedStrongLine_exists_band hst.le hth
  have common := closedStrongLine_eventually_continuous_defects hh g hg p hlim y hε split
  have avail := closedStrongLine_eventually_contains_physical_band hst.le hth hlim
  have convertEnergy (F : ℕ → ℝ → N → ℝ) (hn : ∀ i r w, 0 ≤ F i r w)
      (cont : ∀ᶠ i in atTop, ContinuousOn (uncurry (F i)) (Icc s t.val ×ˢ univ))
      (small : Tendsto (fun i => ∫⁻ r in Icc s t.val, ∫⁻ w, ENNReal.ofReal (F i r w)
        ∂ν i (c.embed i (z i)) r) atTop (𝓝 0)) :
      Tendsto (fun i => ∫ r in s..t.val, ∫ w, F i r w ∂ν i (c.embed i (z i)) r) atTop (𝓝 0) := by
    have cv := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp small
    rw [ENNReal.toReal_zero] at cv
    apply cv.congr'
    filter_upwards [late.eventually avail,cont] with i inside hc
    have src := inside.trans (closedStrongLineAdmissibleDefect_window hh δ (n i))
    have a := src (left_mem_Icc.mpr hst.le)
    have b := src (right_mem_Icc.mpr hst.le)
    have hk := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g (n i)) ordConnected_Icc
      (hg (n i)).locallySmooth s a t.val b hst.le
    have eqn := closedKernel_ofReal_spacetime_energy hk ((hg (n i)).locallySmooth s a t.val b
      hst.le) hst hst.le Subset.rfl (c.embed i (z i)) (F i) (hn i) hc
    exact (congrArg ENNReal.toReal eqn.symm).trans (ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg hst.le (fun r _ => integral_nonneg (hn i r))))
  refine ⟨z,hz,?_,?_⟩
  · exact convertEnergy (fun i r w => |normGradSqFun (g (n i) r) (y (n i) 0 r) w-1|)
      (fun _ _ _ => abs_nonneg _) ((late.eventually common).mono fun _ hi =>
        hi.1.mono (prod_mono band Subset.rfl)) gram
  · exact convertEnergy (fun i r w => normSq0S (g (n i) r) w 2
      (hessTensorAt (g (n i) r) (y (n i) 0 r) w))
      (fun _ _ _ => normSq0S_nonneg _ _ _ _) ((late.eventually common).mono fun _ hi =>
        hi.2.mono (prod_mono band Subset.rfl)) hess

end RicciFlow.VolumeDichotomy
