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

omit [T2Space N] [ConnectedSpace N] [CompactSpace N] in
private theorem ofReal_interval_energy
    {a b : ℝ} (hab : a ≤ b) (ν : ℝ → Measure N) (H : ℝ → N → ℝ)
    (he : ∀ t ∈ Icc a b, Integrable (H t) (ν t)) (hp : ∀ t x, 0 ≤ H t x)
    (hc : ContinuousOn (fun t => ∫ x, H t x ∂ν t) (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ∫ x, H t x ∂ν t) =
      ∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal (H t x) ∂ν t := by
  have hi : IntegrableOn (fun t => ∫ x, H t x ∂ν t) (Icc a b) volume :=
    hc.integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => integral_nonneg (hp t))]
  exact setLIntegral_congr_fun measurableSet_Icc fun t ht =>
    ofReal_integral_eq_lintegral_ofReal (he t ht) (ae_of_all _ (hp t))

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace N] in
/-- Conversion between the actual Bochner energy and its nonnegative spacetime
integral, on a closed band contained in the time domain of a closed heat kernel. -/
theorem closedKernel_ofReal_spacetime_energy
    {a b c T : ℝ} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {K : KernelFunction N}
    (hK : IsEvolvingHeatKernel g a T K) (hg : MetricFamilyLocallySmoothOn g a T)
    (ha : a < T) (hbc : b ≤ c) (hj : Icc b c ⊆ Icc a T)
    (p : N) (H : ℝ → N → ℝ) (hn : ∀ t x, 0 ≤ H t x)
    (hc : ContinuousOn (Function.uncurry H) (Icc b c ×ˢ univ)) :
    let ν (t : ℝ) := conjugateKernelMeasure g K T p t
    ENNReal.ofReal (∫ t in b..c, ∫ x, H t x ∂ν t) =
      ∫⁻ t in Icc b c, ∫⁻ x, ENNReal.ofReal (H t x) ∂ν t := by
  intro ν
  apply ofReal_interval_energy hbc ν H _ hn
    (hK.continuousOn_conjugate_moving_integral hg ha le_rfl p hj H hc)
  intro t ht
  let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
    (hj ht).1 (hj ht).2 le_rfl p
  have hsp : Continuous (H t) := continuousOn_univ.mp
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ => ⟨ht, mem_univ x⟩)
  exact hsp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem fixed_coordinate_hessian_real_energy
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0)) (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ ε ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => ∫ t in (splittingStart h ε 1)..(splittingEnd h ε 1),
        ∫ x, normSq0S (g n t) x 2 (hessTensorAt (g n t) (y n 0 t) x)
          ∂conjugateKernelMeasure (g n) (K n) h (p n) t) atTop (𝓝 0) := by
  intro K hy ε hε
  let D := closedStrongLineAdmissibleDefect δ
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  apply squeeze_zero' (Eventually.of_forall fun n =>
    intervalIntegral.integral_nonneg (splitting_time_order hε.1 hε.2 zero_lt_one).1.le
      (fun t _ => integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))) _ (by
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hD).div_const ε)
  filter_upwards [hy, hD.eventually (Iio_mem_nhds (half_pos hε.1))] with n hn hd
  let J := closedPoleSlab n h hh
  let a := -((n : ℝ) + 1)
  have ha : a < h := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J := { base.metric := g n }
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn ha (hg n)
  have hleft : a ∈ J.carrier := left_mem_Icc.mpr ha.le
  have hright : h ∈ J.carrier := right_mem_Icc.mpr ha.le
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
    (hg n).locallySmooth a hleft h hright ha.le
  have hwindow := closedStrongLineAdmissibleDefect_window hh δ n
  have hpos : 0 < D n := closedStrongLineAdmissibleDefect_pos δ n
  have hlt : D n < 1 := lt_trans hd (by linarith [hε.2])
  have hord := splitting_time_order (T := h) hpos hlt zero_lt_one
  have hstart := (hwindow (left_mem_Icc.mpr hord.1.le)).1
  have hend := (hwindow (right_mem_Icc.mpr hord.1.le)).2
  have hflow : Ioo (splittingStart h (D n) 1) (splittingEnd h (D n) 1) ⊆ J.regular :=
    Ioo_subset_Ioo hstart hend
  exact hn.hessian_energy_le_on_epsilon_band (S := S) hS hK
    ((hg n).locallySmooth a hleft h hright ha.le) hstart le_rfl hflow hwindow hpos hε hd.le
    zero_lt_one 0

set_option maxHeartbeats 800000 in
-- Keep the physical Bochner energy and the lower integral on the same kernel window.
/-- The genuine Hessian energy of any prescribed sequence of strong splitting
coordinates tends to zero on each fixed admissible band. -/
theorem closedStrongLine_fixed_coordinate_hessian_energy
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0)) (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ ε ∈ Ioo (0 : ℝ) 1, Tendsto (fun n =>
      ∫⁻ t in Icc (splittingStart h ε 1) (splittingEnd h ε 1),
      ∫⁻ x, ENNReal.ofReal (normSq0S (g n t) x 2 (hessTensorAt (g n t) (y n 0 t) x))
        ∂conjugateKernelMeasure (g n) (K n) h (p n) t) atTop (𝓝 0) := by
  intro K hy ε hε
  let D := closedStrongLineAdmissibleDefect δ
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  have hlim' := (ENNReal.continuous_ofReal.tendsto 0).comp
    (fixed_coordinate_hessian_real_energy hh g hg p hlim y hy ε hε)
  rw [ENNReal.ofReal_zero] at hlim'
  apply hlim'.congr'
  have hcont := closedStrongLine_eventually_continuous_defects hh g hg p hlim y hε hy
  filter_upwards [hcont, hD.eventually (Iio_mem_nhds hε.1)] with n hc hnε
  let a := -((n : ℝ)+1)
  have ha : a < h := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
    (hg n).locallySmooth a (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le
  let b := splittingStart h ε 1
  let c := splittingEnd h ε 1
  have hord := splitting_time_order (T := h) hε.1 hε.2 zero_lt_one
  have hin : Icc b c ⊆ Icc (splittingStart h (D n) 1) (splittingEnd h (D n) 1) :=
    Icc_subset_Icc (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (closedStrongLineAdmissibleDefect_pos δ n) hnε.le) (sq_nonneg _)) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hnε.le (sq_nonneg _)) _)
  have hj := hin.trans (closedStrongLineAdmissibleDefect_window hh δ n)
  exact closedKernel_ofReal_spacetime_energy hK
    ((hg n).locallySmooth a (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le)
    ha hord.1.le hj (p n) _ (fun t x => normSq0S_nonneg (g n t) x 2 _) hc.2

end RicciFlow.VolumeDichotomy
