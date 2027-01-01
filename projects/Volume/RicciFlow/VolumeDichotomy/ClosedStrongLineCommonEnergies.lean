/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineGramEnergy
import RicciFlow.VolumeDichotomy.ClosedStrongLineDefectContinuity

/-! # Both defects vanish for one sequence of original strong coordinates

The Hessian estimate from the Bochner identity is a real interval
integral. Its integrability is proved on each fixed interior band before
passing to the nonnegative energy used in the chartwise Fatou argument.
-/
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
private theorem ofReal_conjugate_energy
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

set_option maxHeartbeats 600000 in
-- Unifying the integrals uses the same evolving kernel at all times of the fixed band.
/-- Fix the source coordinate on each row once. Both of its nonnegative
spacetime energies tend to zero on every fixed interior band, against
the actual conjugate probability of that row. -/
theorem closedStrongLine_exists_common_coordinates_vanishing_energies
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStronglySplit (g n) (K n) h (δ n) 1 (p n) 1) →
    ∃ y : ℕ → Fin 1 → ℝ → N → ℝ,
      (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
        (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1,
        Tendsto (fun n => splittingGramError (g n) (K n) h ε 1 (p n) (y n) 0 0)
          atTop (𝓝 0) ∧
        Tendsto (fun n => ∫⁻ t in Icc (splittingStart h ε 1) (splittingEnd h ε 1),
          ∫⁻ x, ENNReal.ofReal (normSq0S (g n t) x 2 (hessTensorAt (g n t) (y n 0 t) x))
            ∂conjugateKernelMeasure (g n) (K n) h (p n) t) atTop (𝓝 0) := by
  intro K hs
  obtain ⟨y, hy, hHess⟩ := closedStrongLine_exists_coordinates_hessian_energy_tendsto hh g hg p
    hδ hlim hs
  refine ⟨y,hy,?_⟩
  intro ε hε
  let D := closedStrongLineAdmissibleDefect δ
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  have hpD : ∀ᶠ n in atTop, 0 < D n :=
    Eventually.of_forall (closedStrongLineAdmissibleDefect_pos δ)
  refine ⟨strongSplitting_gramError_tendsto_on_fixed_band g K p hpD hD y hy hε.1 0 0, ?_⟩
  have hlim' := (ENNReal.continuous_ofReal.tendsto 0).comp (hHess ε hε)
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
  exact ofReal_conjugate_energy hK
    ((hg n).locallySmooth a (left_mem_Icc.mpr ha.le) h (right_mem_Icc.mpr ha.le) ha.le)
    ha hord.1.le hj (p n) _ (fun t x => normSq0S_nonneg (g n t) x 2 _) hc.2

end RicciFlow.VolumeDichotomy
