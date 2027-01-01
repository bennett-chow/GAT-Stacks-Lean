/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelBandVariance
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.MetricFlow.StarDimension

/-! # Uniform square moments on original parabolic balls

The terminal ball is enlarged once to cover every positive age in the given
time band. The pointed Nash floor, its upper bound zero, and the variance
bound then control the uncentered potential for every pole in the ball.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On a fixed terminal window every admissible original pole and every pair
of times on a bounded band have the same full second-moment bound. -/
theorem ClosedNoncollapsedLimitPresentation.original_window_kernel_potential_square_bound
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    {a : ℝ} (ha : a < h) (R : ℝ≥0) :
    ∃ B : ℝ, ∀ᶠ i in atTop, ∀ (z : (P.poleRows (some i)).flow.SpaceTime),
      z ∈ (P.poleRows (some i)).flow.starBall (P.terminalRow i) R →
      ∀ s : ℝ, a ≤ s → s < (z.time : ℝ) →
        let g := P.metric i
        let K := heatKernelOverOfLocallySmooth g ordConnected_Icc (P.ricciFlow i).locallySmooth
        let μ := conjugateKernelMeasure g K z.time z.point.val s
        let f := kernelPotential g K s z.time z.point.val
        (∫ y, f y ^ 2 ∂μ) ≤ B := by
  let U := max (max 1 R) (Real.toNNReal (2 * Real.sqrt (h - a)))
  have hu : 1 ≤ U := (le_max_left 1 R).trans (le_max_left _ _)
  have hr : R ≤ U := (le_max_right 1 R).trans (le_max_left _ _)
  have age : 2 * Real.sqrt (h - a) ≤ (U : ℝ) := by
    have comp : Real.toNNReal (2 * Real.sqrt (h - a)) ≤ U := le_max_right _ _
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr comp)
  obtain ⟨Y, hY, floor⟩ := P.eventually_original_terminal_ball_nash_floor hu
  let n : ℝ := Module.finrank ℝ E
  refine ⟨n * (1 + h - a) + (Y + n / 2) ^ 2, ?_⟩
  have depth := (tendsto_natCast_atTop_atTop (R := ℝ)).comp P.depth_tendsto
  filter_upwards [P.original_band_kernel_potential_variance ha, floor,
    depth.eventually (eventually_ge_atTop (-a))] with i var lo left z hz s has hst
  intro g K μ f
  obtain ⟨hb, hfloor⟩ := lo
  have ht : (z.time : ℝ) ≤ h := z.time.2.2
  have large := starBall_mono (x := P.terminalRow i) hr hb hz
  rw [starBall_eq_parabolicBall hb] at large
  have hτ : 0 < (z.time : ℝ) - s := sub_pos.mpr hst
  have sqr := Real.sq_sqrt hτ.le
  have leU : Real.sqrt ((z.time : ℝ) - s) ≤ (U : ℝ) / 2 := by
    have hh' := Real.sqrt_le_sqrt (sub_le_sub ht has)
    linarith
  have low := hfloor z large (Real.sqrt ((z.time : ℝ) - s)) ⟨Real.sqrt_pos.2 hτ, leU⟩
  rw [sqr, sub_sub_cancel] at low
  let b := -((P.depth i : ℝ) + 1)
  change -a ≤ (P.depth i : ℝ) at left
  have hba : b ≤ a := by dsimp only [b]; linarith
  have hbh : b < h := hba.trans_lt ha
  have hl : b ∈ (closedPoleSlab (P.depth i) h hh).carrier := left_mem_Icc.mpr hbh.le
  have he : h ∈ (closedPoleSlab (P.depth i) h hh).carrier := right_mem_Icc.mpr hbh.le
  have ker := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    (P.ricciFlow i).locallySmooth b hl h he hbh.le
  let S := toSolutionOn g (closedPoleSlab (P.depth i) h hh)
  have sol : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hbh (P.ricciFlow i)
  have hi := pointedNashEntropy_nonpos S sol ker ((P.ricciFlow i).locallySmooth b hl h he hbh.le)
    ht (Ioo_subset_Ioo_right ht) (Icc_subset_Icc le_rfl ht)
    (τ := (z.time : ℝ) - s) ⟨hτ, sub_le_sub_left (hba.trans has) _⟩ z.point.val
  rw [sub_sub_cancel] at hi
  change pointedNashEntropy g K s z.time z.point.val ≤ 0 at hi
  change -Y ≤ pointedNashEntropy g K s z.time z.point.val at low
  have mean := pointedNashEntropy_eq_integral_potential ker (hba.trans has) hst ht z.point.val
  obtain ⟨prob, square, hv⟩ := var s z.time has hst ht z.point.val
  let : IsProbabilityMeasure μ := prob
  change pointedNashEntropy g K s z.time z.point.val = (∫ y, f y ∂μ) - n / 2 at mean
  have pos : 0 ≤ n := Nat.cast_nonneg _
  have bound : |∫ y, f y ∂μ| ≤ Y + n / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have v := ProbabilityTheory.variance_eq_sub square
  change ProbabilityTheory.variance f μ = (∫ y, f y ^ 2 ∂μ) - (∫ y, f y ∂μ) ^ 2 at v
  change ProbabilityTheory.variance f μ ≤ n * (1 + h - a) at hv
  have u := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at u
  linarith only [v, hv, u]

end RicciFlow.VolumeDichotomy
