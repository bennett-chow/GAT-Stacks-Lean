/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarNashFloorOnTerminalBalls
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPastBuffer
import RicciFlow.Bamler.Entropy.NashUniform

/-! # A scale-invariant upper bound for all ordinary kernels on selfsimilar closed rows -/
noncomputable section
open RicciFlow.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.HeatKernelBootstrap
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On asymptotically selfsimilar four-dimensional sources, one coefficient
bounds every ordinary transition kernel by the inverse-square heat age.
The coefficient precedes the ball, the two spatial points and the heat age. -/
theorem original_one_coefficient_kernel_bound_on_all_terminal_balls
    (dim : Module.finrank ℝ E = 4) {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ≥0, 1 ≤ R → ∀ᶠ i in atTop,
      ∃ hb : (0 : ℝ) - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some i)).times,
        ∀ z : (P.poleRows (some i)).flow.SpaceTime,
          z ∈ (P.poleRows (some i)).flow.parabolicBall (P.terminalRow i) R hb →
          ∀ ρ ∈ Ioc (0 : ℝ) ((R : ℝ) / 2), ∀ w : N,
            P.originalKernel i z.point.val z.time w (z.time - ρ ^ 2) ≤ C / ρ ^ 4 := by
  obtain ⟨Y,_,budget⟩ := P.original_one_nash_budget_on_all_terminal_balls vanish good
  have coeff : 0 < kernelBound 4 2 := kernelBound_pos (by norm_num) (by norm_num)
  refine ⟨kernelBound 4 2 * Real.exp Y,mul_pos coeff (Real.exp_pos _),?_⟩
  intro R hr
  have depth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [budget R hr,depth.eventually (eventually_ge_atTop (2 * (R : ℝ)^2))]
    with i bound deep
  obtain ⟨hb,cap⟩ := bound
  refine ⟨hb,?_⟩
  intro z hz ρ hρ w
  let t : ℝ := z.time
  let s := t - ρ^2
  let a := -((P.depth i : ℝ) + 1)
  have positive : 0 < ρ ^ 2 := sq_pos_of_pos hρ.1
  have gap : t - s = ρ^2 := sub_sub_cancel _ _
  have prior : s < t := sub_lt_self _ positive
  have major := pow_le_pow_left₀ hρ.1.le hρ.2 2
  have time : 0 - (R : ℝ)^2 ≤ t := by
    have lower : (0 : ℝ) - ((R ^ 2 : ℝ≥0) : ℝ) ≤ (z.time : ℝ) := hz.1
    simpa only [NNReal.coe_pow] using lower
  have warm : t - s ≤ s - a := by
    dsimp only [s,a]
    nlinarith only [major,time,deep,sq_nonneg (R : ℝ)]
  have t0 : t ≤ 0 := z.time.2.2
  have asc : a < s := by linarith only [warm,prior]
  have first := (asc.trans prior).trans_le t0
  let S := toSolutionOn (P.metric i) (closedPoleSlab (P.depth i) 0 (le_refl 0))
  have flow : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn first (P.ricciFlow i)
  have smooth := (P.ricciFlow i).locallySmooth a (left_mem_Icc.mpr first.le) 0
    (right_mem_Icc.mpr first.le) first.le
  have floor (y : N) : -2 / (t-s) ≤ metricScalarAt (P.metric i s) y := by
    have sc := closedRicciFlow_scalar_floor_of_past_buffer (P.ricciFlow i)
      (by omega : 0 < Module.finrank ℝ E) prior t0 warm y
    simpa only [dim,Nat.cast_ofNat,show (4 : ℝ) / 2 = 2 by norm_num] using sc
  have estimate := kernel_le_entropy_normalized S flow (P.originalKernel_on_slab i) smooth
    (fun _ ht => ht) (fun _ ht => ht) asc.le prior t0 (by omega) _ floor z.point.val w
  have deficit : max 0 (-(-2 / (t-s)) * (t-s)) = 2 := by
    rw [neg_div,neg_neg,div_mul_cancel₀ _ (sub_ne_zero.mpr prior.ne')]
    norm_num
  have powAge : (t-s) ^ (((4 : ℕ) : ℝ) / 2) = ρ^4 := by
    rw [gap,show (((4 : ℕ) : ℝ) / 2) = 2 by norm_num,Real.rpow_two]
    ring
  have exponent : -pointedNashEntropy (P.metric i) (P.originalKernel i) s t z.point.val ≤ Y := by
    have floorAtPole : -Y ≤ pointedNashEntropy (P.metric i) (P.originalKernel i) s t z.point.val :=
      cap z hz ρ hρ
    linarith only [floorAtPole]
  have expBound := Real.exp_le_exp.mpr exponent
  simp only [S,toSolutionOn,SolutionOn.family_metric,dim,deficit,powAge] at estimate
  calc
    _ ≤ _ := estimate
    _ ≤ (kernelBound 4 2 / ρ ^ 4) * Real.exp Y :=
      mul_le_mul_of_nonneg_left expBound (div_nonneg coeff.le (by positivity))
    _ = _ := by ring

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
