/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDistinguishedPotentialBoundsOriginalMoment
import RicciFlow.VolumeDichotomy.ClosedTerminalBallFromDistinguishedFirstMoment

/-! # Uniform pointed entropy on distinguished-potential sublevels of all original rows -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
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

/-- One terminal ball, one entropy floor and one tail suffice for all moving poles with
bounded distinguished potential on a physical time band and all positive test ages up to B. -/
theorem eventually_localize_original_potential_sublevel_and_bound_nash
    (dim : 2 ≤ Module.finrank ℝ E) (A B C : ℝ) :
    ∃ (R : ℝ≥0) (Y : ℝ), 1 ≤ R ∧ 0 < Y ∧ ∀ᶠ i in atTop,
      ∃ base : h - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some i)).times,
      ∀ z : (P.poleRows (some i)).flow.SpaceTime, (z.time : ℝ) ∈ Ico (h - A) h →
        kernelPotential (P.metric i) (P.originalKernel i) z.time h (P.pole i) z.point.val ≤ C →
        z ∈ (P.poleRows (some i)).flow.parabolicBall (P.terminalRow i) R base ∧
        ∀ age ∈ Ioc (0 : ℝ) B, -Y ≤ pointedNashEntropy (P.metric i) (P.originalKernel i)
          ((z.time : ℝ) - age) z.time z.point.val := by
  obtain ⟨D,moment⟩ := P.eventually_original_moment_on_distinguished_potential_sublevel dim A C
  let β : ℝ≥0 := ⟨Real.sqrt B,Real.sqrt_nonneg _⟩
  let R := D + A.toNNReal + 2 * β + 1
  have hR : 1 ≤ R := by dsimp only [R]; exact le_add_of_nonneg_left (by positivity)
  have cost : D < R := by
    dsimp only [R]
    linarith only [show (0 : ℝ≥0) ≤ A.toNNReal from bot_le,show (0 : ℝ≥0) ≤ β from bot_le]
  have beta : Real.sqrt B ≤ (R : ℝ) / 2 := by
    change (β : ℝ) ≤ ((D + A.toNNReal + 2 * β + 1 : ℝ≥0) : ℝ) / 2
    push_cast
    linarith only [NNReal.coe_nonneg D,NNReal.coe_nonneg A.toNNReal]
  have ageBound : A ≤ (R : ℝ) ^ 2 := by
    have ha : A.toNNReal ≤ R := by
      dsimp only [R]
      linarith only [show (0 : ℝ≥0) ≤ D from bot_le,show (0 : ℝ≥0) ≤ β from bot_le]
    have realBound : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact (Real.le_coe_toNNReal _).trans ((NNReal.coe_le_coe.mpr ha).trans (by nlinarith))
  obtain ⟨Y,pos,floor⟩ := P.eventually_original_terminal_ball_nash_floor hR
  refine ⟨R,Y,hR,pos,?_⟩
  filter_upwards [floor,moment] with i raw cap
  obtain ⟨base,all⟩ := raw
  refine ⟨base,?_⟩
  intro z hz potential
  have le : z.time ≤ (P.terminalRow i).time := hz.2.le
  have early : h - (R ^ 2 : ℝ≥0) ≤ (z.time : ℝ) := by
    rw [NNReal.coe_pow]
    linarith only [ageBound,hz.1]
  have inside := closed_mem_terminal_parabolicBall_of_first_moment (P.poleRows (some i)).flow
    (P.terminalRow i) z le R base early ((cap z le hz potential).trans_lt
      (ENNReal.coe_lt_coe.mpr cost))
  refine ⟨inside,?_⟩
  intro age hr
  have result := all z inside (Real.sqrt age)
    ⟨Real.sqrt_pos.mpr hr.1,(Real.sqrt_le_sqrt hr.2).trans beta⟩
  simpa only [Real.sq_sqrt hr.1.le] using result

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
