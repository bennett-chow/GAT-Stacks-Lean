/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofEstimates

/-! Passage from the regular energy identities to the actual uniform middle-space limit. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Strong convergence of both graph factors and uniform convergence of the middle-space
curves give the exact energy identity on every oriented interval. -/
theorem energy_limit_producer : EnergyLimitContract V W := by
  intro ι T hT u w v U hv hg huni a b ha hb
  let g : ℕ → timeL2 (V →L[ℝ] ℝ) T :=
    fun n => (massOnV V W ι).compLpL 2 (timeMeasure T) (v n).deriv
  have hp := product_limit_producer V T g (fun n => (v n).toFunL2) w.deriv u hg hv
  have hint := interval_limit_producer T hT
    (fun n t => g n t ((v n).toFunL2 t)) (fun t => w.deriv t (u t))
    (fun n => dual_pair_integrable V T (g n) (v n).toFunL2)
    (dual_pair_integrable V T w.deriv u) hp a b ha hb
  have hleft : Tendsto (fun n => ‖ι ((v n).toFun b)‖ ^ 2 - ‖ι ((v n).toFun a)‖ ^ 2)
      atTop (𝓝 (‖U b‖ ^ 2 - ‖U a‖ ^ 2)) :=
    ((huni.tendsto_at hb).norm.pow 2).sub ((huni.tendsto_at ha).norm.pow 2)
  have hright : Tendsto (fun n => 2 * ∫ t in a..b, g n t ((v n).toFunL2 t))
      atTop (𝓝 (2 * ∫ t in a..b, w.deriv t (u t))) :=
    tendsto_const_nhds.mul hint
  have heq : (fun n => ‖ι ((v n).toFun b)‖ ^ 2 - ‖ι ((v n).toFun a)‖ ^ 2) =
      (fun n => 2 * ∫ t in a..b, g n t ((v n).toFunL2 t)) := by
    funext n
    exact regular_energy_L2 V W ι T (v n) ha hb
  refine ⟨(IntegrableOn.mono_set (dual_pair_integrable V T w.deriv u)
    (uIcc_subset_Icc ha hb)).intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end Pro.HilbertTriple
