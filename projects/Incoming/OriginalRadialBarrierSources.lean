/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeRadialBarrier
import OriginalNestedSchauderSources

/-! # A scale-independent bound for the mean drop -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- One estimate on twice the ball, normalized by the mass of the
original ball. The upper level bounds f throughout the larger ball. -/
def nativeIntegratedDropContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (f : E → ℝ) (x y z : E) (r R B : ℝ), 0 < r → 4 * r ≤ R → 0 ≤ B →
    ContinuousOn f (Metric.closedBall x R) → nativeStrictLines f (Metric.ball x R) →
    (∀ p ∈ Metric.closedBall x R, f p ≤ 0) →
    dist y x ≤ R / 2 → -B ≤ f y → z ∈ Metric.closedBall x r →
    IsMaxOn f (Metric.closedBall x r) z →
    let a := f z + 2 * (B + 1)
    (∀ w ∈ Metric.ball x (2 * r), f w ≤ a) ∧
    (∫ w in Metric.ball x (2 * r), a - f w ∂ρ) ≤
      2 * (B + 1) * 3 ^ Module.finrank ℝ E * ρ.real (Metric.ball x r)

open Metric

/-- Integrate from the maximizing point z. The larger ball around
z stays under the logarithmic barrier and contains the desired ball. -/
theorem native_integrated_drop : nativeIntegratedDropContract := by
  intro E _ _ _ _ _ ρ _ f x y z r R B hr hR hb hc ht hu hy ha hz hm a
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hzx := mem_closedBall.mp hz
  have hsmall : ball x (2 * r) ⊆ ball z (3 * r) := by
    intro p hp
    rw [mem_ball] at hp ⊢
    linarith only [hp, hzx, dist_triangle p x z, dist_comm x z]
  have hbig : closedBall z (3 * r) ⊆ closedBall x (4 * r) := by
    intro p hp
    rw [mem_closedBall] at hp ⊢
    linarith only [hp, hzx, dist_triangle p z x]
  have htop (p) (hp : p ∈ ball z (3 * r)) : f p ≤ a :=
    native_radial_barrier f x y z r R B hr hR hb hc ht hu hy ha hm p
      (hbig (ball_subset_closedBall hp))
  refine ⟨fun p hp => htop p (hsmall hp), ?_⟩
  have hc' := hc.mono (hbig.trans (closedBall_subset_closedBall hR))
  have ht' (p) (hp : p ∈ ball z (3 * r)) : p ∈ ball x R := by
    rw [mem_ball] at hp ⊢
    linarith only [hp, hzx, dist_triangle p z x, hR]
  have hmean := native_strict_ball ρ f z (3 * r) (by positivity) hc'
    (fun p hp => ht p (ht' p hp))
  have hi : IntegrableOn f (ball z (3 * r)) ρ :=
    (hc'.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hai : IntegrableOn (fun _ => a) (ball z (3 * r)) ρ :=
    integrableOn_const measure_ball_ne_top
  refine (setIntegral_mono_set (hai.sub hi)
    ((ae_restrict_mem measurableSet_ball).mono (fun p hp => sub_nonneg.mpr (htop p hp)))
    (ae_of_all _ fun _ hp => hsmall hp)).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub hai hi, setIntegral_const, smul_eq_mul]
  refine (sub_le_sub_left hmean _).trans_eq ?_
  rw [native_real_ball_scale ρ z x (by norm_num : (0 : ℝ) < 3) r]
  unfold a
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_integrated_drop))

end DifferentialGeometry.PDE.RicciFlow
end
