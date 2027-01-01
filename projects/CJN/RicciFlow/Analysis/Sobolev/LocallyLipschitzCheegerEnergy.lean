/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.CheegerEnergyExhaustion
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Cheeger energy of locally Lipschitz functions

Local Lipschitz control on compact balls gives genuine bounded Lipschitz
extensions. Their local asymptotic slopes agree on interior observations.
The exact open-cover energy formula therefore bounds global Cheeger energy by
the raw asymptotic-slope integral for every locally Lipschitz L2 function,
without a global Lipschitz bound or finite total measure.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

/-- A locally Lipschitz L2 function has Cheeger energy at most its actual
squared asymptotic-slope integral, without a global Lipschitz or amplitude bound. -/
theorem cheegerEnergy_le_lipschitzPreEnergy_of_locallyLipschitz {μ : Measure X}
    {f : X → ℝ} (hf : LocallyLipschitz f) (hmem : MemLp f 2 μ) :
    cheegerEnergy μ (hmem.toLp f) ≤ lipschitzPreEnergy μ f := by
  classical
  let o : X := Classical.choice inferInstance
  rw [cheegerEnergy_eq_iSup_ball_restrict o]
  apply iSup_le
  intro n
  let S := closedBall o ((n : ℝ)+1)
  have hS : IsCompact S := isCompact_closedBall o _
  have ho : o ∈ S := mem_closedBall_self (by positivity)
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  let C : ℝ≥0 := ⟨|f o| + (K : ℝ) * ((n : ℝ)+1), by positivity⟩
  have hbound (x : S) : |f x| ≤ C := by
    have hh := hK.dist_le_mul x x.property o ho
    have hd : dist (x : X) o ≤ (n : ℝ)+1 := x.property
    have ht := abs_add_le (f x - f o) (f o)
    rw [sub_add_cancel] at ht
    change |f x-f o| ≤ (K:ℝ)*dist (x:X) o at hh
    change |f x| ≤ |f o| + (K:ℝ)*((n:ℝ)+1)
    nlinarith [mul_le_mul_of_nonneg_left hd K.coe_nonneg]
  obtain ⟨g, hg, hgC, hge⟩ :=
    RicciFlow.Analysis.Estimates.exists_bounded_lipschitz_approximation_of_additive_error
      ⟨o, ho⟩ (fun x : S => f x) K C (show (0 : ℝ) ≤ 0 by rfl)
      (fun x y => by
        simpa only [add_zero, Set.domRestrict, Subtype.dist_eq] using
          hK.to_restrict.le_add_mul x y) hbound
  let ψ : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous C
    (fun x => hgC x)
  have heq (x : X) (hx : x ∈ S) : ψ x = f x :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (hge ⟨x,hx⟩))
  have hball : ball o (n : ℝ) ⊆ S :=
    (ball_subset_closedBall).trans (closedBall_subset_closedBall (by linarith))
  have hae : (ψ : X → ℝ) =ᵐ[μ.restrict (ball o (n : ℝ))] f := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact heq x (hball hx)
  have hψ : MemLp ψ 2 (μ.restrict (ball o (n : ℝ))) :=
    (memLp_congr_ae hae).mpr (hmem.restrict _)
  have hclass : Lp.restrictL2 μ (ball o (n : ℝ)) (hmem.toLp f) = hψ.toLp ψ := by
    rw [Lp.restrictL2_toLp]
    apply Lp.ext
    filter_upwards [(hmem.restrict (ball o (n : ℝ))).coeFn_toLp, hψ.coeFn_toLp, hae]
      with x hx hy hz
    exact hx.trans (hz.symm.trans hy.symm)
  rw [hclass]
  apply (cheegerEnergy_le_lipschitzPreEnergy ψ hg hψ).trans
  unfold lipschitzPreEnergy
  apply mul_le_mul' le_rfl
  have hslope : (fun x => asymptoticLipschitz ψ x ^ 2) =ᵐ[μ.restrict (ball o (n : ℝ))]
      (fun x => asymptoticLipschitz f x ^ 2) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hnear : (ψ : X → ℝ) =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact heq y (hball hy)
    rw [asymptoticLipschitz_congr hnear]
  rw [lintegral_congr_ae hslope]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end MeasureTheory
