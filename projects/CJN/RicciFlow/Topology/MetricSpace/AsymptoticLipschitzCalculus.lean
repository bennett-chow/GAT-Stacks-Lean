/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitz
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Group.Real

/-! Locality, subadditivity and Lipschitz postcomposition for the actual
asymptotic Lipschitz constant. All statements allow infinite local slopes. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

theorem asymptoticLipschitz_comp_le {ψ : ℝ → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (f : X → ℝ) (x : X) :
    asymptoticLipschitz (ψ ∘ f) x ≤ (K : ℝ≥0∞) * asymptoticLipschitz f x := by
  by_cases hK : K = 0
  · subst K
    have hcomp : LipschitzWith 0 (ψ ∘ f) := LipschitzWith.of_dist_le_mul fun y z => by
      simpa only [Function.comp_apply, NNReal.coe_zero, zero_mul] using hψ.dist_le_mul (f y) (f z)
    simpa only [ENNReal.coe_zero, zero_mul] using asymptoticLipschitz_le hcomp x
  · have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
    conv_rhs => unfold asymptoticLipschitz
    simp_rw [ENNReal.mul_iInf_of_ne hK' ENNReal.coe_ne_top]
    refine le_iInf fun r => le_iInf fun hr => le_iInf fun L => le_iInf fun hL => ?_
    simpa only [ENNReal.coe_mul] using
      asymptoticLipschitz_le_of_lipschitzOn hr (hψ.comp_lipschitzOnWith hL)

theorem asymptoticLipschitz_add_le (f g : X → ℝ) (x : X) :
    asymptoticLipschitz (fun y => f y + g y) x ≤
      asymptoticLipschitz f x + asymptoticLipschitz g x := by
  conv_rhs => unfold asymptoticLipschitz
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun r => le_iInf fun hr => le_iInf fun K => le_iInf fun hK =>
    le_iInf fun s => le_iInf fun hs => le_iInf fun L => le_iInf fun hL => ?_
  have hf : LipschitzOnWith K f (ball x (min r s)) := hK.mono (ball_subset_ball (min_le_left r s))
  have hg : LipschitzOnWith L g (ball x (min r s)) := hL.mono (ball_subset_ball (min_le_right r s))
  have hfg : LipschitzOnWith (K + L) (fun y => f y + g y) (ball x (min r s)) := hf.add hg
  simpa only [ENNReal.coe_add] using asymptoticLipschitz_le_of_lipschitzOn (lt_min hr hs) hfg

theorem asymptoticLipschitz_congr {f g : X → ℝ} {x : X}
    (hfg : f =ᶠ[𝓝 x] g) : asymptoticLipschitz f x = asymptoticLipschitz g x := by
  suffices h : ∀ (f g : X → ℝ), f =ᶠ[𝓝 x] g →
      asymptoticLipschitz g x ≤ asymptoticLipschitz f x from
    le_antisymm (h g f hfg.symm) (h f g hfg)
  intro f g hfg
  obtain ⟨ε, hε, heq⟩ := Metric.eventually_nhds_iff.mp hfg
  conv_rhs => unfold asymptoticLipschitz
  refine le_iInf fun r => le_iInf fun hr => le_iInf fun K => le_iInf fun hK => ?_
  have hg : LipschitzOnWith K g (ball x (min r ε)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hey : f y = g y := heq (hy.trans_le (min_le_right r ε))
    have hez : f z = g z := heq (hz.trans_le (min_le_right r ε))
    rw [← hey, ← hez]
    exact hK.dist_le_mul y (hy.trans_le (min_le_left r ε)) z (hz.trans_le (min_le_left r ε))
  exact asymptoticLipschitz_le_of_lipschitzOn (lt_min hr hε) hg
end Metric
