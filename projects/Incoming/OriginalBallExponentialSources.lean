/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallExponential
import OriginalDropCoverSources

/-! # Uniform local exponential integrability -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The two constants depend on dimension and anchor height alone.
Neither the location of the anchor nor the radius is prescribed. -/
def nativeAnchoredExponentialContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (B : ℝ), 0 ≤ B → ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (u : E → ℝ) (c y : E) (b : ℝ), 0 < b → ContinuousOn u (closedBall c (10 * b)) →
    nativeStrictLines u (ball c (10 * b)) → (∀ p ∈ closedBall c (10 * b), u p ≤ 0) →
    y ∈ closedBall c b → -B ≤ u y →
    (∫ w in ball c b, Real.exp (-u w / K) ∂ρ) ≤ C * ρ.real (ball c b)

/-- Work on balls whose doubled radius fits the center margin.
The anchor then belongs to the inner half of each comparison ball. -/
theorem native_anchored_exponential : nativeAnchoredExponentialContract := by
  intro E _ _ _ _ _ ρ _ B hb
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let d := Module.finrank ℝ E
  let D := 2 * (B + 1) * 3 ^ d
  have hd : 0 ≤ D := by unfold D; positivity
  let K := 1 + D * 8 ^ d + 2 * (Real.exp 1 * 4 ^ d * D)
  have hk : 0 < K := by unfold K; positivity
  have h₈ : D * 8 ^ d < K := by
    unfold K
    linarith only [show 0 ≤ Real.exp 1 * 4 ^ d * D by positivity]
  have h₄ : Real.exp 1 * 4 ^ d * D ≤ K / 2 := by
    unfold K
    linarith only [show 0 ≤ D * 8 ^ d by positivity]
  refine ⟨K, Real.exp (B / K) * (2 * Real.exp 2), hk, by positivity, ?_⟩
  intro u c y b hpos hc ht hu hy ha
  have hsmall := hc.mono (closedBall_subset_closedBall (show 2 * b ≤ 10 * b by linarith))
  have himp (S : ℝ) (hs : 0 ≤ S) (hS : nativeBallExpBound ρ u c b K S) :
      nativeBallExpBound ρ u c b K (Real.exp 2 + S / 2) := by
    intro x r hr hx z hz
    have hrb : r ≤ b := by linarith only [hx, dist_nonneg (x := x) (y := c)]
    have hR : 4 * r ≤ 8 * b := by linarith
    have h₁ : closedBall x (8 * b) ⊆ closedBall c (10 * b) := by
      intro p hp
      rw [mem_closedBall] at hp ⊢
      linarith only [hp, hx, hr, dist_triangle p x c]
    have h₂ : ball x (8 * b) ⊆ ball c (10 * b) := by
      intro p hp
      rw [mem_ball] at hp ⊢
      linarith only [hp, hx, hr, dist_triangle p x c]
    have hyx : dist y x ≤ 8 * b / 2 := by
      linarith only [mem_closedBall.mp hy, hx, hr, hpos, dist_comm x c, dist_triangle y c x]
    have hc' := hc.mono h₁
    have hc₂ := hc'.mono (closedBall_subset_closedBall (show 2 * r ≤ 8 * b by linarith))
    obtain ⟨v, hv, hm⟩ := (isCompact_closedBall x r).exists_isMaxOn
      (nonempty_closedBall.mpr hr.le)
      (hc'.mono (closedBall_subset_closedBall (by linarith)))
    let a := u v + 2 * (B + 1)
    let F := fun w => a - u w
    obtain ⟨htop, hcost⟩ := native_integrated_drop ρ u x y v r (8 * b) B hr hR hb hc'
      (fun p hp => ht p (h₂ hp)) (fun p hp => hu p (h₁ hp)) hyx ha hv hm
    have hlocal (p) (hp : p ∈ closedBall x r) (s : ℝ) (hs : 0 < s) (ht : s ≤ r / 2)
        (q) (hq : q ∈ closedBall p s) :
        (∫ w in ball p s, Real.exp ((F w - F q) / K) ∂ρ) ≤ S * ρ.real (ball p s) := by
      have hh : dist p c + 2 * s ≤ 2 * b := by
        linarith only [mem_closedBall.mp hp, ht, hx, dist_triangle p x c]
      simp only [F, sub_sub_sub_cancel_left]
      exact hS p s hs hh q hq
    have hfit := native_exponential_cover ρ F x r K D S hr hk hd hs h₈ h₄
      (continuousOn_const.sub hc₂) (fun w hw => sub_nonneg.mpr (htop w hw)) hcost hlocal
    have hint (l : ℝ) : IntegrableOn (fun w => Real.exp ((l - u w) / K)) (ball x r) ρ := by
      have hcont := Real.continuous_exp.comp_continuousOn
        (((continuousOn_const (c := l)).sub hc₂).div_const K)
      exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    refine le_trans (setIntegral_mono_on (hint (u z)) (hint a) measurableSet_ball ?_) hfit
    intro w _
    have hm' : u z ≤ u v := hm hz
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sub_le_sub (show u z ≤ a by unfold a; linarith) le_rfl) hk.le)
  have hfinal := native_ball_exponential ρ u c b K hk hsmall himp c b hpos
    (by simp) y hy
  have he : (fun w => Real.exp (-u w / K)) =
      fun w => Real.exp (-u y / K) * Real.exp ((u y - u w) / K) := by
    funext w
    rw [← Real.exp_add, show -u y / K + (u y - u w) / K = -u w / K by ring]
  rw [he, integral_const_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hfinal (Real.exp_pos _).le).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [ha]) hk.le))
    (mul_nonneg (by positivity) measureReal_nonneg)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_anchored_exponential))

end DifferentialGeometry.PDE.RicciFlow
end
