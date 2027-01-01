/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTransfer
import OriginalDiscMaximumSources

/-! # Global projected metric estimate from local geometric data -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A choice of local representatives on the projected sheets.
An overlap need only differ by a harmonic function on the disc. -/
def nativeDiscProjectedContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : X → ℝ) (u : ℝ → X → ℝ) (y : X → E) (I : X → E → X)
    (f : X → ℝ → E → ℝ) (K A b M C L d : ℝ),
    let m := Module.finrank ℝ E
    let W := fun x t p v => nativeDiscMean (fun z : ℂ => f x t (p + z • v)) - f x t p
    let V := fun t x => W x t (y x)
    nativeDiscFamily R V u m K A b M → 0 ≤ L →
    nativeDiscChoices m K A b (C * (L * m) ^ (m - 1)) M d →
    (∀ x, ContinuousAt (I x) (y x) ∧ I x (y x) = x) →
    (∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ < R x →
      nativeDiscChartData (f x) (fun s p => u s (I x p)) (y x) v t C L d) →
    (∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ < R x → ∀ᶠ p : E × E in 𝓝 (y x, v),
      ContinuousOn (fun z : ℂ => f x t (p.1 + z • p.2)) (closedBall 0 1) ∧
      ∃ (h : ℂ → ℝ) (r : ℝ), 1 < r ∧ ContDiffOn ℝ 2 h (ball 0 r) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1,
          f (I x p.1) t (y (I x p.1) + z • p.2) = f x t (p.1 + z • p.2) + h z ∧
          fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I = 0) →
    ∀ t ∈ Ioc 0 b, ∀ x, let B := Real.exp (nativeDiscLogWeight u K m A t x)
      (∀ v, ‖v‖ ≤ R x → V t x v ≤ B * ‖v‖ ^ 2) ∧
      ∀ w, nativeDiscLevi (f x t) (y x) w ≤ 4 * B * ‖w‖ ^ 2

open private mean_congr_closed from OriginalDiscMetricSources

private theorem harmonic_change (a b h : ℂ → ℝ) (r : ℝ)
    (hb : ContinuousOn b (closedBall 0 1)) (hr : 1 < r)
    (hh : ContDiffOn ℝ 2 h (ball 0 r))
    (he : ∀ z ∈ closedBall (0 : ℂ) 1, a z = b z + h z ∧
      fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I = 0) :
    nativeDiscMean a - a 0 = nativeDiscMean b - b 0 := by
  have hf := (native_disc_comparison h r hr hh).2 (fun z hz => (he z hz).2)
  have hc := hh.continuousOn.mono (closedBall_subset_ball hr)
  have hm : nativeDiscMean a = nativeDiscMean (fun z => b z + h z) :=
    mean_congr_closed (fun z hz => (he z hz).1)
  rw [hm, native_disc_rules.2.2.1 _ _ hb hc, hf, (he 0 (mem_closedBall_self zero_le_one)).1]
  ring

private theorem exclude_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (f u : ℝ → E → ℝ) (y v : E) (t ε K A b M C L d : ℝ)
    (h : nativeDiscChartData f u y v t C L d)
    (ht : t ∈ Ioc (0 : ℝ) b) (hx : 1 ≤ u t y) (he : ε ∈ Icc (0 : ℝ) 1)
    (hl : 0 ≤ L) :
    let m := Module.finrank ℝ E
    let W := fun s (p w : E) => nativeDiscMean (fun z : ℂ => f s (p + z • w)) - f s p
    let P := nativeDiscValue W u m K A ε
    nativeDiscChoices m K A b (C * (L * m) ^ (m - 1)) M d →
    W t y v ≤ M → IsLocalMax (P t) (y, v) →
    IsLocalMaxOn (fun s => P s (y, v)) (Iic t) t → P t (y, v) ≤ 0 := by
  intro m W P hk hM hm ht'
  obtain ⟨U, e, D, G, du, ho, hf, hu, hU, hc, hp, h0, heq, hd, hP, hv, hR⟩ := h
  exact native_disc_exclude e U f u D G y v t du ε K A b C M L d ho hf hu hU hc hp
    h0 heq hd ht hx he hP hv hl hk hR hM hm ht'

/-- Work over an arbitrary center. The overlap calculation is needed
only near the center-vector pair that might maximize the penalty. -/
theorem native_disc_projected : nativeDiscProjectedContract := by
  intro X E _ _ _ _ _ R u y I f K A b M C L d m W V hf hl hk hi hd ho
  have hex (ε : ℝ) (he : ε ∈ Ioc (0 : ℝ) 1) :
      let Q := nativeDiscValue V u m K A ε
      ∀ t ∈ Ioc 0 b, ∀ x v, ‖v‖ < R x → IsLocalMax (Q t) (x, v) →
        IsLocalMaxOn (fun s => Q s (x, v)) (Iic t) t → Q t (x, v) ≤ 0 := by
    intro Q t ht x v hv hm ht'
    have heq : ∀ᶠ p : E × E in 𝓝 (y x, v), V t (I x p.1) p.2 = W x t p.1 p.2 := by
      filter_upwards [ho t ht x v hv] with p hp
      obtain ⟨hc, h, r, hr, hh, hz⟩ := hp
      have hmean := harmonic_change (fun z => f (I x p.1) t (y (I x p.1) + z • p.2))
        (fun z => f x t (p.1 + z • p.2)) h r hc hr hh hz
      simp only [zero_smul, add_zero] at hmean
      exact hmean
    obtain ⟨hval, hs, htime⟩ := native_disc_transfer V (W x) u (I x) x (y x) v m K A ε t
      (hi x).1 (hi x).2 heq (fun _ => rfl) hm ht'
    have hx : 1 ≤ u t (I x (y x)) := hf.2.2.2.2.2.2.1 t ht _
    have hM : V t x v ≤ M := hf.2.2.2.2.2.2.2.2.2.2.1 t ht x v hv.le
    exact hval.symm.trans_le (exclude_local (f x) (fun s p => u s (I x p)) (y x) v
      t ε K A b M C L d (hd t ht x v hv) ht hx ⟨he.1.le, he.2⟩ hl hk hM hs htime)
  intro t ht x B
  obtain ⟨hV, hG⟩ := native_disc_defect R V u m K A b M hf hex t ht x
  have hx : ‖(0 : E)‖ < R x := by rw [norm_zero]; exact (hf.2.2.2.2.1 x).1
  obtain ⟨U, _, _, _, _, hU, hc, _, hh, _⟩ := hd t ht x 0 hx
  have hy : y x ∈ U := by simpa using hh 0 (mem_closedBall_self zero_le_one)
  exact ⟨hV, hG (f x t) (y x) (hc.contDiffAt (hU.mem_nhds hy)) (Eventually.of_forall fun _ => rfl)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projected))

end DifferentialGeometry.PDE.RicciFlow
end
