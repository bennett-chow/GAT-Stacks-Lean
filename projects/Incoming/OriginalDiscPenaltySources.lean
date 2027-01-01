/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPenalty
import OriginalDiscMotionSources

/-! # Spatial comparison and radial stationarity -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Both tests at a single joint local maximum, prior to any
smallness estimate for the row or any lower bound on the penalty. -/
def nativeDiscSpaceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (f l u : E → ℝ) (x v : E) (ε : ℝ),
    IsOpen U → ContDiffOn ℝ 2 f U → ContDiffAt ℝ 2 l x → ContDiffAt ℝ 2 u x →
    (∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U) →
    let Q := fun p : E × E => nativeDiscMean (fun z : ℂ => f (p.1 + z • p.2)) - f p.1 -
      Real.exp (l p.1) * ‖p.2‖ ^ 2 - ε * u p.1
    IsLocalMax Q (x, v) →
    let α := nativeDiscRow l x
    let Z := Real.exp (l x) * ‖v‖ ^ 2
    let G := fun (z : ℂ) w => nativeDiscLevi f (x + z • v) w
    (∀ w : E, nativeDiscMean (fun z => G z (w - (z * α w) • v)) ≤
      G 0 w + Z * nativeDiscLevi l x w + ε * nativeDiscLevi u x w) ∧
    nativeDiscMean (fun z => (1 - ‖z‖ ^ 2) * G z v) = 2 * Z

private theorem max_pull {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Q : X → ℝ} {p : X} {q : Y} (h : IsLocalMax Q p) (j : Y → X)
    (hc : Continuous j) (he : j q = p) : IsLocalMax (fun y => Q (j y)) q := by
  subst p
  exact hc.continuousAt.eventually h

private theorem radial_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (a : ℝ) :
    HasDerivAt (fun s : ℝ => a * ‖s • v‖ ^ 2) (2 * (a * ‖v‖ ^ 2)) 1 := by
  have e : (fun s : ℝ => a * ‖s • v‖ ^ 2) = fun s : ℝ => (s * s) * (a * ‖v‖ ^ 2) := by
    funext s
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [e]
  have hi := hasDerivAt_id' (1 : ℝ)
  exact ((hi.mul hi).mul_const (a * ‖v‖ ^ 2)).congr_deriv (by ring)

/-- Use the joint maximum twice. Only the derivative in the
center test involves the chosen complex covector. -/
theorem native_disc_space : nativeDiscSpaceContract := by
  intro E _ _ U f l u x v ε ho hf hl hu hh Q hm α Z G
  constructor
  · let W := fun y => (1 - α (y - x)) • v
    let P := fun y => f y + Real.exp (l y) * ‖W y‖ ^ 2 + ε * u y
    have hx : x ∈ U := by simpa using hh 0 (mem_closedBall_self zero_le_one)
    obtain ⟨hc, hp⟩ := native_disc_penalty f l u x v ε
      (hf.contDiffAt (ho.mem_nhds hx)) hl hu
    have hq : IsLocalMax (fun y => nativeDiscMean (fun z : ℂ => f (y + z • W y)) - P y) x := by
      have h := max_pull (q := x) hm (fun y => (y, W y)) (by unfold W; fun_prop) (by simp [W])
      simpa only [Q, P, sub_add_eq_sub_sub] using h
    intro w
    have he := native_disc_contact U f P x v α ho hf hc hh hq w
    have hp' : nativeDiscLevi P x w =
        G 0 w + Z * nativeDiscLevi l x w + ε * nativeDiscLevi u x w := by
      simp only [G, zero_smul, add_zero]
      exact (hp w).2
    exact he.trans_eq hp'
  · let j := fun z : ℂ => x + z • v
    obtain ⟨δ, hδ, hi⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (ho.preimage (show Continuous j by unfold j; fun_prop)) (fun z hz => hh z hz)
    rw [thickening_closedBall hδ zero_le_one] at hi
    have hd := (native_disc_test f x v (δ + 1) (by linarith)
      (fun z hz => hf.contDiffAt (ho.mem_nhds (hi hz)))).1
    have h := max_pull (q := (1 : ℝ)) hm (fun s => (x, s • v)) (by fun_prop) (by simp)
    have hd' : HasDerivAt (fun s : ℝ => Q (x, s • v))
        (nativeDiscMean (fun z => (1 - ‖z‖ ^ 2) * G z v) - 2 * Z) 1 :=
      (hd.sub (radial_cost v (Real.exp (l x)))).sub_const (ε * u x)
    exact sub_eq_zero.mp (hd'.deriv.symm.trans h.deriv_eq_zero)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_space))

end DifferentialGeometry.PDE.RicciFlow
end
