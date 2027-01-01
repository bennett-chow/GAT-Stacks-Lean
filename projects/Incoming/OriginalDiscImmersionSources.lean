/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscImmersion
import OriginalDiscJacobianChangeSources

/-! # Disc evolution in the fixed central frame -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Time data and local volume equation before changing
coordinates. No equation in a normalized frame is assumed. -/
def nativeDiscLocalFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f D : ℝ → E → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (U : Set E) (t : ℝ) : Prop :=
  (∃ I : Set ℝ, IsOpen I ∧ t ∈ I ∧
    ContinuousOn (Function.uncurry f) (I ×ˢ U) ∧
    ContinuousOn (Function.uncurry D) (I ×ˢ U) ∧
    ∀ r ∈ I, ∀ p ∈ U, HasDerivAt (fun l => f l p) (D r p) r) ∧
  ∃ h : E → ℝ, ∀ p ∈ U,
    (∀ v w, G p v w = G p w v) ∧ (∀ v, v ≠ 0 → 0 < G p v v) ∧
    ContDiffAt ℝ 2 h p ∧ (∀ v, nativeDiscLevi h p v = 0) ∧
    D t p = Real.log (Matrix.of (fun i j => G p (a i) (a j))).det + h p

/-- Pull the same evolving potential through one analytic
branch. The time neighborhood is common to the entire disc. -/
def nativeDiscBranchEvolutionContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Z : E → E) (s : E → ℂ) (b : E → E) (U : Set E)
    (f D : ℝ → E → ℝ) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (a e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x v : E) (r t : ℝ),
    let W := ball x (2 * r)
    nativeDiscSectionBranch Z s b W → MapsTo Z W U →
    nativeDiscLocalFlow f D G a U t → ‖v‖ ≤ r → 0 < r →
    let w := fun z : ℂ => x + z • v
    let K := fun z => fderiv ℂ Z (w z)
    let H := fun z => Matrix.of (fun i j => G (Z (w z)) (K z (e i)) (K z (e j)))
    nativeDiscEvolution (fun l z => f l (Z (w z))) (fun l z => D l (Z (w z))) t
      (fun z => Real.log (H z).det)

/-- Transport the same derivative on one clock interval.
Obtain a harmonic remainder on a strictly larger disc before
restricting the equation to the closed unit disc. -/
theorem native_disc_branch_evolution : nativeDiscBranchEvolutionContract := by
  intro E _ _ _ Z s b U f D G a e x v r t W hz hm hflow hv hr w K H
  obtain ⟨⟨I, ho, ht, hf, hd, hder⟩, h, hh⟩ := hflow
  have hW : MapsTo w (ball 0 (3 / 2)) W := by
    intro z h
    have hn : ‖z‖ < 3 / 2 := by simpa only [mem_ball, dist_zero_right] using h
    change dist (x + z • v) x < 2 * r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hn]) hr)
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) (by norm_num : (1 : ℝ) < 3 / 2)
  have hc : Continuous w := by unfold w; fun_prop
  constructor
  · have hc' := (hz.2.1.continuousOn.comp hc.continuousOn (hW.mono_left hsub))
    have hp := (continuous_id.continuousOn (s := I)).prodMap hc'
    have hmap : MapsTo (Prod.map id (Z ∘ w)) (I ×ˢ closedBall 0 1) (I ×ˢ U) :=
      fun _ p => ⟨p.1, hm (hW (hsub p.2))⟩
    exact ⟨I, ho, ht, hf.comp hp hmap, hd.comp hp hmap,
      fun l hl z h => hder l hl _ (hm (hW (hsub h)))⟩
  · let u := fun y => h (Z y) + (-4) * Real.log ‖(fderiv ℂ Z y).det‖ +
      -Real.log ((a.toMatrix e).det ^ 2)
    have hu (z : ℂ) (hball : z ∈ ball (0 : ℂ) (3 / 2)) :
        ContDiffAt ℝ 2 u (w z) ∧ D t (Z (w z)) = Real.log (H z).det + u (w z) ∧
        nativeDiscLevi u (w z) v = 0 := by
      have hw := hW hball
      obtain ⟨hs, hpos, hc₂, hzero, he⟩ := hh _ (hm hw)
      have hp := (native_disc_frame a (G (Z (w z))) hs hpos 0 0 0).1.det_pos
      have hn := (native_disc_immersion Z s b W hz _ hw).2
      obtain ⟨_, h₁, h₂, h₃⟩ := native_disc_log_volume a e Z h (w z)
        (G (Z (w z))) (hz.2.1 _ hw) hc₂ hn hp.ne'
      exact ⟨h₁, he.trans h₂, (h₃ v).trans (hzero _)⟩
    refine ⟨u ∘ w, 3 / 2, by norm_num, ?_, ?_⟩
    · exact fun z hz' => (native_disc_metric u x v z (hu z hz').1).1.contDiffWithinAt
    · intro z hz'
      obtain ⟨h₁, h₂, h₃⟩ := hu z (hsub hz')
      exact ⟨h₂, (native_disc_metric u x v z h₁).2.trans (by rw [h₃, mul_zero])⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_branch_evolution))

end DifferentialGeometry.PDE.RicciFlow
end
