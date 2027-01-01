/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPower
import OriginalDiscScaleSources

/-! # Exclusion of a positive moving-disc maximum -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The constants are given before taking a maximum. N controls
the squared volume ratio, and R controls chart distortion.
The half bound and the upper metric estimate are conclusions
inside the proof. -/
def nativeDiscExclusionContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (U : Set E) (f u : ℝ → E → ℝ) (D : ℝ → ℂ → ℝ) (G : ℂ → E →L[ℝ] E →L[ℝ] ℝ)
    (x v : E) (t du ε K A b C M L d : ℝ),
    IsOpen U → ContDiffOn ℝ 2 (f t) U → ContDiffAt ℝ 2 (u t) x →
    (∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U) →
    ContinuousOn G (closedBall 0 1) →
    (∀ z ∈ closedBall (0 : ℂ) 1, (∀ a b, G z a b = G z b a) ∧
      (∀ a, a ≠ 0 → 0 < G z a a) ∧ ∀ w, G z w w = nativeDiscLevi (f t) (x + z • v) w) →
    let H := fun z => Matrix.of (fun i j => G z (e i) (e j))
    H 0 = 1 →
    nativeDiscEvolution (fun s z => f s (x + z • v)) D t (fun z => Real.log (H z).det) →
    HasDerivAt (fun s => u s x) du t →
    t ∈ Ioc (0 : ℝ) b → 1 ≤ u t x → ε ∈ Icc (0 : ℝ) 1 →
    let m := Module.finrank ℝ E
    let P := du - ∑ i, nativeDiscLevi (u t) x (e i)
    0 ≤ P → nativeDiscLevi (u t) x v ≤ G 0 v v →
    0 ≤ L → nativeDiscChoices m K A b (C * (L * m) ^ (m - 1)) M d →
    (∃ (h : E →L[ℝ] E →L[ℝ] ℝ) (N R : ℝ),
      (∀ a b, h a b = h b a) ∧ (∀ a, a ≠ 0 → 0 < h a a) ∧
      (∑ i, h (e i) (e i)) ≤ L * P ∧ 0 ≤ N ∧
      1 ≤ N * (Matrix.of (fun i j => h (e i) (e j))).det ∧
      (∀ w, h w w ≤ R * ‖w‖ ^ 2) ∧ N * R ≤ C * Real.exp (d * u t x)) →
    nativeDiscMean (fun z : ℂ => f t (x + z • v)) - f t x ≤ M →
    let l := nativeDiscLogWeight u K m A
    let Q := fun s (p : E × E) => nativeDiscMean (fun z : ℂ => f s (p.1 + z • p.2)) - f s p.1 -
      Real.exp (l s p.1) * ‖p.2‖ ^ 2 - ε * u s p.1
    IsLocalMax (Q t) (x, v) → IsLocalMaxOn (fun s => Q s (x, v)) (Iic t) t →
    Q t (x, v) ≤ 0

private theorem contact_scale (t P S L A m : ℝ) (ht : 0 < t) (hp : 0 ≤ P)
    (hl : 0 ≤ L) (ha : 2 ≤ A) (hs : S ≤ L * P) (hb : A * P ≤ m / t) :
    t * S ≤ L * m := by
  have hu := (le_mul_of_one_le_left hp (show 1 ≤ A by linarith)).trans hb
  have hv := (le_div_iff₀ ht).mp hu
  exact (mul_le_mul_of_nonneg_left hs ht.le).trans (by
    rw [mul_left_comm, mul_comm t]
    exact mul_le_mul_of_nonneg_left hv hl)

private theorem contact_metric (m : ℕ) (t L C N R E r g : ℝ) (hl : 0 ≤ L) (hr : 0 ≤ r)
    (h : N * R ≤ C * E)
    (hg : t ^ (m - 1) * g ≤ N * (L * m) ^ (m - 1) * R * r) :
    t ^ (m - 1) * g ≤ C * (L * m) ^ (m - 1) * E * r := by
  apply hg.trans
  rw [mul_right_comm N, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) hr

/-- The maximum principle argument on the projected chart.
No lower estimate for the moving Jacobian is used in the time step. -/
theorem native_disc_exclude : nativeDiscExclusionContract := by
  intro E _ _ _ e U f u D G x v t du ε K A b C M L d ho hf hu hh hc hp H h0 he hd ht hx hε
    m P hP hb hL hk href hM l Q hm hm'
  by_contra! hpos
  let Z := Real.exp (l t x) * ‖v‖ ^ 2
  have heps : 0 ≤ ε * u t x := mul_nonneg hε.1 (zero_le_one.trans hx)
  have hz : Z < nativeDiscMean (fun z : ℂ => f t (x + z • v)) - f t x :=
    sub_pos.mp (heps.trans_lt (sub_pos.mp hpos))
  have hv : v ≠ 0 := by
    intro hv
    simp [Z, hv, native_disc_rules.1] at hz
  have hA := hk.2.2.1
  have ha : 0 < A := by linarith
  obtain ⟨hS, hrow⟩ := native_disc_row_bound e U f u D G x v t du ε K m A
    ho hf hu hh hc hp h0 he hd ht.1 ha hx hε.1 hv hP hm hm'
  obtain ⟨h, N, R, hs, hhp, htr, hn, hdet, hR, hNR⟩ := href
  have hsc := contact_scale t P _ L A m ht.1 hP hL hA htr hS
  have hcen := native_disc_center e (G 0) h h0 hs hhp t (L * m) N R ht.1 hn hdet hsc hR v
  have hg := contact_metric m t L C N R _ _ _ hL (sq_nonneg ‖v‖) hNR hcen
  have hZ : Z ≤ M := hz.le.trans hM
  obtain ⟨hhalf, hlarge⟩ := native_disc_power m K A b _ M d hk t (u t x) (‖v‖ ^ 2)
    (G 0 v v) ‖nativeDiscRow (l t) x v‖ ht.1 ht.2 hx (sq_pos_of_pos (norm_pos_iff.mpr hv))
    hg (hrow v) hZ
  have hG := (hp 0 (mem_closedBall_self zero_le_one)).2.2 v
  rw [zero_smul, add_zero] at hG
  have hg' (z : ℂ) (h : z ∈ closedBall (0 : ℂ) 1) :
      x + z • v ∈ U ∧ 0 ≤ nativeDiscLevi (f t) (x + z • v) v :=
    ⟨hh z h, ((hp z h).2.1 v hv).le.trans_eq ((hp z h).2.2 v)⟩
  have hsmall := native_disc_radial_bound U (f t) u x v t du ε K m A M ho hf hu hg'
    hd ht.1 ha hx hε (hb.trans_eq hG) hm hZ hhalf
  rw [← hG] at hsmall
  exact hlarge.not_ge hsmall

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_exclude))

end DifferentialGeometry.PDE.RicciFlow
end
