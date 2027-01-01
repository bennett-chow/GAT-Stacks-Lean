/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClock
import OriginalDiscPenaltySources

/-! # The parabolic inequality in a central real frame -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The spatial and time tests use the same disc, potential,
logarithmic cost, auxiliary function, frame and clock. -/
def nativeDiscParabolicContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (U : Set E) (f l u : ℝ → E → ℝ) (D : ℝ → ℂ → ℝ) (G : ℂ → E →L[ℝ] E →L[ℝ] ℝ)
    (x v : E) (t dl du ε : ℝ),
    IsOpen U → ContDiffOn ℝ 2 (f t) U → ContDiffAt ℝ 2 (l t) x → ContDiffAt ℝ 2 (u t) x →
    (∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U) →
    ContinuousOn G (closedBall 0 1) →
    (∀ z ∈ closedBall (0 : ℂ) 1, (∀ a b, G z a b = G z b a) ∧
      (∀ a, a ≠ 0 → 0 < G z a a) ∧ ∀ w, G z w w = nativeDiscLevi (f t) (x + z • v) w) →
    let H := fun z => Matrix.of (fun i j => G z (e i) (e j))
    H 0 = 1 →
    nativeDiscEvolution (fun s z => f s (x + z • v)) D t (fun z => Real.log (H z).det) →
    HasDerivAt (fun s => l s x) dl t → HasDerivAt (fun s => u s x) du t →
    let Q := fun s (p : E × E) => nativeDiscMean (fun z : ℂ => f s (p.1 + z • p.2)) - f s p.1 -
      Real.exp (l s p.1) * ‖p.2‖ ^ 2 - ε * u s p.1
    IsLocalMax (Q t) (x, v) → IsLocalMaxOn (fun s => Q s (x, v)) (Iic t) t →
    let Z := Real.exp (l t x) * ‖v‖ ^ 2
    Z * (dl - ∑ i, nativeDiscLevi (l t) x (e i)) +
      ε * (du - ∑ i, nativeDiscLevi (u t) x (e i)) ≤ 0

open private mean_congr_closed from OriginalDiscMetricSources

local notation "K" => closedBall (0 : ℂ) 1

private theorem mean_sub (a b : ℂ → ℝ) (ha : ContinuousOn a K) (hb : ContinuousOn b K) :
    nativeDiscMean (fun z => a z - b z) = nativeDiscMean a - nativeDiscMean b := by
  have h := native_disc_rules.2.2.1 a (fun z => -1 * b z) ha (continuousOn_const.mul hb)
  rw [native_disc_rules.2.1] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

private theorem mean_sum {n : ℕ} (a : Fin n → ℂ → ℝ) (ha : ∀ i, ContinuousOn (a i) K)
    (s : Finset (Fin n)) :
    nativeDiscMean (fun z => ∑ i ∈ s, a i z) = ∑ i ∈ s, nativeDiscMean (a i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, native_disc_rules.1]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [native_disc_rules.2.2.1 (a i) _ (ha i) (continuousOn_finsetSum _ fun j _ => ha j), ih]

private theorem time_estimate (F D : ℝ → ℂ → ℝ) (t : ℝ) (L A : ℂ → ℝ)
    (he : nativeDiscEvolution F D t L) (h0 : L 0 = 0) (ha : ContinuousOn A K)
    (hb : 0 ≤ nativeDiscMean (fun z => A z - L z)) (l u : ℝ → ℝ) (dl du c ε : ℝ)
    (hl : HasDerivAt l dl t) (hu : HasDerivAt u du t)
    (hm : IsLocalMaxOn (fun s => nativeDiscMean (F s) - F s 0 - Real.exp (l s) * c -
      ε * u s) (Iic t) t) : Real.exp (l t) * c * dl + ε * du ≤ nativeDiscMean A := by
  obtain ⟨⟨I, hi, ht, hf, hd, hfd⟩, h, R, hr, hc, heq⟩ := he
  have hz : (0 : ℂ) ∈ K := mem_closedBall_self zero_le_one
  have hm' := native_disc_clock _ _ l u t _ _ dl du c ε
    (native_disc_derivative I F D hi hf hd hfd t ht) (hfd t ht 0 hz) hl hu hm
  have hD : ContinuousOn (D t) K :=
    hd.comp (f := fun z : ℂ => (t, z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => ⟨ht, h⟩)
  have hh := hc.continuousOn.mono (closedBall_subset_ball hr)
  have hH := (native_disc_comparison h R hr hc).2 (fun z h => (heq z h).2)
  have he : nativeDiscMean (fun z => A z - L z) =
      nativeDiscMean (fun z => A z - (D t z - h z)) := by
    apply mean_congr_closed
    intro z hz'
    rw [(heq z hz').1, add_sub_cancel_right]
  rw [he, mean_sub A (fun z => D t z - h z) ha (hD.sub hh), mean_sub _ _ hD hh, hH] at hb
  rw [(heq 0 hz).1, h0, zero_add] at hm'
  exact hm'.trans (sub_nonneg.mp hb)

/-- Apply the same fixed-frame estimate to all directions and
remove the harmonic correction only at the clock being tested. -/
theorem native_disc_parabolic : nativeDiscParabolicContract := by
  intro E _ _ _ e U f l u D G x v t dl du ε ho hf hl hu hh hc hp H h0 he hdl hdu Q hm ht Z
  let α := nativeDiscRow (l t) x
  let J := fun (z : ℂ) (w : E) => w - (z * α w) • v
  let a := fun i z => G z (J z (e i)) (J z (e i))
  let A := fun z => (∑ i, a i z) - (Module.finrank ℝ E : ℝ)
  have ha (i) : ContinuousOn (a i) K := by
    have hj : Continuous (fun z => J z (e i)) := by unfold J; fun_prop
    exact (hc.clm_apply hj.continuousOn).clm_apply hj.continuousOn
  have hs : ContinuousOn (fun z => ∑ i, a i z) K :=
    continuousOn_finsetSum _ fun i _ => ha i
  have hb := native_disc_trace e G hc (fun z hz => ⟨(hp z hz).1, (hp z hz).2.1⟩) v α
  have hq : IsLocalMaxOn (fun s => nativeDiscMean (fun z : ℂ => f s (x + z • v)) -
      f s (x + (0 : ℂ) • v) - Real.exp (l s x) * ‖v‖ ^ 2 - ε * u s x) (Iic t) t := by
    simp only [zero_smul, add_zero]
    exact ht
  have ht' := time_estimate (fun s z => f s (x + z • v)) D t
    (fun z => Real.log (H z).det) A he (by simp [h0]) (hs.sub continuousOn_const) hb
    (fun s => l s x) (fun s => u s x) dl du (‖v‖ ^ 2) ε hdl hdu hq
  have hw := (native_disc_space U (f t) (l t) (u t) x v ε ho hf hl hu hh hm).1
  have hi (i) : nativeDiscMean (a i) ≤ 1 + Z * nativeDiscLevi (l t) x (e i) +
      ε * nativeDiscLevi (u t) x (e i) := by
    have hG := (hp 0 (mem_closedBall_self zero_le_one)).2.2 (e i)
    have hdiag : G 0 (e i) (e i) = 1 := by
      change H 0 i i = _
      rw [h0, Matrix.one_apply_eq]
    refine (mean_congr_closed (g := fun z => nativeDiscLevi (f t) (x + z • v)
      (J z (e i))) (fun z hz => (hp z hz).2.2 _)).trans_le ?_
    rw [← hdiag, hG]
    exact hw (e i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  unfold A at ht'
  rw [mean_sub _ _ hs continuousOn_const, native_disc_rules.1, mean_sum a ha] at ht'
  change Z * dl + ε * du ≤ _ at ht'
  linarith only [ht', hsum]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_parabolic))

end DifferentialGeometry.PDE.RicciFlow
end
