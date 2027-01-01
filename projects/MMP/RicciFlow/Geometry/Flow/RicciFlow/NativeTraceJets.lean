/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeMetricJetLift

/-! # Signed trace coefficients from a fixed basis -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Control the negative trace on arbitrary real bilinear forms
using the metric jet and an ellipticity lower bound. -/
def nativeTraceJetsContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (k : ℕ) (R C : ℝ), 1 ≤ R → 1 ≤ C → ∃ B : ℝ, 1 ≤ B ∧
    ∀ (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), IsOpen U →
      nativeJetBound U C k G →
      (∀ z ∈ U, ∀ v, ‖v‖ ^ 2 ≤ R * G z v v) →
      (∀ z ∈ U, ∀ a b, G z a b = G z b a) →
      ∃ Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ, nativeJetBound U B k Q ∧
        ∀ z ∈ U, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          Matrix.of (fun i j => G z (d i) (d j)) = 1 → Q z = nativeFrozenTraceMap d

open private metric_invertible from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection
open private operator_jets from RicciFlow.Geometry.Flow.RicciFlow.NativeMetricJetLift
open private jet_prod jet_zero jet_congr jet_mono from
  RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

private theorem constant_jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (ho : IsOpen U)
    {C : ℝ} (hc : 0 ≤ C) (k : ℕ) (v : F) (hv : ‖v‖ ≤ C) :
    nativeJetBound U C k (fun _ => v) := by
  induction k generalizing v with
  | zero =>
    refine ⟨fun _ _ => contDiffAt_const, fun _ _ => hv, ?_⟩
    intro x _ y _
    simpa using mul_nonneg hc (Real.sqrt_nonneg ‖x - y‖)
  | succ k ih =>
    refine ⟨ih v hv, fun w _ => jet_congr ho (ih 0 (by simpa using hc)) ?_⟩
    intro z _
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
local notation "ι" => Fin (Module.finrank ℝ E)
local notation "Frame" => Module.Basis ι ℝ E
local notation "Hess" => (E →L[ℝ] E →L[ℝ] ℝ)

private def fixed_trace (b : Frame) (g : Hess) : Hess →L[ℝ] ℝ :=
  -∑ i, (ContinuousLinearMap.apply ℝ ℝ (g.inverse (b.coord i).toContinuousLinearMap)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i))

private theorem fixed_trace_regular (b : Frame) (g : Hess) (hi : g.IsInvertible) :
    ContDiffAt ℝ ∞ (fixed_trace b) g := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have h : ContDiffAt ℝ ∞ (fun a : Hess => a.inverse) g := hi.contDiffAt_map_inverse
  unfold fixed_trace
  refine ContDiffAt.neg (ContDiffAt.sum fun i _ => ?_)
  have h' := h.clm_apply (contDiffAt_const (c := (b.coord i).toContinuousLinearMap))
  exact ((ContinuousLinearMap.apply ℝ ℝ).contDiff.contDiffAt.comp g h').clm_comp contDiffAt_const

private theorem fixed_trace_eq (b d : Frame) (g : Hess) (hi : g.IsInvertible)
    (hs : ∀ v w, g v w = g w v) (hd : Matrix.of (fun i j => g (d i) (d j)) = 1) :
    fixed_trace b g = nativeFrozenTraceMap d := by
  ext H
  let y := fun i => g.inverse (b.coord i).toContinuousLinearMap
  have h₁ (i : ι) : H (b i) (y i) =
      ∑ j, b.repr (d j) i * H (b i) (d j) := by
    have h := congrArg (H (b i)) (native_frame_resolve g d hd (y i))
    have hy (j : ι) : g (d j) (y i) = b.repr (d j) i := by
      rw [hs, show g (y i) = (b.coord i).toContinuousLinearMap from hi.self_apply_inverse _]
      rfl
    simpa only [map_sum, map_smul, smul_eq_mul, hy] using h.symm
  have h₂ (j : ι) : H (d j) (d j) =
      ∑ i, b.repr (d j) i * H (b i) (d j) := by
    have h := congrArg (H.flip (d j)) (b.sum_repr (d j))
    simpa only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply] using h.symm
  have he : fixed_trace b g H = -∑ i, H (b i) (y i) := by simp [fixed_trace, y]
  have he' : nativeFrozenTraceMap d H = -∑ j, H (d j) (d j) := by simp [nativeFrozenTraceMap]
  rw [he, he']
  simp_rw [h₁, h₂]
  rw [Finset.sum_comm]

private theorem trace_bound (b : Frame) (k : ℕ) (R C : ℝ) (hr : 1 ≤ R) (hc : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : Set E) (G : E → Hess), IsOpen U →
      nativeJetBound U C k G → (∀ z ∈ U, ∀ v, ‖v‖ ^ 2 ≤ R * G z v v) →
      nativeJetBound U B k (fixed_trace b ∘ G) ∧ ∀ z ∈ U, (G z).IsInvertible := by
  let K := Metric.closedBall (0 : Hess) C ∩ {g : Hess | ∀ v, ‖v‖ ^ 2 ≤ R * g v v}
  have hk : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    exact continuous_const.mul
      ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
  have hi (g : Hess) (hg : g ∈ K) : g.IsInvertible := by
    apply metric_invertible
    intro v hv
    have h := lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)) (hg.2 v)
    exact pos_of_mul_pos_right h (zero_le_one.trans hr)
  let Φ := fun z : Hess × Hess => fixed_trace b z.1 z.2
  let S := K ×ˢ Metric.closedBall (0 : Hess) 1
  have hs : IsCompact S := hk.prod (isCompact_closedBall _ _)
  have hΦ : ∀ z ∈ S, ContDiffAt ℝ ∞ Φ z := fun z hz =>
    ((fixed_trace_regular b _ (hi _ hz.1)).comp z contDiffAt_fst).clm_apply contDiffAt_snd
  have hc' := zero_le_one.trans hc
  obtain ⟨D, hd, hD⟩ := native_jet_composition E _ k S Φ C hs hΦ hc'
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro U G ho hg h
  have hm : MapsTo G U K := by
    intro z hz
    exact ⟨by simpa using (jet_zero hg).2.1 z hz, h z hz⟩
  refine ⟨jet_mono (operator_jets ho hd _ ?_ ?_) (le_max_right _ _),
    fun z hz => hi _ (hm hz)⟩
  · exact fun z hz => (fixed_trace_regular b _ (hi _ (hm hz))).comp z ((jet_zero hg).1 z hz)
  intro H hH
  exact hD U ho (fun z => (G z, H)) (fun _ hz => ⟨hm hz, by simpa using hH⟩)
    (jet_prod ho hg (constant_jets ho hc' k H (hH.trans hc)))

/-- The fixed coordinate formula is smooth in the metric.
Testing on a compact ball of bilinear forms before composition
makes the estimate uniform in both the chart and the test. -/
theorem native_trace_jets : nativeTraceJetsContract := by
  intro E _ _ _ k R C hr hc
  let b := Module.finBasis ℝ E
  obtain ⟨B, hb, h⟩ := trace_bound b k R C hr hc
  refine ⟨B, hb, ?_⟩
  intro U G ho hg he hs
  obtain ⟨hQ, hi⟩ := h U G ho hg he
  exact ⟨_, hQ, fun z hz d hd => fixed_trace_eq b d _ (hi z hz) (hs z hz) hd⟩

end DifferentialGeometry.PDE.RicciFlow
end
