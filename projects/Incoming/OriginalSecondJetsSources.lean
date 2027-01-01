/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeSecondJets
import OriginalCutoffTraceSources

/-! # Interior estimates with a uniform linear constant -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The constant precedes the metric and the solution. The open
convex region V controls all patches needed near the closure of O. -/
def nativeInteriorSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (V O : Set E),
    IsOpen V → Convex ℝ V → IsCompact (closure O) → closure O ⊆ V →
    ∀ R : ℝ, 1 ≤ R → ∃ L : ℝ, 1 ≤ L ∧
    ∀ (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
      nativeFrameCover U G → V ⊆ U →
      (∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => G q a d) z v| ≤ R) →
      ∀ (u f : E → ℝ) (C : ℝ), 0 < C →
        nativeJetBound V C 1 u → nativeHalfBound V C f →
        (∀ z ∈ V, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          Matrix.of (fun i j => G z (d i) (d j)) = 1 → nativeMetricTrace d z u = f z) →
        nativeJetBound O (L * C) 2 u

open private jet_glue_compact from OriginalJetPrecompositionSources
open private half_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "Hess" => (E →L[ℝ] E →L[ℝ] ℝ)

private def local_unit_data (V : Set E) (B A r : ℝ) (u : E → ℝ) : Prop :=
  ∃ (G : E → Hess) (Q : E → Hess →L[ℝ] ℝ),
    nativeFrameCover V G ∧ nativePatchTraceBounds V G Q B ∧ nativePatchControl V Q A r ∧
    nativeJetBound V 1 1 u ∧ nativeHalfBound V 1 (fun x => Q x (fderiv ℝ (fderiv ℝ u) x))

private theorem unit_estimate (V O : Set E) (ho : IsOpen V)
    (hk : IsCompact (closure O)) (hs : closure O ⊆ V)
    (B A r : ℝ) (hb : 1 ≤ B) (ha : 1 ≤ A) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ u, local_unit_data V B A r u → nativeJetBound O L 2 u := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  apply jet_glue_compact hk (local_unit_data V B A r) 2
  intro z hz
  obtain ⟨a, ha', hV⟩ := Metric.isOpen_iff.mp ho z (hs hz)
  let t := min a (min r 1) / 2
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ a := by unfold t; linarith [min_le_left a (min r 1)]
  have ht'' : 2 * t ≤ min r 1 := by unfold t; linarith [min_le_right a (min r 1)]
  let W := Metric.ball z t
  let Y := Metric.ball z (t / 3)
  have hw : W ⊆ V := (Metric.ball_subset_ball ht').trans hV
  have hy : Y ⊆ W := Metric.ball_subset_ball (by linarith : t / 3 ≤ t)
  have hwk : IsCompact (closure W) := (isCompact_closedBall z t).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hd (x : E) (hx : x ∈ W) (y : E) (hy' : y ∈ W) : ‖x - y‖ ≤ min r 1 := by
    rw [← dist_eq_norm]
    have h := Metric.mem_ball.mp hy'
    rw [dist_comm] at h
    linarith [dist_triangle x z y, Metric.mem_ball.mp hx]
  let χ : ContDiffBump z := ⟨t / 3, t / 2, by positivity, by linarith⟩
  have hχ : tsupport χ ⊆ W := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change t / 2 < t; linarith)
  obtain ⟨K, hK, hjet⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (native_compact_jets 2 (fun _ : Fin 1 => W) (fun _ => (χ : E → ℝ))
      (fun _ => Metric.isOpen_ball) (fun _ => hwk) (fun _ _ _ => χ.contDiffAt))).exists
  obtain ⟨D, hD, h⟩ := native_cutoff_schauder E B A K hb ha hK
  refine ⟨Y, max 1 (D * 1), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  rintro u ⟨G, Q, hf, hq, hp, hu, he⟩
  refine native_second_jets E Y 1 (D * 1) u (by positivity)
    (native_jet_restrict (hy.trans hw) hu) ?_
  exact h r V W Y G Q hf hq hp Metric.isOpen_ball ⟨z, Metric.mem_ball_self ht⟩ hw
    Metric.isOpen_ball hy hd χ χ.hasCompactSupport hχ
    (fun _ hx => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)) (hjet 0)
    u 1 zero_le_one (native_jet_restrict hw hu)
    ⟨fun x hx => he.1 x (hw hx), fun x hx y hy' => he.2 x (hw hx) y (hw hy')⟩

omit [FiniteDimensional ℂ E] in
private theorem normalize_source (V : Set E) (C : ℝ) (hc : 0 < C) (u : E → ℝ)
    (Q : E → Hess →L[ℝ] ℝ)
    (he : nativeHalfBound V C (fun x => Q x (fderiv ℝ (fderiv ℝ u) x))) :
    nativeHalfBound V 1 (fun x => Q x (fderiv ℝ (fderiv ℝ (C⁻¹ • u)) x)) := by
  have hv : ‖C⁻¹‖ * C = 1 := by rw [norm_inv, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne']
  simp only [fderiv_const_smul_field, Pi.smul_apply, map_smul]
  constructor
  · intro x hx
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (he.1 x hx) (norm_nonneg _)).trans_eq hv
  intro x hx y hy
  rw [← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left (he.2 x hx y hy) (norm_nonneg _)).trans_eq ?_
  rw [← mul_assoc, hv]

/-- Normalize the test and source simultaneously and take the
finite cover before selecting the original metric or solution. -/
theorem native_interior_schauder : nativeInteriorSchauderContract := by
  intro E _ _ _ _ V O ho hv hk hs R hr
  obtain ⟨B, A, r, hb, ha, hr', h⟩ := native_local_schauder E R hr
  obtain ⟨L, hL, hl⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (unit_estimate V O ho hk hs B A r hb ha hr')).exists
  refine ⟨L, hL, ?_⟩
  intro U G hg hf hu hG u f C hc hj he heq
  obtain ⟨Q, hq, hp⟩ := h U V G hg hf hu hv hG
  have hV : nativeFrameCover V G := fun z hz => hf z (hu hz)
  have ht : nativeHalfBound V C (fun x => Q x (fderiv ℝ (fderiv ℝ u) x)) := by
    refine half_congr he ?_
    intro z hz
    obtain ⟨d, hd⟩ := hV z hz
    rw [← heq z hz d hd]
    simp [hq.1 z hz d hd, nativeFrozenTraceMap, nativeMetricTrace]
  have hn := native_jet_smul C⁻¹ hj
  rw [norm_inv, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne'] at hn
  have hh := hl (C⁻¹ • u) ⟨G, Q, hV, hq, hp, hn, normalize_source V C hc u Q ht⟩
  have ht' := native_jet_smul C hh
  rwa [smul_inv_smul₀ hc.ne', Real.norm_of_nonneg hc.le, mul_comm] at ht'

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_interior_schauder))

end DifferentialGeometry.PDE.RicciFlow
end
