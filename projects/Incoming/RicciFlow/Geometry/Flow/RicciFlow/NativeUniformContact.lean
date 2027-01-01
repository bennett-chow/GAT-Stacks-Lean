/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineBall

/-! # Uniform lower order bounds in a fixed chart -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E

/-- The cutoff and the region are fixed. The constant is chosen
before the metric, its volume function and any pointwise frame. -/
def nativeUniformContactContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (V : Set E) (ρ : E → ℝ)
    (R C : ℝ), IsCompact V → (∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) →
    1 ≤ R → 0 ≤ C → (∀ i, ‖b i‖ ≤ R) →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (L : E → ℝ),
      IsOpen U → V ⊆ U → nativeJetBound U C 3 L →
      (∀ z ∈ V, ∀ a : E, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) →
      ∀ z ∈ V, ∀ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        Matrix.of (fun i j => G z (e i) (e j)) = 1 → nativeContactBounds b e z G L ρ K

private theorem ball_vector (R : ℝ) (hr : 1 ≤ R) (a : E) (ha : ‖a‖ ≤ R) :
    ∃ u : E, ‖u‖ ≤ 1 ∧ a = R • u := by
  have h₀ : 0 < R := zero_lt_one.trans_le hr
  refine ⟨R⁻¹ • a, ?_, (smul_inv_smul₀ h₀.ne' a).symm⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h₀), inv_mul_le_iff₀ h₀, mul_one]
  exact ha

private theorem force_scale (L : E → ℝ) (R : ℝ) (u w : E) :
    nativeKahlerForcing L (R • u) (R • w) =
      fun p => R ^ 2 * nativeKahlerForcing L u w p := by
  ext p
  simp only [nativeKahlerForcing, smul_comm Complex.I R, map_smul, smul_apply, smul_eq_mul]
  ring

private theorem force_on_ball (U : Set E) (L : E → ℝ) (R C : ℝ)
    (hr : 1 ≤ R) (hu : IsOpen U) (hl : nativeJetBound U C 3 L) (z : E) (hz : z ∈ U)
    (a d : E) (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R) :
    |nativeKahlerForcing L a d z| ≤ R ^ 2 * (C + C) ∧
    ∀ v : E, ‖v‖ ≤ R → |fderiv ℝ (nativeKahlerForcing L a d) z v| ≤ R ^ 3 * (C + C) := by
  obtain ⟨u, hu', rfl⟩ := ball_vector R hr a ha
  obtain ⟨w, hw, rfl⟩ := ball_vector R hr d hd
  have hf := native_forcing_bound E U L C hu hl u w hu' hw
  rw [force_scale L R u w]
  constructor
  · rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
    exact mul_le_mul_of_nonneg_left ((hf.1.2.1 z hz)) (sq_nonneg R)
  intro v hv
  obtain ⟨t, ht, rfl⟩ := ball_vector R hr v hv
  have hr₀ : 0 ≤ R := zero_le_one.trans hr
  rw [fderiv_const_mul ((hf.1.1 z hz).differentiableAt (by simp)), map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hr₀, abs_of_nonneg (sq_nonneg R)]
  have h₁ : |fderiv ℝ (nativeKahlerForcing L u w) z t| ≤ C + C :=
    (hf.2 t ht).2.1 z hz
  calc
    _ ≤ R * (R ^ 2 * (C + C)) := by gcongr
    _ = _ := by ring

private theorem direction_bound (R : ℝ) (hR : 1 ≤ R) (g : E → E →L[ℝ] ℝ)
    (h : ∀ a : E, ‖a‖ ^ 2 ≤ R * g a a ∧ g a a ≤ R * ‖a‖ ^ 2)
    (a : E) (ha : g a a = 1) : ‖a‖ ≤ R := by
  have ht := (h a).1
  rw [ha, mul_one] at ht
  nlinarith [norm_nonneg a]

variable [FiniteDimensional ℂ E]

private theorem cutoff_uniform (V : Set E) (ρ : E → ℝ) (R : ℝ)
    (hc : IsCompact V) (hρ : ∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) :
    ∀ᶠ K : ℝ in atTop, ∀ z ∈ V, ∀ e : Frame, (∀ i, ‖e i‖ ≤ R) →
      |ρ z| ≤ K ∧ |nativeMetricTrace e z ρ| ≤ K ∧
        (∑ i, (fderiv ℝ ρ z (e i)) ^ 2) ≤ K := by
  let P := V ×ˢ Metric.closedBall (0 : E) R
  let X := fun p : E × E => fderiv ℝ ρ p.1 p.2
  let Y := fun p : E × E => fderiv ℝ (fderiv ℝ ρ) p.1 p.2 p.2
  have h₀ : ContinuousOn ρ V := fun z hz => (hρ z hz).continuousAt.continuousWithinAt
  have h₁ : ContinuousOn X P := by
    intro p hp
    have hd := ((hρ p.1 hp.1).fderiv_right (m := ∞) (by simp)).continuousAt
    exact ((hd.comp continuousAt_fst).clm_apply continuousAt_snd).continuousWithinAt
  have h₂ : ContinuousOn Y P := by
    intro p hp
    have hd := (((hρ p.1 hp.1).fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).continuousAt
    exact (((hd.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply
      continuousAt_snd).continuousWithinAt
  have hp : IsCompact P := hc.prod (isCompact_closedBall _ _)
  obtain ⟨A, ha⟩ := hc.exists_bound_of_continuousOn h₀
  obtain ⟨B, hb⟩ := hp.exists_bound_of_continuousOn (h₁.pow 2)
  obtain ⟨C, hC⟩ := hp.exists_bound_of_continuousOn h₂
  filter_upwards [eventually_ge_atTop A,
    eventually_ge_atTop (∑ _i : Fin (Module.finrank ℝ E), C),
    eventually_ge_atTop (∑ _i : Fin (Module.finrank ℝ E), B)] with K hka hkc hkb
  intro z hz e he
  have hmem (i) : (z, e i) ∈ P :=
    ⟨hz, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact he i)⟩
  refine ⟨(ha z hz).trans hka, ?_, ?_⟩
  · unfold nativeMetricTrace
    rw [abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hC _ (hmem i)).trans hkc)
  · exact (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hb _ (hmem i))).trans hkb

private theorem coord_uniform (b : Frame) (R : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ v : E, ‖v‖ ≤ R → (∑ i, (b.repr v i) ^ 2) ≤ K := by
  let f := fun v => ∑ i, (b.repr v i) ^ 2
  have h : Continuous f := by
    unfold f
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((b.coord i).continuous_of_finiteDimensional).pow 2
  obtain ⟨A, ha⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    h.continuousOn
  filter_upwards [eventually_ge_atTop A] with K hk
  intro v hv
  exact (le_abs_self _).trans ((ha v (Metric.mem_closedBall.mpr
    (by rw [dist_zero_right]; exact hv))).trans hk)

/-- Bound all eight terms at once. Compactness handles the fixed
cutoff and the basis coordinates. Scaling handles the moving forcing. -/
theorem native_uniform_contact : nativeUniformContactContract := by
  intro E _ _ _ b V ρ R C hc hρ hr _ hB
  let I := Fin (Module.finrank ℝ E)
  let D := R ^ 2 * (C + C)
  let H := R ^ 3 * (C + C)
  obtain ⟨K, hk, hcut, hcoord, hsum, hforce, hdiag, hder⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((cutoff_uniform V ρ R hc hρ).and
      ((coord_uniform b R).and ((eventually_ge_atTop (∑ _i : I, R * R ^ 2)).and
        ((eventually_ge_atTop (∑ _i : I, D)).and
          ((eventually_ge_atTop (D + D + D)).and (eventually_ge_atTop (H + H)))))))).exists
  refine ⟨K, hk, ?_⟩
  intro U G L hu hv hl hg z hz e he
  have hnorm := direction_bound R hr (G z) (hg z hz)
  have hlen (i) : ‖e i‖ ≤ R := by
    apply hnorm
    simpa using congrArg (fun M => M i i) he
  obtain ⟨h₁, h₂, h₃⟩ := hcut z hz e hlen
  have hf := force_on_ball U L R C hr hu hl z (hv hz)
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
    exact (hg z hz (b i)).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB i) 2)
        (zero_le_one.trans hr))
  · exact (Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (hf (b i) (b i) (hB i) (hB i)).1).trans hforce
  intro a d v ha hd hw
  have hA := hnorm a ha
  have hD := hnorm d hd
  have hV := hnorm v hw
  refine ⟨hcoord v hV, ?_, ?_⟩
  · refine (abs_add_le _ _).trans (le_trans ?_ hdiag)
    exact add_le_add ((abs_add_le _ _).trans (add_le_add (hf a a hA hA).1
      (hf d d hD hD).1)) (hf v v hV hV).1
  · refine (abs_add_le _ _).trans (le_trans ?_ hder)
    exact add_le_add ((hf a d hA hD).2 v hV)
      ((hf (Complex.I • a) d (by simpa [norm_smul] using hA) hD).2 (Complex.I • v)
        (by simpa [norm_smul] using hV))

end DifferentialGeometry.PDE.RicciFlow
end
