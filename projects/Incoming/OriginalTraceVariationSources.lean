/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceVariation
import OriginalTracePerturbationSources

/-! # Small patches with Lipschitz metrics -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The same radius and constant work for all metric fields
and all their pointwise normalized frames in these bounds. -/
def nativeMetricSchauderContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (R : ℝ), 1 ≤ R →
    ∃ A r : ℝ, 1 ≤ A ∧ 0 < r ∧ ∀ (V : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
      (d : E → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
      V.Nonempty → (∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ r) →
      (∀ x ∈ V, Matrix.of (fun i j => G x (d x i) (d x j)) = 1) →
      (∀ x ∈ V, ∀ v, ‖v‖ ^ 2 ≤ R * G x v v ∧ G x v v ≤ R * ‖v‖ ^ 2) →
      (∀ x ∈ V, ∀ u v, G x u v = G x v u) →
      (∀ x ∈ V, ∀ y ∈ V, ‖G x - G y‖ ≤ R * ‖x - y‖) →
      ∀ (u : E → ℝ) (C : ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
        tsupport u ⊆ V → 0 ≤ C → (∀ x, |u x| ≤ C) →
        let f := fun x => nativeMetricTrace (d x) x u
        (∀ x, |f x| ≤ C) → (∀ x y, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) →
        nativeHessianBound univ (A * C) u

open private trace_map_eq from OriginalTracePerturbationSources

private theorem patch_size (B R δ : ℝ) (hb : 1 ≤ B) (hr : 1 ≤ R) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r →
      B * (R * t) ≤ δ * Real.sqrt t ∧ δ * Real.sqrt t ≤ δ := by
  have hb' := zero_lt_one.trans_le hb
  have hr' := zero_lt_one.trans_le hr
  let s := min 1 (δ / (B * R))
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s ^ 2, by positivity, ?_⟩
  intro t ht h
  have ht' : Real.sqrt t ≤ s := (Real.sqrt_le_iff).mpr ⟨hs.le, h⟩
  have h₁ := (le_div_iff₀ (by positivity : 0 < B * R)).mp (ht'.trans (min_le_right _ _))
  refine ⟨?_, mul_le_of_le_one_right hd.le (ht'.trans (min_le_left _ _))⟩
  calc
    B * (R * t) = Real.sqrt t * (B * R) * Real.sqrt t := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt ht]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg t)

/-- The smallness threshold is a diameter bound, uniform
over all the metric fields with the prescribed constants. -/
theorem native_metric_schauder : nativeMetricSchauderContract := by
  intro E _ _ _ _ R hr
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  obtain ⟨A, δ, ha, hd, h⟩ := native_variable_schauder E R hr
  obtain ⟨B, hb, hv⟩ := native_trace_variation E R hr
  obtain ⟨r, hr', hs⟩ := patch_size B R δ hb hr hd
  refine ⟨A, r, ha, hr', ?_⟩
  intro V G d hn hdiam he hg hsym hl u C hu hk huV hc huc f hf hh
  obtain ⟨z, hz⟩ := hn
  obtain ⟨L, hL, hL₁, hL₂⟩ := (hv (G z) (d z) (he z hz) (hg z hz)).1
  let Q := fun x => nativeFrozenTraceMap (d x)
  have hq (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :
      ‖Q x - Q y‖ ≤ δ * Real.sqrt ‖x - y‖ := by
    have ht := (hv (G x) (d x) (he x hx) (hg x hx)).2.2
      (G y) (d y) (he y hy) (hg y hy) (hsym y hy)
    exact ht.trans ((mul_le_mul_of_nonneg_left (hl x hx y hy) (zero_le_one.trans hb)).trans
      (hs _ (norm_nonneg _) (hdiam x hx y hy)).1)
  have hf' : (fun x => Q x (fderiv ℝ (fderiv ℝ u) x)) = f :=
    funext fun x => trace_map_eq (d x) u x
  rw [← hf'] at hf hh
  refine h L hL₁ hL₂ V Q ?_ hq u C hu hk huV hc huc hf hh
  intro x hx
  rw [hL]
  exact (hq z hz x hx).trans (hs _ (norm_nonneg _) (hdiam z hz x hx)).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_schauder))

end DifferentialGeometry.PDE.RicciFlow
end
