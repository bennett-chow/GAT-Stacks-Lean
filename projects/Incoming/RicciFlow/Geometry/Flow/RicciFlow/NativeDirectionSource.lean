/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialDirection

/-! # Control of the differentiated potential source -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A single bound for all directions and all the normalized
frames, with the same log volume and fixed background field. -/
def nativeDirectionSourceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (R K : ℝ), 1 ≤ R → 1 ≤ K →
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ (U V : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
      nativeFrameCover U G → V ⊆ U → Convex ℝ V →
      (∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => G q a d) z v| ≤ R) →
      ∀ (Θ : E → E →L[ℝ] E →L[ℝ] ℝ) (L : E → ℝ),
        nativeJetBound V K 1 Θ → nativeJetBound V K 1 L →
        ∀ v, ‖v‖ ≤ 1 → ∃ f : E → ℝ, nativeHalfBound V B f ∧
          ∀ z ∈ V, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
            Matrix.of (fun i j => G z (d i) (d j)) = 1 →
            -(2 * fderiv ℝ L z v) - nativeFrozenTraceMap d (fderiv ℝ Θ z v) = f z

open private bounded_to_half from RicciFlow.Geometry.Flow.RicciFlow.NativePotentialTrace
open private half_add half_apply from RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffTrace

/-- Estimate the first derivatives in constant unit directions
and use the common trace from the metric itself on every chart. -/
theorem native_direction_source : nativeDirectionSourceContract := by
  intro E _ _ _ _ R K hr hk
  obtain ⟨B, hb, h⟩ := native_local_trace E R hr
  have hb' := zero_le_one.trans hb
  have hk' := zero_le_one.trans hk
  have h₀ : 0 ≤ 2 * (2 * B) * K := by positivity
  refine ⟨K + K + 2 * (2 * B) * K, by linarith, ?_⟩
  intro U V G hg hf hs hv hG Θ L hΘ hL v h₁
  obtain ⟨_, d, _, hq⟩ := h U V G hg hf hs hv hG
  let Q := fun z => nativeFrozenTraceMap (d z)
  have hQ := bounded_to_half hb' Q hq.2.1 hq.2.2
  have hl : nativeHalfBound V K (fun z => fderiv ℝ L z v) :=
    ⟨(hL.2 v h₁).2.1, (hL.2 v h₁).2.2⟩
  have ht : nativeHalfBound V K (fun z => fderiv ℝ Θ z v) :=
    ⟨(hΘ.2 v h₁).2.1, (hΘ.2 v h₁).2.2⟩
  let g := fun z => (fderiv ℝ L z v + fderiv ℝ L z v) + Q z (fderiv ℝ Θ z v)
  have hh : nativeHalfBound V (K + K + 2 * (2 * B) * K) g :=
    half_add (half_add hl hl) (half_apply (by positivity : 0 ≤ 2 * B) hk' hQ ht)
  refine ⟨fun z => -g z, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    rw [norm_neg]
    exact hh.1 z hz
  · intro x hx y hy
    rw [neg_sub_neg, norm_sub_rev]
    exact hh.2 x hx y hy
  intro z hz e he
  have he' : Q z = nativeFrozenTraceMap e := hq.1 z hz e he
  dsimp only [g]
  rw [he']
  ring

end DifferentialGeometry.PDE.RicciFlow
end
