/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGaugeBound
import OriginalDiscGoodHeightSources

/-! # Compatible affine gauges on the original atlas -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Original scalar equation, affine background and tensor
transformation law on the chosen unprojected charts. -/
def nativeDiscGaugeData {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S : X → OpenPartialHomeomorph X E) (U : X → Set E) (I : Set ℝ)
    (φ v : ℝ → X → ℝ) (P A R : X → E → ℝ) (Z : X → ℝ)
    (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : X → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (C K b : ℝ) : Prop :=
  IsOpen I ∧ Icc 0 b ⊆ I ∧ 0 ≤ K ∧
  ContinuousOn (Function.uncurry φ) (I ×ˢ univ) ∧
  ContinuousOn (Function.uncurry v) (I ×ˢ univ) ∧
  (∀ r ∈ I, ∀ x, HasDerivAt (fun l => φ l x) (v r x) r) ∧
  (∀ t ∈ Icc 0 b, ∀ x, |φ t x| ≤ C) ∧
  (∀ x, x ∈ (S x).source ∧ S x x ∈ U x ∧ U x ⊆ (S x).target ∧ 0 < Z x ∧
    (∀ p ∈ U x, |P x p| ≤ K ∧ |A x p| ≤ K) ∧
    ∀ t ∈ Icc 0 b, ContinuousOn (G x t) (U x) ∧
      let L := fun z => 2 * Real.log (R x z)
      let g := φ t ∘ (S x).symm
      ∀ p ∈ U x, ContDiffAt ℝ 2 (P x) p ∧ ContDiffAt ℝ 2 (A x) p ∧
        ContDiffAt ℝ 2 g p ∧ 0 < R x p ∧ ContDiffAt ℝ 2 L p ∧
        (∀ w, nativeDiscLevi (A x) p w = nativeDiscLevi L p w) ∧
        (∀ i j, G x t p i j = G x t p j i) ∧ (∀ w, w ≠ 0 → 0 < G x t p w w) ∧
        (∀ w, G x t p w w = nativeDiscLevi g p w + nativeDiscLevi (P x) p w +
          t * nativeDiscLevi (A x) p w) ∧
        let H := Matrix.of (fun i j => G x t p (e x i) (e x j))
        v t ((S x).symm p) = 2 * Real.log (Z x * Real.sqrt H.det / R x p)) ∧
  ∀ x a, a ∈ (S x).source → S x a ∈ U x →
    let τ := S a ∘ (S x).symm
    DifferentiableAt ℂ τ (S x a) ∧ ∀ t ∈ Icc 0 b, ∀ w,
      let W := fderiv ℂ τ (S x a) w
      G x t (S x a) w w = G a t (S a a) W W

/-- Use the same affine gauges for the bounded overlap
condition and the time equation in the disc argument. -/
def nativeDiscGaugeOverlapContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S : X → OpenPartialHomeomorph X E) (U : X → Set E) (I : Set ℝ)
    (φ v : ℝ → X → ℝ) (P A R : X → E → ℝ) (Z : X → ℝ)
    (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : X → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (C K b : ℝ),
    0 ≤ b → nativeDiscGaugeData S U I φ v P A R Z e G C K b →
    let f := fun x => nativeDiscGauge (fun t => φ t ∘ (S x).symm) (P x) (A x)
    nativeDiscOverlapData S U f b (C + (K + b * K)) ∧
    ∀ t ∈ Icc 0 b, ∀ x,
      nativeDiscLocalFlow (f x) (fun l p => v l ((S x).symm p) + A x p)
        (G x t) (e x) (U x) t ∧
      ∀ p ∈ U x, ∀ w, G x t p w w = nativeDiscLevi (f x t) p w

/-- Compute the Levi form once in each frame using the
original scalar equation. Compare the results using the
transformation law of the metric on the overlap. -/
theorem native_disc_gauge_overlap : nativeDiscGaugeOverlapContract := by
  intro X E _ _ _ _ S U I φ v P A R Z e G C K b hb h f
  obtain ⟨ho, hi, hk, hφ, hv, hd, hc, hw, ht⟩ := h
  have hbound (x : X) :=
    let hu := (hw x).2.2.1
    let hpa := (hw x).2.2.2.2.1
    let h₀ := ((hw x).2.2.2.2.2 0 ⟨le_rfl, hb⟩).2
    native_disc_gauge_bound (S x) (U x) I φ v (P x) (A x) C K b hu hi hk hφ hv hc
      (fun p hp => (h₀ p hp).1.continuousAt.continuousWithinAt)
      (fun p hp => (h₀ p hp).2.1.continuousAt.continuousWithinAt) hpa
  have hflow (t : ℝ) (h : t ∈ Icc 0 b) (x : X) :=
    let hz := (hw x).2.2.2.1
    let h₁ := ((hw x).2.2.2.2.2 t h).2
    native_disc_gauge_flow (fun r => φ r ∘ (S x).symm)
      (fun r => v r ∘ (S x).symm) (P x) (A x) (R x) I (U x) (Z x) t (e x) (G x t)
      ho (hi h) hz (hbound x).1 (hbound x).2.1 (fun r hr p _ => hd r hr ((S x).symm p))
      (fun p hp => ⟨(h₁ p hp).1, (h₁ p hp).2.1, (h₁ p hp).2.2.1⟩)
      (fun p hp => (h₁ p hp).2.2.2)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    exact ⟨(hbound x).2.2.1, fun t h p hp =>
      ⟨(hbound x).2.2.2 t h p hp, ((hflow t h x).2 p hp).1⟩⟩
  · intro x a ha hu τ
    obtain ⟨hτ, heq⟩ := ht x a ha hu
    refine ⟨hτ, ?_⟩
    intro t h w
    exact (((hflow t h x).2 _ hu).2 w).symm.trans
      ((heq t h w).trans (((hflow t h a).2 _ (hw a).2.1).2 _))
  intro t h x
  exact ⟨(hflow t h x).1, fun p hp => ((hflow t h x).2 p hp).2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_gauge_overlap))

end DifferentialGeometry.PDE.RicciFlow
end
