/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGaugeRestriction
import OriginalDiscProjectionCoresSources

/-! # Moving gauge on arbitrary projection subatlases -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Gauge laws on the original open, before choosing projections
or an indexing map. Values of the scalar fields outside the open
are immaterial. Continuity of P and A holds across the divisor. -/
def nativeDiscGlobalGauge {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : TopologicalSpace.Opens X) (T : X → OpenPartialHomeomorph X E)
    (U : X → Set E) (I : Set ℝ) (φ v : ℝ → X → ℝ)
    (P A R : X → E → ℝ) (Z : X → ℝ)
    (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : X → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (C b : ℝ) : Prop :=
  IsOpen I ∧ Icc 0 b ⊆ I ∧
  ContinuousOn (Function.uncurry φ) (I ×ˢ (Ω : Set X)) ∧
  ContinuousOn (Function.uncurry v) (I ×ˢ (Ω : Set X)) ∧
  (∀ r ∈ I, ∀ x ∈ Ω, HasDerivAt (fun l => φ l x) (v r x) r) ∧
  (∀ t ∈ Icc 0 b, ∀ x ∈ Ω, |φ t x| ≤ C) ∧
  (∀ p, U p ⊆ (T p).target ∧ 0 < Z p ∧
    ContinuousOn (P p) (U p) ∧ ContinuousOn (A p) (U p) ∧
    ∀ t ∈ Icc 0 b, let V := U p ∩ (T p).symm ⁻¹' (Ω : Set X)
      ContinuousOn (G p t) V ∧
      let L := fun z => 2 * Real.log (R p z)
      let g := φ t ∘ (T p).symm
      ∀ z ∈ V, ContDiffAt ℝ 2 (P p) z ∧ ContDiffAt ℝ 2 (A p) z ∧
        ContDiffAt ℝ 2 g z ∧ 0 < R p z ∧ ContDiffAt ℝ 2 L z ∧
        (∀ w, nativeDiscLevi (A p) z w = nativeDiscLevi L z w) ∧
        (∀ i j, G p t z i j = G p t z j i) ∧ (∀ w, w ≠ 0 → 0 < G p t z w w) ∧
        (∀ w, G p t z w w = nativeDiscLevi g z w + nativeDiscLevi (P p) z w +
          t * nativeDiscLevi (A p) z w) ∧
        let H := Matrix.of (fun i j => G p t z (e p i) (e p j))
        v t ((T p).symm z) = 2 * Real.log (Z p * Real.sqrt H.det / R p z)) ∧
  ∀ p q, ∀ x ∈ Ω, x ∈ (T p).source → T p x ∈ U p →
    x ∈ (T q).source → T q x ∈ U q →
    let τ := T q ∘ (T p).symm
    DifferentiableAt ℂ τ (T p x) ∧ ∀ t ∈ Icc 0 b, ∀ w,
      let W := fderiv ℂ τ (T p x) w
      G p t (T p x) w w = G q t (T q x) W W

/-- All admissible open subsets and finite chart selections
inherit the original gauge in their own coordinates. -/
def nativeDiscGlobalGaugeContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : TopologicalSpace.Opens X) (T : X → OpenPartialHomeomorph X E)
    (U : X → Set E) (I : Set ℝ) (φ v : ℝ → X → ℝ)
    (P A R : X → E → ℝ) (Z : X → ℝ)
    (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : X → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (C b : ℝ),
    nativeDiscGlobalGauge Ω T U I φ v P A R Z e G C b →
    ∀ V K : X → Set E, (∀ p, V p ⊆ K p ∧ IsCompact (K p) ∧ K p ⊆ U p) →
    ∀ O : TopologicalSpace.Opens X, O ≤ Ω → ∀ j : O → X, (range j).Finite →
      let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
      let W := fun x => V (j x) ∩ (S x).target
      (∀ x, x ∈ (S x).source ∧ S x x ∈ W x) →
      ∃ B : ℝ, nativeDiscGaugeData S W I (fun t x => φ t x) (fun t x => v t x)
        (P ∘ j) (A ∘ j) (R ∘ j) (Z ∘ j) (e ∘ j) (G ∘ j) C B b

/-- Restrict both scalar paths, the actual metric coefficients,
the chart density and the transition map in one choice of charts. -/
theorem native_disc_global_gauge : nativeDiscGlobalGaugeContract := by
  intro X E _ _ _ _ Ω T U I φ v P A R Z e G C b hg V K hk O ho j hj S W hS
  obtain ⟨hi, hi', hφ, hv, hd, hp, hc, ht⟩ := hg
  obtain ⟨B, hB, hm⟩ := native_disc_gauge_restriction O T U K P A j hj
    (fun p => (hk p).2) (fun p => ⟨(hc p).2.2.1, (hc p).2.2.2.1⟩)
  have hu (p) : V p ⊆ U p := (hk p).1.trans (hk p).2.2
  let f := fun a : ℝ × O => (a.1, (a.2 : X))
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hmap : MapsTo f (I ×ˢ univ) (I ×ˢ (Ω : Set X)) :=
    fun a ha => ⟨ha.1, ho a.2.property⟩
  refine ⟨B, hi, hi', hB, hφ.comp hf.continuousOn hmap, hv.comp hf.continuousOn hmap,
    fun r hr x => hd r hr _ (ho x.property), fun t ht' x => hp t ht' _ (ho x.property),
    fun x => ?_, ?_⟩
  · have ha := hc (j x)
    refine ⟨(hS x).1, (hS x).2, inter_subset_right, ha.2.1,
      fun z hz => (hm x).1 _ ((hk _).1 hz.1), ?_⟩
    intro t ht'
    obtain ⟨hG, hq⟩ := ha.2.2.2.2 t ht'
    have hsub : W x ⊆ U (j x) ∩ (T (j x)).symm ⁻¹' (Ω : Set X) := by
      intro z hz
      refine ⟨hu _ hz.1, ?_⟩
      change (T (j x)).symm z ∈ Ω
      rw [← ((hm x).2 z hz.2).1]
      exact ho ((S x).symm z).property
    refine ⟨hG.mono hsub, ?_⟩
    intro L g z hz
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, he⟩ := hq z (hsub hz)
    have hφ' : g =ᶠ[𝓝 z] φ t ∘ (T (j x)).symm := ((hm x).2 z hz.2).2.1 (φ t)
    have hl : nativeDiscLevi g z = nativeDiscLevi (φ t ∘ (T (j x)).symm) z := by
      funext w
      unfold nativeDiscLevi
      rw [(hφ'.fderiv (𝕜 := ℝ)).fderiv_eq]
    refine ⟨h₁, h₂, h₃.congr_of_eventuallyEq hφ', h₄, h₅, h₆, h₇, h₈, ?_, ?_⟩
    · rw [hl]
      exact h₉
    · intro H
      change v t ((S x).symm z : X) = _
      rw [((hm x).2 z hz.2).1]
      exact he
  · intro x a ha hx τ
    have hmem (p u : O) (h : u ∈ (S p).source) : (u : X) ∈ (T (j p)).source := by
      rw [show (S p).source = Subtype.val ⁻¹' (T (j p)).source from
        (T (j p)).subtypeRestr_source _] at h
      exact h
    obtain ⟨h₁, h₂⟩ := ht (j x) (j a) a (ho a.property) (hmem _ _ ha) (hu _ hx.1)
      (hmem _ _ (hS a).1) (hu _ (hS a).2.1)
    have he : τ =ᶠ[𝓝 (S x a)] T (j a) ∘ (T (j x)).symm := ((hm x).2 _ hx.2).2.2 a
    refine ⟨h₁.congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq]
    exact h₂

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_global_gauge))

end DifferentialGeometry.PDE.RicciFlow
end
