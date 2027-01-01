/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCores
import OriginalDiscRestrictionSources

/-! # Analytic lifts from local ambient section data -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- All ambient charts are local. Continuity of the projection
is derived on the positive locus. The index image is finite
even when the open sheet is noncompact or empty. -/
def nativeDiscAmbientContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E)
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (u : X → E → ℝ) (s : X → E → ℂ) (b : X → E → E),
    (∀ p, p ∈ O ↔ 0 < q p) → (∀ p, q p ≤ 1) → nativeDiscAmbientData q y T U u s b →
    Continuous q ∧ ContinuousOn y O ∧
    (∀ r : ℝ, 0 < r → IsCompact {x : O | r ≤ q x}) ∧
    ∃ (M c : ℝ) (j : O → X), 0 < M ∧ c ∈ Ioc (0 : ℝ) 1 ∧ (range j).Finite ∧
      (∀ x, (x : X) ∈ (T (j x)).source ∧ T (j x) x ∈ U (j x)) ∧
      let Y := fun x : O => y x
      let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
      let R := fun x : O => c * q x ^ 4
      ∃ I : O → E → O, nativeDiscLifts R Y I ∧ ∀ x,
        (∀ w ∈ ball (Y x) (2 * R x), (I x w : X) ∈ (T (j x)).source ∧
          S x (I x w) ∈ U (j x) ∧ q x / 2 ≤ q (I x w)) ∧
        AnalyticOnNhd ℂ (S x ∘ I x) (ball (Y x) (2 * R x)) ∧
        ∃ D : E ≃L[ℂ] E, HasFDerivAt (Y ∘ (S x).symm) (D : E →L[ℂ] E) (S x x) ∧
          HasFDerivAt (S x ∘ I x) (D.symm : E →L[ℂ] E) (Y x) ∧
          ‖(D.symm : E →L[ℂ] E)‖ ≤ M / q x

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem ambient_continuity (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E)
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (u : X → E → ℝ) (s : X → E → ℂ) (b : X → E → E)
    (ho : ∀ p, p ∈ O ↔ 0 < q p) (h : nativeDiscAmbientData q y T U u s b) :
    Continuous q ∧ ContinuousOn y O := by
  have hq : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨hp, _, ⟨_, hu, hx, hq, _⟩, _⟩ := h p
    have hc := hq.continuousOn.continuousAt (hu.mem_nhds (hx (mem_singleton (T p p))))
    apply (hc.comp ((T p).continuousAt hp)).congr
    filter_upwards [(T p).open_source.mem_nhds hp] with z hz
    exact congrArg q ((T p).left_inv hz)
  refine ⟨hq, ?_⟩
  rw [O.isOpen.continuousOn_iff]
  intro p hp
  obtain ⟨ht, _, ⟨_, hu, hx, _, _, hs, hb, he⟩, hy⟩ := h p
  have hh (z : X) (hz : z ∈ (T p).source) (hz' : T p z ∈ U p) (hpos : 0 < q z) :
      s p (T p z) ≠ 0 ∧ (s p (T p z))⁻¹ • b p (T p z) = y z := by
    have hv := he _ hz'
    rw [Function.comp_apply, (T p).left_inv hz] at hv
    have hne : s p (T p z) ≠ 0 := by
      intro heq
      rw [heq] at hv
      apply hpos.ne'
      simpa using hv
    have h' : s p (T p z) • y z = b p (T p z) := by
      simpa only [(T p).left_inv hz] using
        hy _ hz' (by rwa [(T p).left_inv hz])
    exact ⟨hne, by rw [← h', inv_smul_smul₀ hne]⟩
  have ht' := (T p).continuousAt ht
  have hm : T p p ∈ U p := hx (mem_singleton _)
  have hne := (hh p ht hm ((ho p).mp hp)).1
  have hc := ((hs _ hm).continuousAt.inv₀ hne).smul (hb _ hm).continuousAt
  apply (hc.comp ht').congr
  filter_upwards [(T p).open_source.mem_nhds ht, ht'.eventually (hu.mem_nhds hm),
    O.isOpen.mem_nhds hp] with z hz hz' hzo
  exact (hh z hz hz' ((ho z).mp hzo)).2

private theorem height_superlevels [CompactSpace X] (O : TopologicalSpace.Opens X)
    (q : X → ℝ) (ho : ∀ p, p ∈ O ↔ 0 < q p) (hq : Continuous q)
    (r : ℝ) (hr : 0 < r) : IsCompact {x : O | r ≤ q x} := by
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' {x : O | r ≤ q x} = {x | r ≤ q x} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, (ho x).mpr (hr.trans_le hx)⟩, hx, rfl⟩
  rw [he]
  exact (isClosed_le continuous_const hq).isCompact

/-- Use compactness before passing to the open locus.
The index image stays finite after restriction. -/
theorem native_disc_ambient : nativeDiscAmbientContract := by
  intro X E _ _ _ _ _ _ O q y T U u s b ho hq' h
  obtain ⟨hq, hy⟩ := ambient_continuity O q y T U u s b ho h
  refine ⟨hq, hy, height_superlevels O q ho hq, ?_⟩
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨J, K, hk, hcov⟩ := native_disc_cores T U (by
    intro p
    obtain ⟨hp, _, ⟨_, hu, hx, _⟩, _⟩ := h p
    exact ⟨hp, hu, hx (mem_singleton _)⟩)
  have hh (x : O) : ∃ i : J, (x : X) ∈ (T i).source ∧ T i x ∈ K i := by
    obtain ⟨p, hp, hx⟩ := hcov x
    exact ⟨⟨p, hp⟩, hx⟩
  choose j hj using hh
  obtain ⟨A, M, c, _, hm, hc, hf⟩ := native_disc_finite O q y
    (fun i : J => T i) (fun i => K i) (fun i => U i) (fun i => u i)
    (fun i => s i) (fun i => b i) ho hq hq' hy (by
      intro i
      obtain ⟨_, ht, ⟨_, hu, _, hrest⟩, he⟩ := h i
      exact ⟨ht, ⟨(hk i).1, hu, (hk i).2, hrest⟩, he⟩)
  refine ⟨M, c, fun x => (j x : X), hm, hc,
    J.finite_toSet.subset (by rintro _ ⟨x, rfl⟩; exact (j x).property),
    fun x => ⟨(hj x).1, (hk (j x)).2 (hj x).2⟩, ?_⟩
  obtain ⟨I, hl, hi⟩ := hf j hj
  refine ⟨I, hl, ?_⟩
  intro x
  refine ⟨?_, (hi x).2⟩
  intro w hw
  obtain ⟨ht, hu, _, hp⟩ := (hi x).1 w hw
  exact ⟨ht, hu, hp⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_ambient))

end DifferentialGeometry.PDE.RicciFlow
end
