/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrthogonalGaugeProduct
public import Smoothability.Topology.LocalThomTrivialization

/-!
# Actual restricted vector transport through two original linear charts

An actual positive Clifford SO(4) gauge changes coordinates between two
original linear bundle charts on a common subset. Fixed continuous linear
model identifications are explicit. The homeomorphism retains both original
total spaces and their subtype topologies, preserves the base and the zero
complements, and therefore identifies their original restricted Thom pairs.
-/

public section
noncomputable section

open Bundle CategoryTheory Topology TauCeti
open scoped Bundle

namespace Smoothability

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  {E' : B → Type} [TopologicalSpace (TotalSpace F' E')]
  (e : Trivialization F (π F E)) (f : Trivialization F' (π F' E'))
  (U : Set B) (he : U ⊆ e.baseSet) (hf : U ⊆ f.baseSet)
  (a : F ≃L[ℝ] (Fin 4 → ℝ)) (a' : F' ≃L[ℝ] (Fin 4 → ℝ))
  (b : C(U, TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)))

local notation "V" => Fin 4 → ℝ

/-- Original charts and an actual SO(4) gauge identify the original restricted
vector total spaces. The subset need not be open or nonempty. -/
@[expose] def chartGaugeComparisonHomeomorph :
    (π F E) ⁻¹' U ≃ₜ (π F' E') ⁻¹' U :=
  ((((e.preimageHomeomorph he).trans
    ((Homeomorph.refl U).prodCongr a.toHomeomorph)).trans
      (specialOrthogonalFourGaugeProductHomeomorph b)).trans
        ((Homeomorph.refl U).prodCongr a'.symm.toHomeomorph)).trans
          (f.preimageHomeomorph hf).symm

/-- In the target's original restricted chart, the map is the actual SO(4)
action conjugated by the two specified model identifications. -/
theorem chartGaugeComparisonHomeomorph_chart (p : (π F E) ⁻¹' U) :
    f.preimageHomeomorph hf
        (chartGaugeComparisonHomeomorph e f U he hf a a' b p) =
      (⟨p.val.proj, p.property⟩,
        a'.symm ((b ⟨p.val.proj, p.property⟩ : V ≃ₗ[ℝ] V) (a ((e p.val).2)))) := by
  change (f.preimageHomeomorph hf)
    ((f.preimageHomeomorph hf).symm
      ((e.preimageHomeomorph he p).1,
        a'.symm ((b (e.preimageHomeomorph he p).1 : V ≃ₗ[ℝ] V)
          (a (e.preimageHomeomorph he p).2)))) = _
  rw [Homeomorph.apply_symm_apply, Trivialization.preimageHomeomorph_apply]

/-- The normalized original chart coordinates satisfy the prescribed gauge
equation, on the original vector and its actual image. -/
theorem chartGaugeComparisonHomeomorph_coordinate (p : (π F E) ⁻¹' U) :
    a' ((f (chartGaugeComparisonHomeomorph e f U he hf a a' b p).val).2) =
      (b ⟨p.val.proj, p.property⟩ : V ≃ₗ[ℝ] V) (a ((e p.val).2)) := by
  have h := congrArg Prod.snd
    (chartGaugeComparisonHomeomorph_chart e f U he hf a a' b p)
  rw [Trivialization.preimageHomeomorph_apply] at h
  exact (congrArg a' h).trans (a'.apply_symm_apply _)

/-- Forward transport preserves the projection to the original base. -/
theorem chartGaugeComparisonHomeomorph_proj (p : (π F E) ⁻¹' U) :
    (chartGaugeComparisonHomeomorph e f U he hf a a' b p).val.proj =
      p.val.proj := by
  have h := congrArg (fun q : U × F' => q.1.val)
    (chartGaugeComparisonHomeomorph_chart e f U he hf a a' b p)
  simpa only [Trivialization.preimageHomeomorph_apply] using h

/-- Inverse transport also preserves the projection to the original base. -/
theorem chartGaugeComparisonHomeomorph_symm_proj (p : (π F' E') ⁻¹' U) :
    ((chartGaugeComparisonHomeomorph e f U he hf a a' b).symm p).val.proj =
      p.val.proj := by
  have h := chartGaugeComparisonHomeomorph_proj e f U he hf a a' b
    ((chartGaugeComparisonHomeomorph e f U he hf a a' b).symm p)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

variable [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [∀ x, AddCommMonoid (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle F' E'] [e.IsLinear ℝ] [f.IsLinear ℝ]

/-- Transport preserves and reflects nonzero vectors in the original fibres. -/
theorem chartGaugeComparisonHomeomorph_nonzero (p : (π F E) ⁻¹' U) :
    (chartGaugeComparisonHomeomorph e f U he hf a a' b p).val.2 ≠ 0 ↔
      p.val.2 ≠ 0 := by
  let q := chartGaugeComparisonHomeomorph e f U he hf a a' b p
  have heq : (e p.val).2 ≠ 0 ↔ p.val.2 ≠ 0 := by
    rw [← e.continuousLinearEquivAt_apply' (R := ℝ) p.val
      (e.mem_source.mpr (he p.property))]
    exact (e.continuousLinearEquivAt ℝ p.val.proj (he p.property)).map_ne_zero_iff
  have hfq : (f q.val).2 ≠ 0 ↔ q.val.2 ≠ 0 := by
    rw [← f.continuousLinearEquivAt_apply' (R := ℝ) q.val
      (f.mem_source.mpr (hf q.property))]
    exact (f.continuousLinearEquivAt ℝ q.val.proj (hf q.property)).map_ne_zero_iff
  change q.val.2 ≠ 0 ↔ p.val.2 ≠ 0
  calc
    q.val.2 ≠ 0 ↔ (f q.val).2 ≠ 0 := hfq.symm
    _ ↔ a' ((f q.val).2) ≠ 0 := a'.map_ne_zero_iff.symm
    _ ↔ (b ⟨p.val.proj, p.property⟩ : V ≃ₗ[ℝ] V) (a ((e p.val).2)) ≠ 0 := by
      rw [chartGaugeComparisonHomeomorph_coordinate e f U he hf a a' b p]
    _ ↔ a ((e p.val).2) ≠ 0 :=
      (b ⟨p.val.proj, p.property⟩ : V ≃ₗ[ℝ] V).map_ne_zero_iff
    _ ↔ (e p.val).2 ≠ 0 := a.map_ne_zero_iff
    _ ↔ p.val.2 ≠ 0 := heq

/-- The actual vector transport gives an isomorphism of the original
restricted Thom pairs. -/
@[expose] def linearChartGaugeComparisonThomPairIso :
    thomPairOn F E U ≅ thomPairOn F' E' U :=
  TopPair.ofSubsetIso (chartGaugeComparisonHomeomorph e f U he hf a a' b)
    (fun p => by
      change p.val ∈ zeroSectionCompl F E ↔
        (chartGaugeComparisonHomeomorph e f U he hf a a' b p).val ∈
          zeroSectionCompl F' E'
      rw [mem_zeroSectionCompl, mem_zeroSectionCompl]
      exact (chartGaugeComparisonHomeomorph_nonzero e f U he hf a a' b p).symm)

/-- The ambient map of the pair is exactly the constructed original vector
transport, with the original subtype topologies. -/
theorem linearChartGaugeComparisonThomPairIso_hom_fst_apply (p : (π F E) ⁻¹' U) :
    TopPair.Hom.fst (linearChartGaugeComparisonThomPairIso e f U he hf a a' b).hom p =
      chartGaugeComparisonHomeomorph e f U he hf a a' b p := by
  unfold linearChartGaugeComparisonThomPairIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

end Smoothability
