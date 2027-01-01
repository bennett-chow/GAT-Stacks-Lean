/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechRepresentationEvaluation
public import Smoothability.Topology.CocycleBundleDivision

/-! # Original represented-bundle charts from continuous principal sections

The chart lives on the existing represented total-space topology. Its inverse
is original principal evaluation. Continuity of the forward coordinates is
proved in a common original local chart, never from raw stored coordinates.
-/

public section
noncomputable section
open Bundle Set TopologicalSpace
open scoped Topology

namespace Smoothability

variable {𝕜 X ι G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (U : ι → Opens X)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (hU : (⋃ i, (U i : Set X)) = Set.univ)
  (ρ : G →ₜ* (F →L[𝕜] F))

local notation "Z" => cechCocycleBundleCore U g hg hU
local notation "W" => cechRepresentationVectorBundleCore U g hg hU ρ

/-- An equal-base principal point reads a represented vector independently of
the chosen original local chart. No chart-domain restriction is needed for this algebra. -/
theorem cechRepresentationCoordinates_eq_localTriv
    (i : ι) (p : (Z).TotalSpace) (q : (W).TotalSpace) (h : p.proj = q.proj) :
    ρ ((id (α := G) p.2)⁻¹) q.2 =
      ρ (((Z).localTriv i p).2⁻¹) (((W).localTriv i q).2) := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, v⟩
  change x = y at h
  subst y
  change G at a
  change F at v
  change ρ a⁻¹ v = ρ ((cechExtendedTransition U g (cechCoverIndex U hU x) i x * a)⁻¹)
    (ρ (cechExtendedTransition U g (cechCoverIndex U hU x) i x) v)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one]

variable (V : Opens X) (σ : C(V, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (hσ : ∀ x : V, (σ x).proj = x.val)

include hσ in
/-- Section-relative coordinates are continuous on the original full inverse
image of the section domain. -/
theorem continuous_cechRepresentationSectionCoordinates :
    Continuous (fun p : (π F (W).Fiber) ⁻¹' (V : Set X) =>
      ρ ((id (α := G) (σ ⟨p.val.proj, p.property⟩).2)⁻¹) p.val.2) := by
  let D := (π F (W).Fiber) ⁻¹' (V : Set X)
  have hb : Continuous (fun p : D => (⟨p.val.proj, p.property⟩ : V)) :=
    ((FiberBundle.continuous_proj F (W).Fiber).comp continuous_subtype_val).subtype_mk _
  have hs : Continuous (fun p : D => σ ⟨p.val.proj, p.property⟩) := σ.continuous.comp hb
  apply continuous_iff_continuousAt.mpr
  intro p
  let i := cechCoverIndex U hU p.val.proj
  have hp : p.val ∈ ((W).localTriv i).source :=
    ((W).localTriv i).mem_source.mpr (cechCoverIndex_mem U hU p.val.proj)
  have hsp : σ ⟨p.val.proj, p.property⟩ ∈ ((Z).localTriv i).source := by
    change (σ ⟨p.val.proj, p.property⟩).proj ∈ U i
    exact (hσ ⟨p.val.proj, p.property⟩).symm ▸ cechCoverIndex_mem U hU p.val.proj
  have ha : ContinuousAt (fun q : D =>
      (Z).localTriv i (σ ⟨q.val.proj, q.property⟩)) p :=
    (((Z).localTriv i).continuousAt hsp).comp
      (f := fun q : D => σ ⟨q.val.proj, q.property⟩) hs.continuousAt
  have hv := (((W).localTriv i).continuousAt hp).comp
    (continuous_subtype_val.continuousAt : ContinuousAt (fun q : D => q.val) p)
  have hc := (ρ.continuous.continuousAt.comp ha.snd.inv).clm_apply hv.snd
  convert hc using 1
  ext q
  exact cechRepresentationCoordinates_eq_localTriv U g hg hU ρ i
    (σ ⟨q.val.proj, q.property⟩) q.val (hσ _)

include hσ in
/-- Original principal evaluation reconstructs the represented vector
continuously, with the original base coordinate. -/
theorem continuous_cechRepresentationSectionVector :
    Continuous (fun p : V × F =>
      (⟨p.1.val, ρ (id (α := G) (σ p.1).2) p.2⟩ : (W).TotalSpace)) := by
  have hin : Continuous (fun p : V × F => (σ p.1, p.2)) :=
    (σ.continuous.comp (continuous_fst : Continuous (fun p : V × F => p.1))).prodMk
      continuous_snd
  have hc : Continuous (fun p : V × F =>
      cechRepresentationEvaluation U g hg hU ρ (σ p.1, p.2)) :=
    (cechRepresentationEvaluation U g hg hU ρ).continuous.comp hin
  apply hc.congr
  intro p
  change (⟨(σ p.1).proj, ρ (id (α := G) (σ p.1).2) p.2⟩ : (W).TotalSpace) =
    ⟨p.1.val, ρ (id (α := G) (σ p.1).2) p.2⟩
  exact congrArg (fun x : X => (⟨x, ρ (id (α := G) (σ p.1).2) p.2⟩ : (W).TotalSpace)) (hσ p.1)

/-- A continuous local principal section gives a genuine linear trivialization
of the SAME represented bundle, with full product target over its domain. -/
@[expose] def cechRepresentationTrivializationOfSection :
    Trivialization F (π F (W).Fiber) := by
  classical
  have hinv (a : G) (v : F) : ρ a (ρ a⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hinv' (a : G) (v : F) : ρ a⁻¹ (ρ a v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  exact {
    toFun := fun p => (p.proj, if hp : p.proj ∈ V then
      ρ ((id (α := G) (σ ⟨p.proj, hp⟩).2)⁻¹) p.2 else 0)
    invFun := fun p => ⟨p.1, id (α := F)
      (if hp : p.1 ∈ V then ρ (id (α := G) (σ ⟨p.1, hp⟩).2) p.2 else 0)⟩
    source := (π F (W).Fiber) ⁻¹' (V : Set X)
    target := (V : Set X) ×ˢ (Set.univ : Set F)
    map_source' := fun _ hp => ⟨hp, Set.mem_univ _⟩
    map_target' := fun _ hp => hp.1
    left_inv' := by
      rintro ⟨x, v⟩ hp
      change x ∈ V at hp
      simp only [dite_eq_left hp]
      apply congrArg (TotalSpace.mk x)
      change ρ (id (α := G) (σ ⟨x, hp⟩).2) (ρ ((id (α := G) (σ ⟨x, hp⟩).2)⁻¹) v) = v
      exact hinv (id (α := G) (σ ⟨x, hp⟩).2) (id (α := F) v)
    right_inv' := by
      rintro ⟨x, v⟩ hp
      change x ∈ V ∧ v ∈ (Set.univ : Set F) at hp
      simp only [dite_eq_left hp.1]
      apply Prod.ext
      · rfl
      · dsimp only [Prod.snd]
        rw [dite_eq_left hp.1]
        change ρ ((id (α := G) (σ ⟨x, hp.1⟩).2)⁻¹) (ρ (id (α := G) (σ ⟨x, hp.1⟩).2) v) = v
        exact hinv' (id (α := G) (σ ⟨x, hp.1⟩).2) v
    open_source := V.isOpen.preimage (FiberBundle.continuous_proj F (W).Fiber)
    open_target := V.isOpen.prod isOpen_univ
    continuousOn_toFun := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have hc := ((FiberBundle.continuous_proj F (W).Fiber).comp continuous_subtype_val).prodMk
        (continuous_cechRepresentationSectionCoordinates U g hg hU ρ V σ hσ)
      apply hc.congr
      intro p
      have hp : p.val.proj ∈ V := p.property
      simp only [Set.domRestrict, dite_eq_left hp]
      rfl
    continuousOn_invFun := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have ht : Continuous (fun p : (V : Set X) ×ˢ (Set.univ : Set F) =>
          ((⟨p.val.1, p.property.1⟩ : V), p.val.2)) :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      apply ((continuous_cechRepresentationSectionVector U g hg hU ρ V σ hσ).comp ht).congr
      intro p
      have hp : p.val.1 ∈ V := p.property.1
      simp only [Set.domRestrict, dite_eq_left hp]
      rfl
    baseSet := V
    open_baseSet := V.isOpen
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

local notation "T" => cechRepresentationTrivializationOfSection U g hg hU ρ V σ hσ

/-- The section's original domain is retained exactly. -/
@[simp] theorem cechRepresentationTrivializationOfSection_baseSet :
    (T).baseSet = (V : Set X) := rfl

/-- The source contains every original represented vector over the section domain. -/
theorem cechRepresentationTrivializationOfSection_source :
    (T).source = (π F (W).Fiber) ⁻¹' (V : Set X) := rfl

/-- The target is the full model fibre over the original section domain. -/
theorem cechRepresentationTrivializationOfSection_target :
    (T).target = (V : Set X) ×ˢ (Set.univ : Set F) := rfl

/-- Original stored-fibre coordinates are multiplied by the represented inverse
section coordinate, not by a newly selected bundle comparison. -/
theorem cechRepresentationTrivializationOfSection_apply
    (p : (W).TotalSpace) (hp : p.proj ∈ V) :
    (T) p = (p.proj, ρ ((id (α := G) (σ ⟨p.proj, hp⟩).2)⁻¹) p.2) := by
  classical
  change (p.proj, if _ : p.proj ∈ V then _ else _) = _
  rw [dite_eq_left hp]

/-- The actual chart inverse is exactly original principal evaluation. -/
theorem cechRepresentationTrivializationOfSection_symm_apply
    (x : V) (v : F) :
    (T).toOpenPartialHomeomorph.symm (x.val, v) =
      cechRepresentationEvaluation U g hg hU ρ (σ x, v) := by
  classical
  change (⟨x.val, if hx : x.val ∈ V then
      ρ (id (α := G) (σ ⟨x.val, hx⟩).2) v else 0⟩ : (W).TotalSpace) =
    ⟨(σ x).proj, ρ (id (α := G) (σ x).2) v⟩
  have hif : (if hx : x.val ∈ V then
      ρ (id (α := G) (σ ⟨x.val, hx⟩).2) v else 0 : F) =
        ρ (id (α := G) (σ x).2) v := dite_eq_left x.property
  exact (congrArg (fun w : F => (⟨x.val, w⟩ : (W).TotalSpace)) hif).trans
    (congrArg (fun y : X =>
      (⟨y, ρ (id (α := G) (σ x).2) v⟩ : (W).TotalSpace)) (hσ x).symm)

/-- The new chart is linear on each of the original represented fibres. -/
instance cechRepresentationTrivializationOfSection_isLinear : (T).IsLinear 𝕜 where
  linear x hx := by
    classical
    change x ∈ V at hx
    change IsLinearMap 𝕜 (fun v : (W).Fiber x =>
      if h : x ∈ V then ρ ((id (α := G) (σ ⟨x, h⟩).2)⁻¹) v else 0)
    simp only [dite_eq_left hx]
    exact (ρ ((id (α := G) (σ ⟨x, hx⟩).2)⁻¹)).toLinearMap.isLinear

/-- Evaluation and section coordinates are actual inverses on the whole model fibre. -/
theorem cechRepresentationTrivializationOfSection_evaluation
    (x : V) (v : F) :
    (T) (cechRepresentationEvaluation U g hg hU ρ (σ x, v)) = (x.val, v) := by
  rw [← cechRepresentationTrivializationOfSection_symm_apply U g hg hU ρ V σ hσ x v]
  exact (T).apply_symm_apply ((T).mem_target.mpr x.property)

variable (V' : Opens X) (τ : C(V', (cechCocycleBundleCore U g hg hU).TotalSpace))
  (hτ : ∀ x : V', (τ x).proj = x.val)

/-- The exact transition from the first section chart to the second is the
representation of original principal division, in the order target⁻¹ * source. -/
theorem cechRepresentationTrivializationOfSection_coordChangeL
    (x : X) (hx : x ∈ V) (hx' : x ∈ V') :
    ((T).coordChangeL 𝕜
      (cechRepresentationTrivializationOfSection U g hg hU ρ V' τ hτ) x : F →L[𝕜] F) =
      ρ (cechCocycleBundleDivision U hU g hg
        ⟨(τ ⟨x, hx'⟩, σ ⟨x, hx⟩), (hτ ⟨x, hx'⟩).trans (hσ ⟨x, hx⟩).symm⟩) := by
  apply ContinuousLinearMap.ext
  intro v
  change ((T).coordChangeL 𝕜
    (cechRepresentationTrivializationOfSection U g hg hU ρ V' τ hτ) x) v = _
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ ⟨hx, hx'⟩,
    cechRepresentationTrivializationOfSection_symm_apply U g hg hU ρ V σ hσ ⟨x, hx⟩ v]
  have hp : (cechRepresentationEvaluation U g hg hU ρ (σ ⟨x, hx⟩, v)).proj ∈ V' := by
    change (σ ⟨x, hx⟩).proj ∈ V'
    rw [hσ]
    exact hx'
  rw [cechRepresentationTrivializationOfSection_apply U g hg hU ρ V' τ hτ _ hp]
  change ρ ((id (α := G) (τ ⟨(σ ⟨x, hx⟩).proj, hp⟩).2)⁻¹)
    (ρ (id (α := G) (σ ⟨x, hx⟩).2) v) =
      ρ ((id (α := G) (τ ⟨x, hx'⟩).2)⁻¹ * (id (α := G) (σ ⟨x, hx⟩).2)) v
  have he : (⟨(σ ⟨x, hx⟩).proj, hp⟩ : V') = ⟨x, hx'⟩ := Subtype.ext (hσ _)
  rw [he, map_mul, mul_apply_eq_comp]

end Smoothability
