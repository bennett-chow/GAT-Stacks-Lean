/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.PlanarJordan.RegularCurve

/-! Isolating and parametrizing a component of a compact regular plane level.
No connectedness of the entire level is assumed. -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.PlanarJordan
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem isolate_regular_level_circle_fin_two
    {f : (Fin 2 → ℝ) → ℝ} {U : Set (Fin 2 → ℝ)} {a : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hc : IsCompact {x | x ∈ U ∧ f x = a})
    (hr : ∀ x ∈ U, f x = a → fderiv ℝ f x ≠ 0)
    {p : Fin 2 → ℝ} (hp : p ∈ U) (hpa : f p = a) :
    ∃ V : Set (Fin 2 → ℝ), ∃ γ : AddCircle (1 : ℝ) → (Fin 2 → ℝ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ γ ∧
      range γ = {x | x ∈ V ∧ f x = a} := by
  let O : TopologicalSpace.Opens (Fin 2 → ℝ) := ⟨U, hU⟩
  let g : O → ℝ := fun x => f x.val
  have hg : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞ g := by
    intro x
    exact contMDiffAt_subtype_iff.mpr
      ((hf.contDiffAt (hU.mem_nhds x.property)).contMDiffAt)
  have hdg (x : O) : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) g x =
      fderiv ℝ f x.val := by
    rw [DifferentialGeometry.mfderiv_restrict_open, mfderiv_eq_fderiv]
    ext v
    rfl
  have hgr (x : O) (hx : g x = a) : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) g x ≠ 0 := by
    rw [hdg]
    exact hr x.val x.property hx
  let _ := DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace
    𝓘(ℝ, Fin 2 → ℝ) hg hgr
  let _ := DifferentialGeometry.Manifold.RegularLevel.levelIsManifold
    𝓘(ℝ, Fin 2 → ℝ) hg hgr
  let L := {x : O // g x = a}
  let j : L → (Fin 2 → ℝ) := fun x => x.val.val
  have hj : Topology.IsInducing j :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have hrange : range j = {x | x ∈ U ∧ f x = a} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.property, y.property⟩
    · rintro ⟨hx, hfx⟩
      exact ⟨⟨⟨x, hx⟩, hfx⟩, rfl⟩
  let : CompactSpace L := isCompact_univ_iff.mp
    (hj.isCompact_iff.mpr (by simpa only [image_univ, hrange] using hc))
  let : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace (MorseModel 1) L
  let q : L := ⟨⟨p, hp⟩, hpa⟩
  let C : Set L := connectedComponent q
  have hC : IsCompact C := isClosed_connectedComponent.isCompact
  obtain ⟨W, hW, hCW⟩ := hj.image_eq_isOpen_inter_range (isOpen_connectedComponent (x := q))
  let V := U ∩ W
  have heq : j '' C = {x | x ∈ V ∧ f x = a} := by
    rw [hCW, hrange]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, V]
    tauto
  have hcomp : IsCompact {x | x ∈ V ∧ f x = a} :=
    heq ▸ hC.image hj.continuous
  have hconn : IsConnected {x | x ∈ V ∧ f x = a} :=
    heq ▸ isConnected_connectedComponent.image j hj.continuous.continuousOn
  have hpV : p ∈ V := by
    have hm : p ∈ j '' C := ⟨q, mem_connectedComponent, rfl⟩
    exact (heq ▸ hm).1
  obtain ⟨γ, hγ, hγrange⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (by simp : Module.finrank ℝ (Fin 2 → ℝ) = 2) (hU.inter hW)
    (hf.mono inter_subset_left) hcomp hconn
    (fun x hx hfx => hr x hx.1 hfx)
  exact ⟨V, γ, hU.inter hW, hpV, inter_subset_left, hγ, hγrange⟩

/-- Every point of a compact regular planar level lies on an isolated smooth
circle component. The isolating open set is supplied, so the circle inherits
the original defining function locally. -/
theorem exists_isolated_circle_of_compact_regular_level_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → ℝ} {U : Set E} {a : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hc : IsCompact {x | x ∈ U ∧ f x = a})
    (hr : ∀ x ∈ U, f x = a → fderiv ℝ f x ≠ 0)
    {p : E} (hp : p ∈ U) (hpa : f p = a) :
    ∃ V : Set E, ∃ γ : AddCircle (1 : ℝ) → E,
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ ∧
      range γ = {x | x ∈ V ∧ f x = a} := by
  let A : (Fin 2 → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim.symm)
  have hreg (x : Fin 2 → ℝ) (hx : x ∈ A ⁻¹' U) (hfx : (f ∘ A) x = a) :
      fderiv ℝ (f ∘ A) x ≠ 0 := by
    rw [fderiv_comp x ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      A.differentiableAt, A.fderiv]
    intro hz
    apply hr (A x) hx hfx
    ext v
    have h := congrArg (fun B : (Fin 2 → ℝ) →L[ℝ] ℝ => B (A.symm v)) hz
    simpa using h
  have hcompact : IsCompact {x | x ∈ A ⁻¹' U ∧ (f ∘ A) x = a} :=
    A.toHomeomorph.isCompact_preimage.mpr hc
  obtain ⟨V, γ, hV, hpV, hVU, hγ, hγrange⟩ := isolate_regular_level_circle_fin_two
    (hU.preimage A.continuous) (hf.comp A.contDiff.contDiffOn (fun _ hx => hx))
    hcompact hreg (p := A.symm p) (by simpa using hp) (by simpa using hpa)
  have hAsmooth : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) ∞ A := A.contDiff.contMDiff
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (A ∘ γ) :=
    hAsmooth.comp hγ.contMDiff
  have himm : IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (A ∘ γ) := by
    apply DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
      (by simp) hsm
    intro x
    rw [mfderiv_comp x (hAsmooth.mdifferentiableAt (by simp))
      (hγ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, A.fderiv]
    exact A.injective.comp ((hγ.isImmersion.isImmersionAt x).mfderiv_injective (by simp))
  have hemb : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (A ∘ γ) :=
    ⟨himm, A.toHomeomorph.isEmbedding.comp hγ.isEmbedding⟩
  refine ⟨A '' V, A ∘ γ, A.toHomeomorph.isOpenMap V hV,
    ⟨A.symm p, hpV, A.apply_symm_apply p⟩, ?_, hemb, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    exact hVU hx
  · rw [range_comp, hγrange]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hfx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hfx⟩
      exact ⟨x, ⟨hx, hfx⟩, rfl⟩

/-- The complex-plane specialization of regular-level component extraction. -/
theorem exists_isolated_circle_of_compact_regular_level
    {f : ℂ → ℝ} {U : Set ℂ} {a : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hc : IsCompact {x | x ∈ U ∧ f x = a})
    (hr : ∀ x ∈ U, f x = a → fderiv ℝ f x ≠ 0)
    {p : ℂ} (hp : p ∈ U) (hpa : f p = a) :
    ∃ V : Set ℂ, ∃ γ : AddCircle (1 : ℝ) → ℂ,
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧
      range γ = {x | x ∈ V ∧ f x = a} :=
  exists_isolated_circle_of_compact_regular_level_of_finrank_eq_two
    Complex.finrank_real_complex hU hf hc hr hp hpa

end RicciFlow.VolumeDichotomy
