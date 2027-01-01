/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the projective chart test.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit

/-! # Restrict the given immersion to an ordinary open

The projective patch, all degree-zero values and the full-rank coordinate
map are inherited because the inverse charts agree on a neighborhood.
-/

noncomputable section

open Set Filter Manifold CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

/-- This can be applied twice to the nested opens representing the inverse
image of the chosen target open. -/
theorem retained_immersion {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (i : X ⟶ Proj 𝒜) {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (m : V → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (hi : nativeDiscPointImmersion 𝒜 i v hv F m ε) (D : TopologicalSpace.Opens V) :
    nativeDiscPointImmersion 𝒜 i v hv F (fun y : D => m y.val) (fun y => ε y.val) := by
  intro x c
  let p := (chartAt F x.val).symm
  let q := (Subtype.val : D → V) ∘ c.symm
  have he : EqOn p q c.target :=
    (chartAt F x.val).subtypeRestr_symm_eqOn (U := D) ⟨x⟩
  have hp : p =ᶠ[𝓝 (c x)] q :=
    he.eventuallyEq_of_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source F x)))
  obtain ⟨b, hb, hr⟩ := hi x.val
  let T := nativeDiscPatchEval 𝒜 i m ε (v b)
  let Z := fun y k => T (Away.isLocalizationElem (hv b) (hv k)) y
  have hpatch : nativeDiscRegularPatch 𝒜 i v hv (m ∘ p) (fun t => ε (p t)) (c x) b := hb
  refine ⟨b, ⟨?_, ?_, ?_⟩, ?_⟩
  · change ∀ᶠ y in 𝓝 (c x), i (m (q y)) ∈ Proj.basicOpen 𝒜 (v b)
    filter_upwards [hp, hpatch.1] with y hy h
    rw [← hy]
    exact h
  · intro a
    let t := T (algebraMap (𝒜 0) (Away 𝒜 (v b)) a)
    change ∀ᶠ y in 𝓝 (c x), t (q y) = t (q (c x))
    filter_upwards [hp, hpatch.2.1 a] with y hy h
    rw [← hy, ← hp.self_of_nhds]
    exact h
  · intro k
    let t := T (Away.isLocalizationElem (hv b) (hv k))
    change ContDiffAt ℂ ∞ (t ∘ q) (c x)
    have h : ContDiffAt ℂ ∞ (t ∘ p) (c x) := hpatch.2.2 k
    exact h.congr_of_eventuallyEq (hp.symm.fun_comp t)
  · change Function.Injective (fderiv ℂ (Z ∘ q) (c x))
    rw [← (hp.fun_comp Z).fderiv_eq]
    exact hr

end MMPCheck

end
