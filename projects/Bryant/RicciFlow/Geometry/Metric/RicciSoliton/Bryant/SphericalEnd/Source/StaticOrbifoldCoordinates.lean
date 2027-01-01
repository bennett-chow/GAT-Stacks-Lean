/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.GeometricModel

/-! # Fixed spatial changes of coordinates for the full geometric source -/
open Set Filter Bamler MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace BryantBlueprint
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
  {sm' : (Y → ℝ) → Prop} {L' : (Y → ℝ) → Y → ℝ}

private theorem heatSolution_pull_homeomorph (E : Y ≃ₜ X)
    (hs : ∀ φ, sm φ → sm' (φ ∘ E))
    (hL : ∀ φ, sm φ → ∀ y, L' (φ ∘ E) y = L φ (E y))
    {a b : ℝ} {φ : X → ℝ} {u : ℝ → X → ℝ}
    (hu : HeatSolutionOn sm (fun _ => L) a b φ u) :
    HeatSolutionOn sm' (fun _ => L') a b (φ ∘ E) (fun r => u r ∘ E) := by
  refine ⟨hu.1.comp (continuous_fst.prodMk (E.continuous.comp continuous_snd)).continuousOn
    (fun z hz => ⟨hz.1, mem_univ _⟩), fun y => hu.2.1 (E y), ?_⟩
  intro t ht
  obtain ⟨hsm,hd⟩ := hu.2.2 t ht
  refine ⟨hs _ hsm, fun y => ?_⟩
  change HasDerivWithinAt (fun r => u r (E y)) (L' (u t ∘ E) y) _ _
  rw [hL _ hsm y]
  exact hd (E y)

/-- A fixed spatial homeomorphism carries the same closed-flow source, the same weak tangent,
and the same minimal heat evolution, provided it intertwines the two smooth generators. -/
theorem CylindricalSourceData.pull_homeomorph {d : X → X → ℝ≥0∞}
    (H : CylindricalSourceData X d sm L) (E : Y ≃ₜ X)
    (hs : ∀ φ : Y → ℝ, sm (φ ∘ E.symm) ↔ sm' φ)
    (hL : ∀ φ : Y → ℝ, sm' φ → ∀ y, L (φ ∘ E.symm) (E y) = L' φ y) :
    CylindricalSourceData Y (fun y z => d (E y) (E z)) sm' L' := by
  obtain ⟨P,hB,hT,hp,e,he⟩ := H
  let e' : SliceCoordinates Y (P.flow.restrict hp) := fun t => E.trans (e t)
  have hk (s : Iio (0:ℝ)) (φ : Y → ℝ) (r : ℝ) (y : Y) :
      kernelEvolutionIn e' s φ r y = kernelEvolutionIn e s (φ ∘ E.symm) r (E y) := by
    unfold kernelEvolutionIn
    split
    · rfl
    · exact (congrArg φ (E.symm_apply_apply y)).symm
  have hinv (φ : X → ℝ) : (φ ∘ E) ∘ E.symm = φ := funext fun x => congrArg φ (E.apply_symm_apply x)
  have hfor (φ : Y → ℝ) : (φ ∘ E.symm) ∘ E = φ := funext fun y => congrArg φ (E.symm_apply_apply y)
  refine ⟨P,hB,hT,hp,e',fun t x y => he.distance t _ _,?_,?_⟩
  · intro s t hst hJ φ hφ hK hn
    have hu := he.solves s t hst hJ _ ((hs φ).2 hφ) (hK.comp_homeomorph E.symm) (fun _ => hn _)
    have hw := heatSolution_pull_homeomorph (L' := L') E
      (fun u h => (hs _).1 ((hinv u).symm ▸ h))
      (fun u h y => by rw [← hL _ ((hs _).1 ((hinv u).symm ▸ h)), hinv]) hu
    rw [hfor] at hw
    have heq : kernelEvolutionIn e' s φ = (fun r => kernelEvolutionIn e s (φ ∘ E.symm) r ∘ E) :=
      funext fun r => funext (hk s φ r)
    rw [heq]
    exact hw
  · intro s t hst hJ φ hφ hK hn w hw hwpos r hr y
    have hu := heatSolution_pull_homeomorph E.symm (fun u h => (hs u).2 h)
      (fun u h x => by simpa only [E.apply_symm_apply] using hL u h (E.symm x)) hw
    have hb := he.minimal s t hst hJ _ ((hs φ).2 hφ) (hK.comp_homeomorph E.symm)
      (fun _ => hn _) _ hu (fun t ht _ => hwpos t ht _) r hr (E y)
    rw [hk]
    simpa only [Function.comp_apply,E.symm_apply_apply] using hb

end BryantBlueprint
