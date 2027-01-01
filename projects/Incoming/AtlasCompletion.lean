/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transfer to the intrinsic completion of the chosen target open.
-/
import AtlasMetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap

/-! # The marked completion of the chosen target open

The biholomorphism goes from the retained source open D to the given
target open S. Pull the metric back by the inverse. The same isometry of
completions compares all continuous markings and transports the native
marked limit, so its common-limit clause can be used on S itself.
-/

noncomputable section

open Manifold UniformSpace Filter
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.ComplexDifferential ComplexManifold
open scoped Manifold ContDiff Topology

namespace MMPCheck

private theorem atlas_transfer_limit {D S N : Type*}
    [PseudoMetricSpace D] [PseudoMetricSpace S] [TopologicalSpace N]
    (f : D ≃ S) (i : Completion D ≃ᵢ Completion S)
    (hi : ∀ x : D, i x = (f x : Completion S))
    (hk : ∀ y : S, i.symm y = (f.symm y : Completion D))
    (p : D → N) (q : S → N) (hf : ∀ x, q (f x) = p x)
    {T : ℝ} {G : ℝ → N → N → ℝ}
    (hm : nativeDiscMarkedLimit (fun x : D => (x : Completion D)) p T G) :
    nativeDiscMarkedLimit (fun y : S => (y : Completion S)) q T G := by
  obtain ⟨e, he, hu, hlim, hd, huniq⟩ := hm
  let a := i.symm.toHomeomorph.trans e
  refine ⟨a, ?_, ?_, ?_⟩
  · intro y
    change e (i.symm (y : Completion S)) = q y
    rw [hk, he, ← hf, f.apply_symm_apply]
  · intro u hc hv
    have h : u ∘ i = e := hu _ (hc.comp i.continuous) (fun x => by
      rw [Function.comp_apply, hi, hv, hf])
    funext z
    change u z = e (i.symm z)
    rw [← congrFun h (i.symm z), Function.comp_apply, i.apply_symm_apply]
  intro δ
  have hδ : δ = fun y z => dist (e.symm y) (e.symm z) :=
    funext fun y => funext fun z => i.dist_eq _ _
  rw [hδ]
  exact ⟨hlim, hd, huniq⟩

attribute [local instance] ComplexManifold.realIsManifold

universe u

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {D S : Type u} [TopologicalSpace D] [TopologicalSpace S]
    [ChartedSpace F D] [ChartedSpace F S]
    [IsManifold 𝓘(ℂ, F) ∞ D] [IsManifold 𝓘(ℂ, F) ∞ S]
    [T2Space D] [ConnectedSpace D]

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- Use the biholomorphism from the retained chart comparison. For the
actual open, p is the algebraic marking and q the target inclusion.
Every pair of homeomorphisms extending them agrees through the isometry
on all completion points, and gives the same distance on the target. -/
theorem atlas_marked_completion (f : D ≃ₘ⟮IC, IC⟯ S) (k : SmoothRiemannianMetric II D)
    {N : Type*} [TopologicalSpace N] (p : D → N) (q : S → N)
    (hf : ∀ x, q (f x) = p x) :
    let b : S ≃ₘ⟮II, II⟯ D :=
      ⟨f.symm.toEquiv, SchwarzPotential.contMDiff_real_of_complex f.symm.contMDiff,
        SchwarzPotential.contMDiff_real_of_complex f.contMDiff⟩
    let : T2Space S := f.toHomeomorph.t2Space
    let h := Diffeomorph.pullbackMetricCross k b
    let : ConnectedSpace S := f.surjective.connectedSpace f.continuous
    let : LocallyCompactSpace D := Manifold.locallyCompact_of_finiteDimensional II
    let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace D := k.toPseudoMetricSpace
    let : PseudoMetricSpace S := h.toPseudoMetricSpace
    ∃ i : Completion D ≃ᵢ Completion S,
      (∀ x : D, i x = (f x : Completion S)) ∧
      (∀ y : S, i.symm y = (f.symm y : Completion D)) ∧
      (∀ j : Completion D ≃ᵢ Completion S, (∀ x : D, j x = (f x : Completion S)) → j = i) ∧
      (∀ (e : Completion D ≃ₜ N) (a : Completion S ≃ₜ N),
        (∀ x : D, e x = p x) → (∀ y : S, a y = q y) →
        (∀ z, a (i z) = e z) ∧ (∀ z, e (i.symm z) = a z) ∧
        (∀ y, i (e.symm y) = a.symm y) ∧
        ∀ y z, dist (a.symm y) (a.symm z) = dist (e.symm y) (e.symm z)) ∧
      ∀ {T : ℝ} {G : ℝ → N → N → ℝ},
        nativeDiscMarkedLimit (fun x : D => (x : Completion D)) p T G →
        nativeDiscMarkedLimit (fun y : S => (y : Completion S)) q T G := by
  intro b _ h
  let : ConnectedSpace S := f.surjective.connectedSpace f.continuous
  let : LocallyCompactSpace D := Manifold.locallyCompact_of_finiteDimensional II
  let : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace D := k.toPseudoMetricSpace
  let : PseudoMetricSpace S := h.toPseudoMetricSpace
  obtain ⟨r, hr, _⟩ := (atlas_completion b k).2.1
  let i := r.symm
  have hi (x : D) : i x = (f x : Completion S) := by
    apply r.injective
    change r (r.symm (x : Completion D)) = r (f x : Completion S)
    rw [r.apply_symm_apply, hr]
    exact congrArg (fun y : D => (y : Completion D)) (f.symm_apply_apply x).symm
  have hk (y : S) : i.symm y = (f.symm y : Completion D) := hr y
  refine ⟨i, hi, hk, ?_, ?_, fun hm => atlas_transfer_limit f.toEquiv i hi hk p q hf hm⟩
  · intro j hj
    have he : (j : Completion D → Completion S) = i :=
      Completion.denseRange_coe.equalizer j.continuous i.continuous
        (funext fun x => (hj x).trans (hi x).symm)
    exact IsometryEquiv.ext (congrFun he)
  intro e a he ha
  let : T2Space N := e.t2Space
  have heq : a ∘ i = e :=
    Completion.denseRange_coe.equalizer (a.continuous.comp i.continuous) e.continuous
      (funext fun x => by simp only [Function.comp_apply, hi, ha, hf, he])
  have hmark (z : Completion D) : a (i z) = e z := congrFun heq z
  have hinv (y : N) : i (e.symm y) = a.symm y := by
    apply a.injective
    rw [hmark, e.apply_symm_apply, a.apply_symm_apply]
  refine ⟨hmark, ?_, hinv, ?_⟩
  · intro z
    rw [← hmark, i.apply_symm_apply]
  intro y z
  rw [← hinv, ← hinv, i.dist_eq]

end MMPCheck

end
