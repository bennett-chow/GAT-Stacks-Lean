/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the outgoing Chow–Lu marking.
-/
import IncomingFamily

/-! # The given outgoing family and its common regular labels

Use the identity contraction on an artificial time interval containing
the desired slice in its interior. Compose the resulting source
identification with the actual contraction only after completion.
-/

open Set UniformSpace
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace MMPCheck

universe u

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type u} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [ConnectedSpace V] {X : Type*} [TopologicalSpace X]

/-- The source homeomorphism and its uniqueness suffice for the literal
identity. This covers an identity morphism whose source and target complex
points have different bundled types in the incoming application. -/
theorem outgoing_identity_source {N : Type*} [TopologicalSpace N]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V} {T : ℝ} {p : V → X} {q : X → N}
    (hs : nativeDiscPointSource g T p q) : nativeDiscPointSource g T p id := by
  intro t ht
  obtain ⟨d, hd, hu, _⟩ := hs t ht
  exact ⟨d, hd, hu, ⟨d.continuous, fun _ => d.isConnected_preimage.mpr isConnected_singleton⟩, hu⟩

/-- A different interval may be used at each proper time. For example, one
can take the starting time t/2 and the duration L/2. -/
theorem outgoing_source_of_shifts (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (L : ℝ) (p : V → X)
    (hs : ∀ t ∈ Ioo 0 L, ∃ a T : ℝ, a < t ∧ t < a + T ∧
      nativeDiscPointSource (fun s => g (a + s)) T p id) :
    nativeDiscPointSource g L p id := by
  intro t ht
  obtain ⟨a, T, ha, hT, h⟩ := hs t ht
  have htime : t - a ∈ Ioo 0 T := ⟨sub_pos.mpr ha, by linarith only [hT]⟩
  have hslice := h (t - a) htime
  dsimp only at hslice
  rw [show a + (t - a) = t by ring] at hslice
  exact hslice

variable {Y N G : Type*} [MetricSpace Y] [TopologicalSpace N] [TopologicalSpace G]

/-- The isometry sends the canonical image of each regular label to the
chosen lift. The homeomorphism from the slice to the model identifies
both the regular inclusion and the marking on all completed points. -/
def OutgoingLift (m : SmoothRiemannianMetric 𝓘(ℝ, F) V) (p : V → X)
    (r : X → N) (e : Y ≃ₜ N) (i : G → V) (B : Slice.{u} Y) (a : G → B.space) : Prop :=
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace V := m.toPseudoMetricSpace
  ∃ (j : Completion V ≃ᵢ B.space) (d : B.space ≃ₜ X),
    (∀ v : V, d (j v) = p v) ∧ (∀ x, j (i x) = a x) ∧ ∀ z, e (B.map z) = r (d z)

/-- The metric is the actual proper metric, including distances between
the lifted labels. Continuity and density pass to both sets of labels.
No control of constants as the starting time decreases is needed here. -/
theorem outgoing_family [CompactSpace X] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (L : ℝ) (hL : 0 < L) (p : V → X) (r : X → N)
    (hr : Continuous r) (hsur : Function.Surjective r) (e : Y ≃ₜ N) (i : G → V)
    (hs : ∀ t ∈ Ioo 0 L, ∃ a T : ℝ, a < t ∧ t < a + T ∧
      nativeDiscPointSource (fun s => g (a + s)) T p id) :
    let b := e.symm ∘ r ∘ p ∘ i
    ∃ (B : ℝ → Slice.{u} Y) (a : ∀ t, G → (B t).space),
      (∀ t ∈ Ioo 0 L, Represents (g t) p r e (B t)) ∧
      (∀ t ∈ Ioo 0 L, OutgoingLift (g t) p r e i (B t) (a t)) ∧
      (∀ t ∈ Ioo 0 L, ∀ x, (B t).map (a t x) = b x) ∧
      (∀ t ∈ Ioo 0 L, ∀ x y, edist (a t x) (a t y) = riemannianEDistOf (g t) (i x) (i y)) ∧
      (∀ t ∈ Ioo 0 L, ∀ x y,
        dist (a t x) (a t y) = (riemannianEDistOf (g t) (i x) (i y)).toReal) ∧
      (Continuous i → Continuous b ∧ ∀ t ∈ Ioo 0 L, Continuous (a t)) ∧
      (DenseRange i → DenseRange b ∧ ∀ t ∈ Ioo 0 L, DenseRange (a t)) := by
  intro b
  have source := outgoing_source_of_shifts g L p hs
  have make (s : Ioo 0 L) :
      ∃ (B : Slice.{u} Y) (a : G → B.space), OutgoingLift (g s) p r e i B a := by
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
    obtain ⟨d, hd, _⟩ := source s s.property
    let B : Slice.{u} Y :=
      ⟨Completion V, inferInstance, d.symm.compactSpace,
        Nonempty.map (fun x : V => (x : Completion V)) inferInstance,
        e.symm ∘ r ∘ d, e.symm.continuous.comp (hr.comp d.continuous),
        e.symm.surjective.comp (hsur.comp d.surjective)⟩
    exact ⟨B, fun x => (i x : Completion V), IsometryEquiv.refl _, d, hd,
      fun _ => rfl, fun z => e.apply_symm_apply (r (d z))⟩
  choose C c hc using make
  let ref : ℝ → Ioo 0 L := fun t => if ht : t ∈ Ioo 0 L then ⟨t, ht⟩
    else ⟨L / 2, half_pos hL, half_lt_self hL⟩
  let B := fun t => C (ref t)
  let a : ∀ t, G → (B t).space := fun t => c (ref t)
  have lift (t : ℝ) (ht : t ∈ Ioo 0 L) : OutgoingLift (g t) p r e i (B t) (a t) := by
    have ht' : (ref t : ℝ) = t := by
      unfold ref
      rw [dite_eq_left ht]
    have h := hc (ref t)
    rw [ht'] at h
    exact h
  have mark (t : ℝ) (ht : t ∈ Ioo 0 L) (x : G) : (B t).map (a t x) = b x := by
    obtain ⟨j, d, hd, hx, hm⟩ := lift t ht
    apply e.injective
    rw [← hx, hm, hd]
    exact (e.apply_symm_apply _).symm
  have metric (t : ℝ) (ht : t ∈ Ioo 0 L) (x y : G) :
      edist (a t x) (a t y) = riemannianEDistOf (g t) (i x) (i y) := by
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g t).toPseudoMetricSpace
    obtain ⟨j, _, _, hx, _⟩ := lift t ht
    rw [← hx, ← hx, j.isometry.edist_eq, Completion.edist_eq, (g t).toPseudoMetricSpace_edist]
  have hmid : L / 2 ∈ Ioo 0 L := ⟨half_pos hL, half_lt_self hL⟩
  have hb : (B (L / 2)).map ∘ a (L / 2) = b := funext (mark _ hmid)
  refine ⟨B, a, ?_, lift, mark, metric, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, d, hd, _, hm⟩ := lift t ht
    exact ⟨j, j.toHomeomorph.trans d, hd, fun z => hm (j z)⟩
  · intro t ht x y
    rw [dist_edist, metric t ht]
  · intro hi
    have cont (t : ℝ) (ht : t ∈ Ioo 0 L) : Continuous (a t) := by
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
      let : PseudoMetricSpace V := (g t).toPseudoMetricSpace
      obtain ⟨j, _, _, hx, _⟩ := lift t ht
      rw [← funext hx]
      exact j.continuous.comp ((Completion.continuous_coe V).comp hi)
    exact ⟨hb ▸ (B (L / 2)).continuous.comp (cont _ hmid), cont⟩
  intro hi
  have dense (t : ℝ) (ht : t ∈ Ioo 0 L) : DenseRange (a t) := by
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g t).toPseudoMetricSpace
    obtain ⟨j, _, _, hx, _⟩ := lift t ht
    rw [← funext hx]
    exact j.surjective.denseRange.comp
      (Completion.denseRange_coe.comp hi (Completion.continuous_coe V)) j.continuous
  refine ⟨?_, dense⟩
  rw [← hb]
  exact (B (L / 2)).onto.denseRange.comp (dense _ hmid) (B (L / 2)).continuous

end MMPCheck
