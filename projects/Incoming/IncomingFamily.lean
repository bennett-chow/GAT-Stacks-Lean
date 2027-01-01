/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the original Chow–Lu incoming marking.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmarked
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsource
import TwoSidedCheck

open Set Filter UniformSpace
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace MMPCheck

universe u

/-- Store the proper slice and its marking together, so changing sides does
not require a common space of proper points. The target is the intrinsic
terminal completion. -/
structure Slice (X : Type*) [MetricSpace X] where
  space : Type u
  metric : MetricSpace space
  compact : @CompactSpace space metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  inhabited : Nonempty space
  map : space → X
  continuous : @Continuous space X metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    inferInstance map
  onto : Function.Surjective map

attribute [instance] Slice.metric Slice.compact Slice.inhabited

variable {X : Type*} [MetricSpace X]

/-- The distortion inequality for this slice. -/
def Slice.small (B : Slice X) (ε : ℝ) : Prop :=
  ∀ a b : B.space, |dist a b - dist (B.map a) (B.map b)| < ε

section Physical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type u} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    [T2Space V] [ConnectedSpace V] {Y N : Type*} [TopologicalSpace Y] [TopologicalSpace N]

/-- The slice represents the actual completion. The source homeomorphism
agrees with the original inclusion and the graph map agrees everywhere
with the algebraic map after transporting by the terminal marking. -/
def Represents (g : SmoothRiemannianMetric 𝓘(ℝ, F) V) (p : V → Y)
    (r : Y → N) (e : X ≃ₜ N) (B : Slice.{u} X) : Prop :=
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace V := g.toPseudoMetricSpace
  ∃ (i : Completion V ≃ᵢ B.space) (a : Completion V ≃ₜ Y),
    (∀ x : V, a x = p x) ∧ (∀ z, e (B.map (i z)) = r (a z))

/-- Extend the family outside the physical interval with one reference slice.
Only the values for -T < t < 0 enter the statement. -/
theorem incoming_family [CompactSpace X] [Nonempty X] [CompactSpace Y]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) (hT : 0 < T)
    (p : V → Y) (r : Y → N) (e : X ≃ₜ N) (G : ℝ → N → N → ℝ)
    (hs : nativeDiscPointSource g T p r)
    (hj : nativeDiscPointJoint g T (r ∘ p) e G) :
    (fun y z => dist (e.symm y) (e.symm z)) =
      (fun y z => limUnder (𝓝[<] T) (fun s => G s y z)) ∧
    ∃ B : ℝ → Slice.{u} X, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) p r e (B t)) ∧
      markedAt (fun t => (B t).map) (𝓝[<] 0) := by
  refine ⟨hj.1, ?_⟩
  have make (s : ℝ) (h : s ∈ Ioo 0 T) :
      ∃ B : Slice.{u} X, Represents (g s) p r e B := by
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
    obtain ⟨a, ha, _, hc, _⟩ := hs s h
    have onto : Function.Surjective (r ∘ a) := fun y => (hc.2 y).1
    let B : Slice.{u} X :=
      ⟨Completion V, inferInstance, a.symm.compactSpace,
        Nonempty.map (fun x : V => (x : Completion V)) inferInstance,
        e.symm ∘ r ∘ a, e.symm.continuous.comp hc.1, e.symm.surjective.comp onto⟩
    exact ⟨B, IsometryEquiv.refl _, a, ha, fun z => e.apply_symm_apply (r (a z))⟩
  choose A hA using make
  let B := fun t : ℝ => if h : T + t ∈ Ioo 0 T then A (T + t) h
    else A (T / 2) ⟨half_pos hT, half_lt_self hT⟩
  have hB (t : ℝ) (ht : t ∈ Ioo (-T) 0) : Represents (g (T + t)) p r e (B t) := by
    have h : T + t ∈ Ioo 0 T := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    unfold B
    rw [dite_eq_left h]
    exact hA _ h
  refine ⟨B, hB, ?_⟩
  have shift : Tendsto (fun t : ℝ => T + t) (𝓝[<] 0) (𝓝[<] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa only [add_zero] using h0.const_add T, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_lt_of_neg_right T ht
  intro ε hε
  filter_upwards [shift.eventually (hj.2 ε hε), Ioo_mem_nhdsLT (neg_lt_zero.mpr hT)]
    with t ht ht'
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace V := (g (T + t)).toPseudoMetricSpace
  obtain ⟨_, m, _, _, _, unique, _, hsmall, hbound, _⟩ := ht
  obtain ⟨i, a, ha, hi⟩ := hB t ht'
  have hm : (fun z => e ((B t).map (i z))) = m := by
    apply unique _ (e.continuous.comp ((B t).continuous.comp i.continuous))
    intro x
    simp only [Function.comp_apply, hi, ha]
  intro x y
  obtain ⟨v, rfl⟩ := i.surjective x
  obtain ⟨w, rfl⟩ := i.surjective y
  have h := (hbound v w).trans_lt hsmall
  rw [← hm] at h
  simpa only [Homeomorph.symm_apply_apply, i.isometry.dist_eq] using h

end Physical

/-- Use the actual left and right families on their respective tails. -/
noncomputable def splice (A B : ℝ → Slice.{u} X) (t : ℝ) : Slice.{u} X :=
  if t < 0 then A t else B t

theorem splice_marked (A B : ℝ → Slice.{u} X)
    (ha : markedAt (fun t => (A t).map) (𝓝[<] 0))
    (hb : markedAt (fun t => (B t).map) (𝓝[>] 0)) :
    markedAt (fun t => (splice A B t).map) (𝓝[<] 0) ∧
    markedAt (fun t => (splice A B t).map) (𝓝[>] 0) := by
  constructor
  · intro ε hε
    filter_upwards [ha ε hε, self_mem_nhdsWithin] with t ht hneg
    change (splice A B t).small ε
    rw [splice, ite_eq_left (show t < 0 from hneg)]
    exact ht
  intro ε hε
  filter_upwards [hb ε hε, self_mem_nhdsWithin] with t ht hpos
  change (splice A B t).small ε
  rw [splice, ite_eq_right (not_lt.mpr (le_of_lt (show 0 < t from hpos)))]
  exact ht

end MMPCheck
