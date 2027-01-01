/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularPartHeat

/-! # Transport of compact chart pieces on a common time band

Disjointness is tested in the original regular spacetime, which is Hausdorff.
Continuity at each point of a compact core gives uniform control on later slices.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Two disjoint compact images at one parameter stay disjoint nearby. -/
private theorem eventually_disjoint_moving_compacts {T A B Z : Type*}
    [TopologicalSpace T] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z] [T2Space Z]
    (f : T × A → Z) (g : T × B → Z) (hf : Continuous f) (hg : Continuous g)
    {K : Set A} {L : Set B} (hK : IsCompact K) (hL : IsCompact L) (s : T)
    (hdis : Disjoint ((fun x => f (s, x)) '' K) ((fun y => g (s, y)) '' L)) :
    ∀ᶠ t in 𝓝 s, Disjoint ((fun x => f (t, x)) '' K) ((fun y => g (t, y)) '' L) := by
  have hF : Continuous (fun z : T × (A × B) => f (z.1, z.2.1)) :=
    hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hG : Continuous (fun z : T × (A × B) => g (z.1, z.2.2)) :=
    hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have he := (hK.prod hL).eventually_forall_of_forall_eventually
    (x₀ := s) (P := fun t u => f (t, u.1) ≠ g (t, u.2)) fun u hu =>
      (isOpen_ne_fun hF hG).mem_nhds fun eq =>
        Set.disjoint_left.mp hdis (mem_image_of_mem _ hu.1) ⟨u.2, hu.2, eq.symm⟩
  filter_upwards [he] with t ht
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  exact ht (x, y) ⟨hx, hy⟩ heq.symm

section Charts
universe u
variable {I J : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual point on a chart tube takes values in Hausdorff regular spacetime. -/
private def regularTube (φ : F.RegularChart) (ht : ∀ t ∈ J, t ∈ φ.openTimes)
    (z : J × φ.Carrier) : F.regularPart :=
  ⟨φ.toSpaceTime (z.2, ⟨z.1, (ht z.1 z.1.2).1⟩),
    φ.isRegularPoint _ (ht z.1 z.1.2).2⟩

private theorem continuous_regularTube (φ : F.RegularChart) (ht : ∀ t ∈ J, t ∈ φ.openTimes) :
    Continuous (regularTube φ ht) :=
  (φ.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_snd.prodMk
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _))).subtype_mk _

/-- Ordinary compact pieces in two original charts do not acquire an overlap
as time approaches the chosen slice. No Hausdorff assumption on the singular part enters. -/
theorem regular_charts_eventually_disjoint_compact_images (φ ψ : F.RegularChart)
    (hφ : ∀ t ∈ J, t ∈ φ.openTimes) (hψ : ∀ t ∈ J, t ∈ ψ.openTimes)
    (K : Set φ.Carrier) (L : Set ψ.Carrier) (hK : IsCompact K) (hL : IsCompact L) (s : J)
    (hdis : Disjoint (φ.slice ⟨s, (hφ s s.2).1⟩ '' K) (ψ.slice ⟨s, (hψ s s.2).1⟩ '' L)) :
    ∀ᶠ (t : J) in 𝓝 s, Disjoint (φ.slice ⟨t, (hφ t t.2).1⟩ '' K)
      (ψ.slice ⟨t, (hψ t t.2).1⟩ '' L) := by
  have equiv (t : J) :
      Disjoint ((fun x => regularTube φ hφ (t, x)) '' K)
          ((fun y => regularTube ψ hψ (t, y)) '' L) ↔
        Disjoint (φ.slice ⟨t, (hφ t t.2).1⟩ '' K) (ψ.slice ⟨t, (hψ t t.2).1⟩ '' L) := by
    constructor
    · intro hd
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      apply Set.disjoint_left.mp hd (mem_image_of_mem _ hx)
      refine ⟨y, hy, Subtype.ext ?_⟩
      change (⟨_, ψ.slice _ y⟩ : F.SpaceTime) = ⟨_, φ.slice _ x⟩
      rw [he]
    · intro hd
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      apply Set.disjoint_left.mp hd (mem_image_of_mem _ hx)
      refine ⟨y, hy, ?_⟩
      have hh := congrArg Subtype.val he
      exact eq_of_heq (SpaceTime.mk.inj hh).2
  exact (eventually_disjoint_moving_compacts _ _ (continuous_regularTube φ hφ)
    (continuous_regularTube ψ hψ) hK hL s ((equiv s).mpr hdis)).mono fun t ht => (equiv t).mp ht

/-- A compact regular initial core with zero initial error has uniformly small
squared error on its transported copies. The parameter space can be a right collar. -/
theorem regular_chart_eventually_small_on_compact {h : ℝ} (G : MetricFlow (Iio h))
    (φ : G.RegularChart) (hdim : φ.dim = 4) {J : Set ℝ}
    (hφ : ∀ t ∈ J, t ∈ φ.openTimes) (s : Iio h) (hs : (s : ℝ) ∈ J)
    (hJ : J ⊆ Ici (s : ℝ)) (u : G.SpaceTime → ℝ)
    (hu : ContinuousOn u {w | s ≤ w.time ∧ G.HasLocalDimension w 4})
    (K : Set φ.Carrier) (hK : IsCompact K)
    (hz : ∀ x ∈ K, u (φ.toSpaceTime (x, ⟨s, (hφ s hs).1⟩)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : J in 𝓝 ⟨s, hs⟩, ∀ x ∈ K,
      u (φ.toSpaceTime (x, ⟨t, (hφ t t.2).1⟩)) ^ 2 < ε := by
  let T (z : J × φ.Carrier) := φ.toSpaceTime (z.2, ⟨z.1, (hφ z.1 z.1.2).1⟩)
  have hT : Continuous T := φ.isOpenEmbedding_toSpaceTime.continuous.comp
    (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
  have hmap : ∀ z, T z ∈ {w | s ≤ w.time ∧ G.HasLocalDimension w 4} := fun z =>
    ⟨hJ z.1.2, φ, hdim, (hφ z.1 z.1.2).2, (z.2, ⟨z.1, (hφ z.1 z.1.2).1⟩), rfl⟩
  have hc := (hu.comp_continuous hT hmap).pow 2
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  apply (isOpen_lt hc continuous_const).mem_nhds
  change u (φ.toSpaceTime (x, ⟨s, (hφ s hs).1⟩)) ^ 2 < ε
  simpa [hz x hx] using hε

end Charts
end RicciFlow.VolumeDichotomy
