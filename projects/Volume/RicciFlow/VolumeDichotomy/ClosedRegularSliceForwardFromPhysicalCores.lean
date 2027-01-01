/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import RicciFlow.VolumeDichotomy.ClosedRegularSliceImageNeighborhood
import RicciFlow.VolumeDichotomy.ClosedRegularSliceInverseOnCompactCover

/-! # Constructing a common forward embedding from the retracted physical cores -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- One map from an open neighborhood of the limiting compact set to each late physical
row inverts the actual retraction on every participating core. Uniform convergence in the
ambient metric and openness of the physical interiors give the fixed domain. -/
theorem closedRegularSlice_forward_embedding_of_physical_cores
    {d : ℕ} {E V N X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin d)) V] [T2Space V]
    [LocallyConnectedSpace V] [TopologicalSpace N] [ChartedSpace E N] [MetricSpace X] [Nonempty N]
    {ι : Type*} {n : ι → ℕ} {M : ι → Type*} [∀ j, TopologicalSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (n j))) (M j)]
    (e : V → X) (he : Topology.IsEmbedding e) (C : Set V) (compact : IsCompact C)
    (K : ∀ j, Set (M j)) (cK : ∀ j, IsCompact (K j)) (b : ∀ j, M j → V)
    (cb : ∀ j, ContinuousOn (b j) (K j)) (one : ∀ j, InjOn (b j) (K j))
    (covers : C ⊆ ⋃ j, b j '' interior (K j))
    (a : ∀ j, ℕ → M j → N) (da : ∀ j i, IsLocalDiffeomorph (𝓡 (n j)) 𝓘(ℝ, E) ∞ (a j i))
    (π : ℕ → N → V)
    (position : ∀ j, TendstoUniformlyOn (fun i => e ∘ π i ∘ a j i) (e ∘ b j) atTop (K j))
    (geom : ∀ᶠ i in atTop, let D := ⋃ j, a j i '' K j
      InjOn (π i) D ∧ IsLocalDiffeomorphOn 𝓘(ℝ, E) (𝓡 d) ∞ (π i) D) :
    ∃ W : Opens V, C ⊆ W ∧ ∀ᶠ i in atTop, ∃ Φ : W → N,
      IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ Φ ∧ Injective Φ ∧
      (∀ x : W, Φ x ∈ ⋃ j, a j i '' interior (K j) ∧ π i (Φ x) = x) ∧
      ∀ j y, y ∈ K j → ∀ x : W, π i (a j i y) = x → Φ x = a j i y := by
  classical
  let I := 𝓘(ℝ, E)
  let D (i : ℕ) : Opens N := ⟨⋃ j, a j i '' interior (K j),
    isOpen_iUnion fun j => (da j i).isOpenMap _ isOpen_interior⟩
  let D' (i : ℕ) := ⋃ j, a j i '' K j
  have incl (i : ℕ) : (D i : Set N) ⊆ D' i :=
    iUnion_mono fun j => image_mono interior_subset
  have cover (j : ι) : ∀ᶠ i in atTop, ContinuousOn (π i ∘ a j i) (K j) ∧
      IsOpen ((π i ∘ a j i) '' interior (K j)) := by
    filter_upwards [geom] with i good
    have loc : IsLocalDiffeomorphOn (𝓡 (n j)) (𝓡 d) ∞ (π i ∘ a j i) (K j) :=
      fun z => (da j i z).comp (K := 𝓡 d) (P := V) (good.2 ⟨a j i z,mem_iUnion.mpr ⟨j,z,z.2,rfl⟩⟩)
    let U : Opens (M j) := ⟨interior (K j),isOpen_interior⟩
    have rest := isLocalDiffeomorph_restrict_open U (fun z => loc ⟨z,interior_subset z.2⟩)
    have op := rest.isOpenMap.isOpen_range
    change IsOpen (range ((π i ∘ a j i) ∘ (Subtype.val : U → M j))) at op
    rw [range_comp,Subtype.range_coe] at op
    exact ⟨loc.contMDiffOn.continuousOn,op⟩
  have each (x : C) : ∃ U : Opens V, (x : V) ∈ U ∧ ∀ᶠ i in atTop, (U : Set V) ⊆ π i '' (D i) := by
    obtain ⟨j,p,hp,eq⟩ := mem_iUnion.mp (covers x.2)
    obtain ⟨U,op,inside,late⟩ := closedChart_fixed_neighborhood_in_late_images
      e he (K j) (cK j) (b j) (cb j) (one j) (fun i => π i ∘ a j i) (position j) (cover j) hp
    refine ⟨⟨U,op⟩,eq ▸ inside,?_⟩
    filter_upwards [late] with i images y hy
    obtain ⟨w,hw,rfl⟩ := images hy
    exact ⟨a j i w,mem_iUnion.mpr ⟨j,w,hw,rfl⟩,rfl⟩
  choose U inside late using each
  obtain ⟨Z,hit⟩ := compact.elim_nhds_subcover' (fun x hx => (U ⟨x,hx⟩ : Set V))
    (fun x hx => (U ⟨x,hx⟩).isOpen.mem_nhds (inside ⟨x,hx⟩))
  let W : Opens V := ⟨⋃ x ∈ Z, (U x : Set V),
    isOpen_iUnion fun x => isOpen_iUnion fun _ => (U x).isOpen⟩
  refine ⟨W,hit,?_⟩
  filter_upwards [geom,eventually_all.mpr (fun x : Z => late x.val)] with i good all
  obtain ⟨p,src,tgt,agrees⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
    (D i).isOpen (fun x => good.2 ⟨x,incl i x.2⟩) (good.1.mono (incl i))
  have contains (x : W) : (x : V) ∈ p.target := by
    rw [tgt]
    obtain ⟨y,hy,mem⟩ := mem_iUnion₂.mp x.2
    exact all ⟨y,hy⟩ mem
  let Φ (x : W) := p.symm (x : V)
  have inv (x : W) : Φ x ∈ D i ∧ π i (Φ x) = x := by
    refine ⟨?_,?_⟩
    · change p.symm (x : V) ∈ (D i : Set N)
      rw [← src]
      exact p.map_target (contains x)
    · rw [← agrees]
      exact p.right_inv (contains x)
  refine ⟨Φ,isLocalDiffeomorph_restrict_open W (fun z =>
    p.symm.isLocalDiffeomorphAt (𝓡 d) I ∞ (contains z)),?_,inv,?_⟩
  · intro x y eq
    exact Subtype.ext ((inv x).2.symm.trans ((congrArg (π i) eq).trans (inv y).2))
  · intro j y hy x eq
    exact good.1 (incl i (inv x).1) (mem_iUnion.mpr ⟨j,y,hy,rfl⟩) ((inv x).2.trans eq.symm)

end RicciFlow.VolumeDichotomy
