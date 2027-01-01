/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Sequences

/-! # Injectivity of a glued inverse on finite unions of physical chart cores

The two representatives of an overlap may belong to different chart domains.
At a collision the second representative is brought into the first chart before
local injectivity is used on the physical row.
-/

open Set Filter Topology
namespace RicciFlow.VolumeDichotomy

/-- Uniform separation of distinct physical points in two compact chart cores
follows from local injectivity and the representation of moving overlaps. -/
theorem closedRegularSlice_eventual_separation_of_compact_cores
    {X Y Z : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [FirstCountableTopology Y] [TopologicalSpace Z] [T2Space Z]
    {N : ℕ → Type*} (a : ∀ i, X → N i) (b : ∀ i, Y → N i) (g : ∀ i, N i → Z)
    (f : X → Z) (h : Y → Z) {K : Set X} {L : Set Y} (hK : IsCompact K) (hL : IsCompact L)
    (ca : ∀ x ∈ K, Tendsto (fun q : ℕ × X => g q.1 (a q.1 q.2)) (atTop ×ˢ 𝓝 x) (𝓝 (f x)))
    (cb : ∀ y ∈ L, Tendsto (fun q : ℕ × Y => g q.1 (b q.1 q.2)) (atTop ×ˢ 𝓝 y) (𝓝 (h y)))
    (inj : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ i in atTop, InjOn (g i ∘ a i) U)
    (lift : ∀ x ∈ K, ∀ y ∈ L, f x = h y → ∀ k : ℕ → ℕ, StrictMono k →
      ∀ z : ℕ → Y, Tendsto z atTop (𝓝 y) →
        ∃ w : ℕ → X, Tendsto w atTop (𝓝 x) ∧ ∀ᶠ i in atTop, a (k i) (w i) = b (k i) (z i)) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ y ∈ L, g i (a i x) = g i (b i y) → a i x = b i y := by
  classical
  by_contra no
  obtain ⟨σ, hσ, bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  have choices (i : ℕ) : ∃ x ∈ K, ∃ y ∈ L,
      g (σ i) (a (σ i) x) = g (σ i) (b (σ i) y) ∧ a (σ i) x ≠ b (σ i) y := by
    simpa only [not_forall, Classical.not_imp, exists_prop] using bad i
  choose x hx y hy equal different using choices
  obtain ⟨p, hp, θ, hθ, point⟩ := (hK.prod hL).tendsto_subseq
    (fun i => show (x i, y i) ∈ K ×ˢ L from ⟨hx i, hy i⟩)
  have cx : Tendsto (x ∘ θ) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp point
  have cy : Tendsto (y ∘ θ) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp point
  let k := σ ∘ θ
  have hk : StrictMono k := hσ.comp hθ
  have left := (ca p.1 hp.1).comp (hk.tendsto_atTop.prodMk cx)
  have right := (cb p.2 hp.2).comp (hk.tendsto_atTop.prodMk cy)
  have meet : f p.1 = h p.2 := tendsto_nhds_unique (left.congr fun i => equal (θ i)) right
  obtain ⟨z, cz, ez⟩ := lift p.1 hp.1 p.2 hp.2 meet k hk (y ∘ θ) cy
  obtain ⟨U, hU, localInj⟩ := inj p.1 hp.1
  obtain ⟨i, hi, hxU, hzU, e⟩ := ((hk.tendsto_atTop.eventually localInj).and
    ((cx.eventually hU).and ((cz.eventually hU).and ez))).exists
  have same : x (θ i) = z i := hi hxU hzU ((equal (θ i)).trans (congrArg (g (k i)) e).symm)
  exact different (θ i) ((congrArg (a (k i)) same).trans e)

/-- Pairwise separation on the original finite family implies injectivity
on the entire union of its physical images on the same tail. -/
theorem closedRegularSlice_injective_on_finite_core_union
    {ι : Type*} [Finite ι] {X : ι → Type*} {N : ℕ → Type*} {Z : Type*}
    (e : ∀ j i, X j → N i) (g : ∀ i, N i → Z) (C : ∀ j, Set (X j))
    (pair : ∀ j l, ∀ᶠ i in atTop, ∀ x ∈ C j, ∀ y ∈ C l,
      g i (e j i x) = g i (e l i y) → e j i x = e l i y) :
    ∀ᶠ i in atTop, InjOn (g i) (⋃ j, e j i '' C j) := by
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (pair j))] with i bound
  rintro x hx y hy eq
  obtain ⟨j, a, ha, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨l, b, hb, rfl⟩ := mem_iUnion.mp hy
  exact bound j l a ha b hb eq

end RicciFlow.VolumeDichotomy
