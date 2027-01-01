/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Image
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # One forward comparison on an open neighborhood of a compact target

A glued map from the physical row back to the regular slice has near-identity
expressions on its chart cores. Their images contain a fixed open neighborhood
of the target. Injectivity of the glued map gives a single smooth inverse
there, including on intersections of the core images.
-/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The forward embedding inverts the given common physical map on a fixed
open domain. Compact chart images cover the domain on one common late tail. -/
theorem closedRegularSlice_exists_inverse_on_compact_chart_cover
    {E H F G M N A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N] [Nonempty N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {ι : Type*} [Finite ι] (e : ι → OpenPartialHomeomorph A M)
    (U K : ι → Set A) (op : ∀ j, IsOpen (U j)) (source : ∀ j, U j ⊆ (e j).source)
    (compact : ∀ j, IsCompact (K j)) (inside : ∀ j, K j ⊆ U j)
    (C : Set M) (cover : C ⊆ ⋃ j, e j '' interior (K j))
    (a : ι → ℕ → A → N) (f : ι → ℕ → A → A) (B : ℕ → N → M) (D : ℕ → Opens N)
    (converges : ∀ j, MapCInfConvergenceOnCompacts (U j) (f j) id)
    (coordinates : ∀ j L, IsCompact L → L ⊆ U j → ∀ᶠ k in atTop,
      ContDiffOn ℝ ∞ (f j k) L ∧ ∀ x ∈ L, a j k x ∈ D k ∧
        B k (a j k x) = e j (f j k x))
    (regular : ∀ᶠ k in atTop, IsLocalDiffeomorphOn J I ∞ (B k) (D k) ∧
      InjOn (B k) (D k)) :
    ∃ W : Opens M, C ⊆ W ∧ ∀ᶠ k in atTop, ∃ Φ : W → N,
      IsLocalDiffeomorph I J ∞ Φ ∧ Injective Φ ∧
      (∀ x : W, Φ x ∈ D k ∧ B k (Φ x) = x) ∧
      ∀ y ∈ D k, ∀ x : W, B k y = x → Φ x = y := by
  let W : Opens M := ⟨⋃ j, e j '' interior (K j), isOpen_iUnion fun j =>
    (e j).isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans ((inside j).trans (source j)))⟩
  have image (j : ι) : ∀ᶠ k in atTop, e j '' K j ⊆ B k '' (D k : Set N) := by
    obtain ⟨L,hL,_,inU,hit⟩ := (converges j).exists_compact_eventually_subset_image (op j)
      (fun T hT sub => (coordinates j T hT sub).mono fun _ hk => hk.1) (compact j) (inside j)
    filter_upwards [hit, coordinates j L hL inU] with k contains chart z hz
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨y,hy,eq⟩ := contains hx
    exact ⟨a j k y, (chart.2 y hy).1, (chart.2 y hy).2.trans (congrArg (e j) eq)⟩
  refine ⟨W, cover, ?_⟩
  filter_upwards [eventually_all.mpr image, regular] with k hit geom
  obtain ⟨d, ds, dt, same⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
      (D k).isOpen geom.1 geom.2
  have contains (x : W) : (x : M) ∈ d.target := by
    rw [dt]
    obtain ⟨j,y,hy,eq⟩ := mem_iUnion.mp x.property
    exact hit j ⟨y, interior_subset hy, eq⟩
  let Φ (x : W) := d.symm (x : M)
  have inv (x : W) : Φ x ∈ D k ∧ B k (Φ x) = x := by
    refine ⟨?_, ?_⟩
    · change d.symm (x : M) ∈ (D k : Set N)
      rw [← ds]
      exact d.map_target (contains x)
    rw [← same]
    exact d.right_inv (contains x)
  refine ⟨Φ, isLocalDiffeomorph_restrict_open W (fun x =>
    d.symm.isLocalDiffeomorphAt I J ∞ (contains x)), ?_, inv, ?_⟩
  · intro x y eq
    exact Subtype.ext ((inv x).2.symm.trans ((congrArg (B k) eq).trans (inv y).2))
  · intro y hy x eq
    exact geom.2 (inv x).1 hy ((inv x).2.trans eq.symm)

end RicciFlow.VolumeDichotomy
