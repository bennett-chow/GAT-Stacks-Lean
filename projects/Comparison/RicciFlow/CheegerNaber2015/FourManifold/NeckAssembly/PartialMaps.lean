/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Joining compatible smooth partial diffeomorphisms on open subdomains. -/
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
private def paste {X Y ι : Type*} (U : ι → Set X) (f : ι → X → Y) (j : ι) (x : X) : Y := by
  classical
  exact if h : ∃ i, x ∈ U i then f h.choose x else f j x

private theorem paste_eq {X Y ι : Type*} {U : ι → Set X} {f : ι → X → Y} (j : ι)
    (hc : ∀ i k x, x ∈ U i → x ∈ U k → f i x = f k x)
    (i : ι) {x : X} (hx : x ∈ U i) : paste U f j x = f i x := by
  have h : ∃ k, x ∈ U k := ⟨i,hx⟩
  simpa only [paste,dite_eq_left h] using hc h.choose i x h.choose_spec hx

variable {E E' H H' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
  {n : WithTop ℕ∞} {ι : Type*}

/-- The source is exactly the union of the prescribed core patches. The target is exactly
the union of their original images. Agreement and absence of collisions are needed only
on those cores. Smoothness of the common map and its inverse follows from local equality. -/
theorem exists_glued_partialDiffeomorph (j₀ : ι) (e : ι → PartialDiffeomorph I J X Y n)
    (S : ι → Set X) (ho : ∀ i, IsOpen (S i)) (hs : ∀ i, S i ⊆ (e i).source)
    (h : ∀ i j x, x ∈ S i → ∀ y ∈ S j, e i x = e j y ↔ x = y) :
    ∃ P : PartialDiffeomorph I J X Y n,
      P.source = ⋃ i, S i ∧ P.target = ⋃ i, e i '' S i ∧
      (∀ i x, x ∈ S i → P x = e i x) ∧
      ∀ i y, y ∈ e i '' S i → P.symm y = (e i).symm y := by
  classical
  let T (i : ι) := e i '' S i
  let F := paste S (fun i => (e i : X → Y)) j₀
  let G := paste T (fun i => ((e i).symm : Y → X)) j₀
  have ht i : IsOpen (T i) := (e i).toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (ho i) (hs i)
  have hF (i : ι) {x : X} (hx : x ∈ S i) : F x = e i x :=
    paste_eq j₀ (fun k t z hk ht => (h k t z hk z ht).mpr rfl) i hx
  have hGc (i j : ι) (z : Y) (hi : z ∈ T i) (hj : z ∈ T j) : (e i).symm z = (e j).symm z := by
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨y,hy,he⟩ := hj
    calc
      _ = x := (e i).left_inv (hs i hx)
      _ = y := (h i j x hx y hy).mp he.symm
      _ = _ := he ▸ ((e j).left_inv (hs j hy)).symm
  have hG (i : ι) {y : Y} (hy : y ∈ T i) : G y = (e i).symm y :=
    paste_eq j₀ hGc i hy
  refine ⟨{ toFun := F, invFun := G, source := ⋃ i, S i, target := ⋃ i, T i
            map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_
            open_source := isOpen_iUnion ho, open_target := isOpen_iUnion ht
            contMDiffOn_toFun := ?_, contMDiffOn_invFun := ?_ },
    rfl,rfl,fun i x hx => hF i hx,fun i y hy => hG i hy⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,x,hi,(hF i hi).symm⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨x,hx,hxy⟩ := hi
    erw [← hxy,hG i (mem_image_of_mem _ hx),(e i).left_inv (hs i hx)]
    exact mem_iUnion_of_mem i hx
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    erw [hF i hi,hG i (mem_image_of_mem _ hi),(e i).left_inv (hs i hi)]
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨x,hx,hxy⟩ := hi
    erw [← hxy,hG i (mem_image_of_mem _ hx),(e i).left_inv (hs i hx),hF i hx]
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply ContMDiffAt.contMDiffWithinAt
    have hsmooth := (e i).contMDiffOn_toFun.contMDiffAt ((e i).open_source.mem_nhds (hs i hi))
    apply hsmooth.congr_of_eventuallyEq
    exact Filter.eventually_of_mem ((ho i).mem_nhds hi) fun y hy => hF i hy
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    obtain ⟨x,hx,hxy⟩ := hi
    have htarg : y ∈ (e i).target := hxy ▸ (e i).map_source (hs i hx)
    apply ContMDiffAt.contMDiffWithinAt
    have hsmooth := (e i).contMDiffOn_invFun.contMDiffAt ((e i).open_target.mem_nhds htarg)
    apply hsmooth.congr_of_eventuallyEq
    exact Filter.eventually_of_mem ((ht i).mem_nhds ⟨x,hx,hxy⟩) fun z hz => hG i hz

end DifferentialGeometry.FourManifold
