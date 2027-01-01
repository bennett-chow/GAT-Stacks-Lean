import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Smooth gluing of mutually compatible body and cylinder maps on genuine open covers. -/
noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold

variable {M N E F H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}

/-- Smooth open patches which cover both manifolds and agree, in each direction, on all
overlaps give a single smooth diffeomorphism with the prescribed original restrictions. -/
theorem exists_diffeomorph_of_compatible_partial_cover {A : Type*}
    (e : A → PartialDiffeomorph I J M N ∞)
    (hsrc : ∀ x, ∃ i, x ∈ (e i).source) (htgt : ∀ y, ∃ i, y ∈ (e i).target)
    (hcompat : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source → e i x = e j x)
    (hcompat' : ∀ i j y, y ∈ (e i).target → y ∈ (e j).target →
      (e i).symm y = (e j).symm y) :
    ∃ d : M ≃ₘ⟮I, J⟯ N, (∀ i x, x ∈ (e i).source → d x = e i x) ∧
      ∀ i y, y ∈ (e i).target → d.symm y = (e i).symm y := by
  classical
  choose a ha using hsrc
  choose b hb using htgt
  let f (x : M) := e (a x) x
  let g (y : N) := (e (b y)).symm y
  have hf i x (hx : x ∈ (e i).source) : f x = e i x := hcompat _ _ _ (ha x) hx
  have hg i y (hy : y ∈ (e i).target) : g y = (e i).symm y := hcompat' _ _ _ (hb y) hy
  let d : M ≃ N := {
    toFun := f
    invFun := g
    left_inv := fun x => (congrArg g (hf _ x (ha x))).trans
      ((hg (a x) _ ((e (a x)).map_source (ha x))).trans ((e (a x)).left_inv (ha x)))
    right_inv := fun y => (congrArg f (hg _ y (hb y))).trans
      ((hf (b y) _ ((e (b y)).map_target (hb y))).trans ((e (b y)).right_inv (hb y))) }
  have hs : ContMDiff I J ∞ f := by
    intro x
    let i := a x
    have hd := (e i).contMDiffOn_toFun.contMDiffAt ((e i).open_source.mem_nhds (ha x))
    exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      ((e i).open_source.mem_nhds (ha x)) (hf i))
  have ht : ContMDiff J I ∞ g := by
    intro y
    let i := b y
    have hd := (e i).contMDiffOn_invFun.contMDiffAt ((e i).open_target.mem_nhds (hb y))
    exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      ((e i).open_target.mem_nhds (hb y)) (hg i))
  exact ⟨⟨d,hs,ht⟩,hf,hg⟩

end DifferentialGeometry.FourManifold
