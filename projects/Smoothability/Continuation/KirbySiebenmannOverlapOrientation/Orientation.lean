module

public import Continuation.KirbySiebenmannLocalOverlap.OverlapEmbedding
public import IndexTheory.Donaldson.IntersectionForm
public import Smoothability.Topology.OpenEmbeddingOrientation

/-! Integral local orientations in the actual charts of the diagonal microbundle. -/

public section
noncomputable section

open Set Topology TopologicalSpace DifferentialGeometry.Topology
open IndexTheory.Donaldson

namespace Smoothability.TopologicalMicrobundleChart

section Fiber

variable {M F : Type*} [TopologicalSpace M] [TopologicalSpace F] [Zero F]
  (c : TopologicalMicrobundleChart F (topologicalDiagonalSection (M := M))
    (topologicalDiagonalProjection (M := M)))

/-- The second original manifold coordinate of the inverse chart on a fiber. -/
@[expose] def diagonalFiberMap (b : c.baseSet) : C(F, M) where
  toFun v := (c.homeomorph.symm (b, v)).val.2
  continuous_toFun := ((continuous_subtype_val.comp c.homeomorph.symm.continuous).comp
    (continuous_const.prodMk continuous_id)).snd

theorem diagonalFiberMap_apply (b : c.baseSet) (v : F) :
    c.diagonalFiberMap b v = (c.chart.symm (b.val, v)).2 := rfl

theorem diagonalFiberMap_zero (b : c.baseSet) : c.diagonalFiberMap b 0 = b.val :=
  congrArg Prod.snd (c.homeomorph_symm_zero b)

/-- The fiber fills precisely the open slice of the original chart source. -/
theorem range_diagonalFiberMap (b : c.baseSet) :
    range (c.diagonalFiberMap b) = {z : M | (b.val, z) ∈ c.chart.source} := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    have h : (c.homeomorph.symm (b, v)).val = (b.val, c.diagonalFiberMap b v) :=
      Prod.ext (c.projection_homeomorph_symm b v) rfl
    change (b.val, c.diagonalFiberMap b v) ∈ c.chart.source
    exact h ▸ (c.homeomorph.symm (b, v)).property
  · intro hz
    refine ⟨(c.chart (b.val, z)).2, ?_⟩
    have h : (b.val, (c.chart (b.val, z)).2) = c.chart (b.val, z) :=
      Prod.ext (c.chart_fst (b.val, z) hz).symm rfl
    rw [diagonalFiberMap_apply, h, c.chart.left_inv hz]

theorem isOpenEmbedding_diagonalFiberMap (b : c.baseSet) :
    IsOpenEmbedding (c.diagonalFiberMap b) := by
  constructor
  · apply IsEmbedding.of_comp (c.diagonalFiberMap b).continuous
      (continuous_const.prodMk continuous_id) (g := fun z : M => (b.val, z))
    change IsEmbedding (fun v : F => (b.val, c.diagonalFiberMap b v))
    have h : (fun v : F => (b.val, c.diagonalFiberMap b v)) =
        fun v => (c.homeomorph.symm (b, v)).val := by
      funext v
      exact Prod.ext (c.projection_homeomorph_symm b v).symm rfl
    rw [h]
    exact (IsEmbedding.subtypeVal.comp c.homeomorph.symm.isEmbedding).comp
      (isEmbedding_prodMkRight b)
  · rw [range_diagonalFiberMap]
    exact c.chart.open_source.preimage (continuous_const.prodMk continuous_id)

end Fiber

universe u

section Orientation

variable {M F : Type u} [TopologicalSpace M] [T1Space M] [TopologicalSpace F] [Zero F]
  (c d : TopologicalMicrobundleChart F (topologicalDiagonalSection (M := M))
    (topologicalDiagonalProjection (M := M)))

/-- Excision of an original integral class through the diagonal chart fiber at its zero. -/
@[expose] def diagonalFiberLocalClass (b : c.baseSet) (n : ℕ)
    (u : integralSingularHomology n M) : integralLocalHomology n (0 : F) :=
  TopOrientation.localHomologyPullback n (c.diagonalFiberMap b)
    (c.isOpenEmbedding_diagonalFiberMap b) u 0

/-- A fundamental class gives an integral generator in each diagonal chart fiber. -/
theorem diagonalFiberLocalClass_generator (b : c.baseSet)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    Function.Bijective (fun k : ℤ => k • c.diagonalFiberLocalClass b 4 u) :=
  TopOrientation.localHomologyPullback_generator 4 (c.diagonalFiberMap b)
    (c.isOpenEmbedding_diagonalFiberMap b) u 0 (hu _)

/-- Every origin-preserving embedding representing the original overlap germ transports
the local integral class from the first chart fiber to the second one. -/
theorem diagonalFiberLocalClass_overlap [T1Space F] (b : ↥(c.baseSet ⊓ d.baseSet))
    (A : C(F, F)) (hA : IsOpenEmbedding A) (hzero : A 0 = 0)
    (U : Set F) (hU : IsOpen U) (h0 : (0 : F) ∈ U)
    (hchart : ∀ v ∈ U, (b, v) ∈ (c.overlapTransition d).chart.source ∧
      d.chart (c.chart.symm (b.val, v)) = (b.val, A v))
    (n : ℕ) (u : integralSingularHomology n M) :
    integralRelativeHomologyMap n A
        (show MapsTo A ({0}ᶜ : Set F) ({0}ᶜ : Set F) from
          fun _ hv h => hv (hA.injective (h.trans hzero.symm)))
        (c.diagonalFiberLocalClass ⟨b.val, b.property.1⟩ n u) =
      d.diagonalFiberLocalClass ⟨b.val, b.property.2⟩ n u := by
  let qc := c.diagonalFiberMap ⟨b.val, b.property.1⟩
  let qd := d.diagonalFiberMap ⟨b.val, b.property.2⟩
  have hc : IsOpenEmbedding qc := c.isOpenEmbedding_diagonalFiberMap _
  have hd : IsOpenEmbedding qd := d.isOpenEmbedding_diagonalFiberMap _
  have hc0 : qc 0 = b.val := c.diagonalFiberMap_zero _
  have hd0 : qd 0 = b.val := d.diagonalFiberMap_zero _
  have hAc : MapsTo A ({0}ᶜ : Set F) ({0}ᶜ : Set F) :=
    fun _ hv h => hv (hA.injective (h.trans hzero.symm))
  have hqc : MapsTo qc ({0}ᶜ : Set F) ({b.val}ᶜ : Set M) :=
    fun _ hv h => hv (hc.injective (h.trans hc0.symm))
  have hqd : MapsTo qd ({0}ᶜ : Set F) ({b.val}ᶜ : Set M) :=
    fun _ hv h => hv (hd.injective (h.trans hd0.symm))
  have hagree : EqOn (qd.comp A) qc U := by
    intro v hv
    obtain ⟨hs, he⟩ := hchart v hv
    have hs' : c.chart.symm (b.val, v) ∈ d.chart.source := hs
    change (d.chart.symm (b.val, A v)).2 = (c.chart.symm (b.val, v)).2
    rw [← he, d.chart.left_inv hs']
  have hmaps := integralRelativeHomologyMap_eq_of_eqOn_neighborhood n
    (qd.comp A) qc 0 b.val (hqd.comp hAc) hqc U hU h0 hagree
  let z := c.diagonalFiberLocalClass ⟨b.val, b.property.1⟩ n u
  have hrest : integralRelativeHomologyMap n qc hqc z =
      integralAbsoluteToRelative n ({b.val}ᶜ : Set M) u :=
    (TopOrientation.localHomologyPullback_eq_iff_at n qc hc u 0 b.val hc0 z).mp rfl
  symm
  apply (TopOrientation.localHomologyPullback_eq_iff_at n qd hd u 0 b.val hd0 _).mpr
  change integralRelativeHomologyMap n qd hqd (integralRelativeHomologyMap n A hAc z) = _
  rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp, hmaps]
  exact hrest

end Orientation

end Smoothability.TopologicalMicrobundleChart

namespace Smoothability

/-- A single uniform family realizing the original TOP4 overlap transports every integral
local orientation pulled from the manifold, simultaneously over the overlap neighborhood. -/
theorem exists_local_diagonal_overlap_orientation_family
    {M : Type} [TopologicalSpace M] [T1Space M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(c.baseSet ⊓ d.baseSet)) :
    ∃ W : Opens ↥(c.baseSet ⊓ d.baseSet), b ∈ W ∧ ∃ a > 0, ∃ A : C(W, C(Model4, Model4)),
      ∃ hA : ∀ y, IsOpenEmbedding (A y) ∧ A y 0 = 0,
        (∀ (y : W) (v : Model4), ‖v‖ ≤ a →
          (y.val, v) ∈ (c.overlapTransition d).chart.source ∧
            d.chart (c.chart.symm (y.val.val, v)) = (y.val.val, A y v)) ∧
        ∀ (y : W) (u : integralSingularHomology 4 M),
          integralRelativeHomologyMap 4 (A y)
            (show MapsTo (A y) ({0}ᶜ : Set Model4) ({0}ᶜ : Set Model4) from
              fun _ hv h => hv ((hA y).1.injective (h.trans (hA y).2.symm)))
            (c.diagonalFiberLocalClass ⟨y.val.val, y.val.property.1⟩ 4 u) =
          d.diagonalFiberLocalClass ⟨y.val.val, y.val.property.2⟩ 4 u := by
  obtain ⟨W, hb, a, ha, A, hA, hlocal⟩ := exists_local_diagonal_overlap_openEmbedding_family c d b
  refine ⟨W, hb, a, ha, A, hA, hlocal, ?_⟩
  intro y u
  apply c.diagonalFiberLocalClass_overlap d y.val (A y) (hA y).1 (hA y).2
    (Metric.ball 0 a) Metric.isOpen_ball (Metric.mem_ball_self ha) _ 4 u
  intro v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  exact hlocal y v hv.le

end Smoothability
