/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.FiniteBranchSum
import RicciFlow.Topology.LocalHomeomorph.CompactFibers
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.Support

/-! # A common finite inverse-branch presentation near a target point -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold
variable {E H M E' H' X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] [T2Space X]

/-- Compact localization gives one finite family of actual inverse maps on a
common neighborhood. The family is indexed by the compact fiber at the center,
so subsequent derivative sums retain its exact counting multiplicity. -/
theorem exists_finite_branch_presentation
    (F : X → M) (hF : Continuous F) (f : X → ℝ) (y : M)
    {K : Set X} (hK : IsCompact K) {V₀ : Set M} (hV₀ : V₀ ∈ nhds y)
    (hsupport : ∀ x, f x ≠ 0 → F x ∈ V₀ → x ∈ K)
    (hloc : IsLocalDiffeomorphOn J I ∞ F K) :
    ∃ φ : ↥(K ∩ F ⁻¹' {y}) → PartialDiffeomorph J I X M ∞,
      (∀ i, (i : X) ∈ (φ i).source ∧ EqOn F (φ i) (φ i).source) ∧
      (∀ i, (φ i).invFun y = (i : X)) ∧
      ∀ᶠ z in nhds y, (∀ i, z ∈ (φ i).target) ∧
        (∑' x : F ⁻¹' {z}, f x) = ∑' i : ↥(K ∩ F ⁻¹' {y}), f ((φ i).invFun z) := by
  classical
  obtain ⟨V₁, hV₁sub, hV₁open, hyV₁⟩ := mem_nhds_iff.mp hV₀
  have hfin : (K ∩ F ⁻¹' {y}).Finite :=
    RicciFlow.Topology.finite_compact_fiber hF hK hloc.isLocalHomeomorphOn y
  let ι := K ∩ F ⁻¹' {y}
  let : Fintype ι := hfin.fintype
  have hex (i : ι) : IsLocalDiffeomorphAt J I ∞ F i := hloc ⟨i, i.property.1⟩
  choose φ hφ hagrees using hex
  obtain ⟨V, hV, hdisj⟩ := hfin.t2_separation
  let W (i : ι) := V i ∩ (φ i).source
  have hWopen (i : ι) : IsOpen (W i) := (hV i).2.inter (φ i).open_source
  have hiW (i : ι) : (i : X) ∈ W i := ⟨(hV i).1, hφ i⟩
  have hcover : K ∩ F ⁻¹' {y} ⊆ ⋃ i : ι, W i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hiW ⟨x, hx⟩⟩
  obtain ⟨U₀, hU₀, hy₀, hnear⟩ :=
    RicciFlow.Topology.exists_open_preimage_subset_of_compact_fiber hF hK
      (isOpen_iUnion hWopen) y hcover
  let U := (U₀ ∩ V₁) ∩ ⋂ i : ι, (φ i) '' W i
  have hUopen : IsOpen U := (hU₀.inter hV₁open).inter (isOpen_iInter_of_finite fun i =>
    (φ i).toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hWopen i) inter_subset_right)
  have hyU : y ∈ U := by
    refine ⟨⟨hy₀, hyV₁⟩, mem_iInter.mpr fun i => ?_⟩
    exact ⟨i, hiW i, (hagrees i (hφ i)).symm.trans i.property.2⟩
  have himage (i : ι) {z : M} (hz : z ∈ U) : z ∈ (φ i) '' W i :=
    mem_iInter.mp hz.2 i
  have htarget (i : ι) {z : M} (hz : z ∈ U) : z ∈ (φ i).target := by
    obtain ⟨x, hx, rfl⟩ := himage i hz
    exact (φ i).map_source hx.2
  have hinverse (i : ι) {z : M} (hz : z ∈ U) : (φ i).invFun z ∈ W i := by
    obtain ⟨x, hx, rfl⟩ := himage i hz
    have he : (φ i).invFun ((φ i) x) = x := (φ i).left_inv hx.2
    rw [he]
    exact hx
  refine ⟨φ, fun i => ⟨hφ i, hagrees i⟩, ?_, ?_⟩
  · intro i
    exact (congrArg (φ i).invFun
      (i.property.2.symm.trans (hagrees i (hφ i)))).trans ((φ i).left_inv (hφ i))
  · filter_upwards [hUopen.mem_nhds hyU] with z hz
    refine ⟨fun i => htarget i hz, ?_⟩
    rw [tsum_fintype (fun i : ι => f ((φ i).invFun z))]
    apply fiber_sum_eq_finite_sum F f z (fun i : ι => (φ i).invFun z)
    · intro i
      rw [hagrees i (hinverse i hz).2]
      exact (φ i).right_inv (htarget i hz)
    · intro i j he
      by_contra hij
      have hv := hdisj i.property j.property (fun h => hij (Subtype.ext h))
      have hj : (φ i).invFun z ∈ V j := by
        change (φ i).invFun z = (φ j).invFun z at he
        rw [he]
        exact (hinverse j hz).1
      exact Set.disjoint_left.mp hv (hinverse i hz).1 hj
    · intro x hFx hfx
      have hxK : x ∈ K := hsupport x hfx (by
        rw [hFx]
        exact hV₁sub hz.1.2)
      have hxpre : x ∈ F ⁻¹' U₀ := by
        change F x ∈ U₀
        rw [hFx]
        exact hz.1.1
      have hxU : x ∈ ⋃ i : ι, W i := hnear ⟨hxK, hxpre⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      refine ⟨i, ?_⟩
      calc
        (φ i).invFun z = (φ i).invFun (φ i x) :=
          congrArg (φ i).invFun (hFx.symm.trans (hagrees i hi.2))
        _ = x := (φ i).left_inv hi.2

end RicciFlow.Analysis.Manifold
