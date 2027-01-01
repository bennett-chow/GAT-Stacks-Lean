import Continuation.KirbySiebenmannE8PlumbingBoundary.BoundaryAtlas
import TauCeti.Geometry.Manifold.Boundary.Collar.Brown

/-! Product boxes of controlled positive depth inside original open half-space charts. -/
noncomputable section
open Set Topology Metric TopologicalSpace
namespace Smoothability.EightPlumbing

abbrev CollarDepth := ↥(Ico (0 : ℝ) 1)
abbrev InwardRay := ↥(Ici (0 : ℝ))

private def depth (r : ℝ) (hr : 0 < r) (t : CollarDepth) : InwardRay :=
  ⟨r * t.val, mul_nonneg hr.le t.property.1⟩

private theorem open_depth (r : ℝ) (hr : 0 < r) : IsOpenEmbedding (depth r hr) := by
  let f (t : CollarDepth) := (Homeomorph.mulLeft₀ r hr.ne') t.val
  have hf : IsEmbedding f := (Homeomorph.mulLeft₀ r hr.ne').isEmbedding.comp IsEmbedding.subtypeVal
  have hm (t : CollarDepth) : f t ∈ Ici 0 := (depth r hr t).property
  refine ⟨?_, ?_⟩
  · change IsEmbedding (codRestrict f (Ici 0) hm)
    exact hf.codRestrict _ _
  · have he : range (depth r hr) = (Subtype.val : InwardRay → ℝ) ⁻¹' Iio r := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact (mul_lt_mul_of_pos_left t.property.2 hr).trans_eq (mul_one r)
      · intro hx
        refine ⟨⟨x.val / r, div_nonneg x.property hr.le, (div_lt_one hr).mpr hx⟩, Subtype.ext ?_⟩
        change r * (x.val / r) = _
        field_simp
    rw [he]
    exact isOpen_Iio.preimage continuous_subtype_val

private def halfSplit : FaceThree × InwardRay ≃ₜ radialHalfSet where
  toFun z := ⟨(z.1.1, (z.1.2, -z.2.val)),
    show -z.2.val ≤ (0 : ℝ) from neg_nonpos.mpr z.2.property⟩
  invFun z := ((z.val.1, z.val.2.1), ⟨-z.val.2.2,
    show (0 : ℝ) ≤ -z.val.2.2 from neg_nonneg.mpr z.property⟩)
  left_inv _ := Prod.ext rfl (Subtype.ext (neg_neg _))
  right_inv _ := Subtype.ext (Prod.ext rfl (Prod.ext rfl (neg_neg _)))
  continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd).neg)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
    ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).neg.subtype_mk _)

/-- Every relatively open half-space neighborhood of a boundary point contains a complete
product box of some positive depth, with its zero slice exactly on the hyperplane. -/
theorem exists_halfSpace_collar_box (V : Opens radialHalfSet) (y : V) (hy : y.val.val.2.2 = 0) :
    ∃ (A : Opens FaceThree) (a : A) (f : A × CollarDepth → V), IsOpenEmbedding f ∧
      f (a, ⟨0, by norm_num⟩) = y ∧ ∀ z, (f z).val.val.2.2 = 0 ↔ z.2.val = 0 := by
  let u := (halfSplit.symm y.val).1
  let o : InwardRay := ⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩
  have he : halfSplit (u, o) = y.val := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl ((neg_zero : -(0 : ℝ) = 0).trans hy.symm))
  have hm : (u, o) ∈ halfSplit ⁻¹' (V : Set radialHalfSet) := by
    change halfSplit (u, o) ∈ V
    exact he.symm ▸ y.property
  obtain ⟨A, D, hA, hD, hu, ho, hprod⟩ :=
    isOpen_prod_iff.mp (V.isOpen.preimage halfSplit.continuous) u o hm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD o ho
  let O : Opens FaceThree := ⟨A, hA⟩
  let g (p : O × CollarDepth) := halfSplit (p.1.val, depth r hr p.2)
  have hg : IsOpenEmbedding g := halfSplit.isOpenEmbedding.comp
    (O.isOpen.isOpenEmbedding_subtypeVal.prodMap (open_depth r hr))
  have hin (p : O × CollarDepth) : g p ∈ V := by
    apply hprod
    refine ⟨p.1.property, hball ?_⟩
    change dist (r * p.2.val) (0 : ℝ) < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le p.2.property.1)]
    exact (mul_lt_mul_of_pos_left p.2.property.2 hr).trans_eq (mul_one r)
  let f (p : O × CollarDepth) : V := ⟨g p, hin p⟩
  refine ⟨O, ⟨u, hu⟩, f, IsOpenEmbedding.of_comp f V.isOpen.isOpenEmbedding_subtypeVal hg, ?_, ?_⟩
  · apply Subtype.ext
    have hzero : depth r hr ⟨0, by norm_num⟩ = o := Subtype.ext (mul_zero r)
    exact (congrArg (fun t => halfSplit (u, t)) hzero).trans he
  · intro p
    change -(r * p.2.val) = 0 ↔ _
    simp [hr.ne']

end Smoothability.EightPlumbing
