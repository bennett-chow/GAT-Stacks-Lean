/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Topology
public import Smoothability.Topology.VectorBundleSection

/-! # The diagonal normal bundle is the original tangent bundle

The actual diagonal is a smooth embedding at every regularity. Its intrinsic quotient normal
space identifies the class of `(v,w)` with `w-v`. These linear equivalences assemble into a
homeomorphism for the original quotient normal-bundle topology and tangent-bundle topology.
The total-space result needs only a C¹ manifold, with no metric, dimension or compactness choice.

This is the metric-free quotient version of Milnor--Stasheff, *Characteristic Classes*,
Section 11, Lemma 11.5, pp. 121--122. It does not assert Thom-class existence or a Wu formula.
-/

public section
open Bundle Function Topology Manifold
open scoped Manifold ContDiff
namespace Smoothability
noncomputable section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} [IsManifold I n M]

/-- The original map x ↦ (x,x), bundled as a smooth embedding. -/
@[expose] def diagonalSmoothEmbedding : TauCeti.SmoothEmbedding I (I.prod I) n M (M × M) :=
  { toContMDiffMap := ⟨fun x => (x, x), contMDiff_id.prodMk contMDiff_id⟩
    isSmoothEmbedding_toFun :=
      ⟨(show IsImmersionOfComplement E I (I.prod I) n (fun x : M => (x, x)) from by
      intro x
      apply IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
        (continuous_id.prodMk continuous_id).continuousAt
        ((ContinuousLinearEquiv.refl 𝕜 E).skewProd (ContinuousLinearEquiv.refl 𝕜 E)
          (ContinuousLinearMap.id 𝕜 E))
      intro v hv
      simp only [Function.comp_apply, ContinuousLinearEquiv.skewProd_apply,
        ContinuousLinearEquiv.refl_apply, ContinuousLinearMap.id_apply, zero_add]
      change ((extChartAt I x) ((extChartAt I x).symm v),
        (extChartAt I x) ((extChartAt I x).symm v)) = (v, v)
      rw [(extChartAt I x).right_inv hv]).isImmersion,
      isEmbedding_graph continuous_id⟩ }

/-- The smooth embedding retains the original diagonal point map. -/
@[simp] theorem diagonalSmoothEmbedding_apply (x : M) :
    diagonalSmoothEmbedding I M (n := n) x = (x, x) := by
  rfl

section Positive
variable (hn : n ≠ 0)

/-- The actual diagonal differential sends a tangent vector to its pair of equal copies. -/
theorem mfderiv_diagonalSmoothEmbedding (x : M) :
    mfderiv I (I.prod I) (diagonalSmoothEmbedding I M (n := n)) x =
      (ContinuousLinearMap.id 𝕜 (TangentSpace I x)).prod (.id 𝕜 (TangentSpace I x)) := by
  change mfderiv I (I.prod I) (fun y : M => (y, y)) x = _
  exact ((hasMFDerivAt_id x).prodMk (hasMFDerivAt_id x)).mfderiv

/-- Diagonal tangent vectors are exactly the ambient pairs with equal components. -/
theorem mem_diagonal_tangentRange_iff (x : M) (v : TangentSpace (I.prod I)
    (diagonalSmoothEmbedding I M (n := n) x)) :
    v ∈ (diagonalSmoothEmbedding I M (n := n)).tangentRange x hn ↔ v.1 = v.2 := by
  rw [TauCeti.SmoothEmbedding.mem_tangentRange_iff, mfderiv_diagonalSmoothEmbedding]
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro hv
    exact ⟨v.1, Prod.ext rfl hv⟩

/-- The intrinsic normal quotient of the diagonal identifies with the original tangent space
by taking the difference of the two ambient components. -/
@[expose] def diagonalNormalSpaceEquiv (x : M) :
    (diagonalSmoothEmbedding I M (n := n)).NormalSpace x hn ≃L[𝕜] TangentSpace I x := by
  let d := diagonalSmoothEmbedding I M (n := n)
  let L : TangentSpace (I.prod I) (d x) →L[𝕜] TangentSpace I x :=
    ContinuousLinearMap.snd 𝕜 (TangentSpace I x) (TangentSpace I x) -
      ContinuousLinearMap.fst 𝕜 (TangentSpace I x) (TangentSpace I x)
  have hL : ∀ v ∈ d.tangentRange x hn, L v = 0 := by
    intro v hv
    change v.2 - v.1 = 0
    exact sub_eq_zero.mpr ((mem_diagonal_tangentRange_iff I M hn x v).mp hv).symm
  let f := d.normalLiftL x hn L hL
  let g : TangentSpace I x →L[𝕜] d.NormalSpace x hn :=
    (d.normalClassL x hn).comp
      (ContinuousLinearMap.inr 𝕜 (TangentSpace I x) (TangentSpace I x))
  have hfg : ∀ v, f (g v) = v := by
    intro v
    have h := DFunLike.congr_fun (d.normalLiftL_comp_normalClassL x hn L hL) (0, v)
    exact h.trans (sub_zero v)
  have hgf : ∀ v, g (f v) = v := by
    intro v
    obtain ⟨w, rfl⟩ := d.normalClass_surjective x hn v
    have hfw : f (d.normalClass x hn w) = L w := by
      simpa only [ContinuousLinearMap.comp_apply, d.normalClassL_apply] using
        DFunLike.congr_fun (d.normalLiftL_comp_normalClassL x hn L hL) w
    rw [hfw]
    change d.normalClassL x hn (0, w.2 - w.1) = d.normalClass x hn w
    refine (d.normalClassL_apply x hn (0, w.2 - w.1)).trans ?_
    apply (d.normalClass_eq_iff x hn _ _).mpr
    apply (mem_diagonal_tangentRange_iff I M hn x _).mpr
    change 0 - w.1 = (w.2 - w.1) - w.2
    abel
  exact ContinuousLinearEquiv.equivOfInverse f g hgf hfg

/-- The inverse takes the normal class of the ambient tangent pair (0,v). -/
@[simp] theorem diagonalNormalSpaceEquiv_symm_apply (x : M) (v : TangentSpace I x) :
    (diagonalNormalSpaceEquiv I M hn x).symm v =
      (diagonalSmoothEmbedding I M (n := n)).normalClass x hn (0, v) := by
  exact (diagonalSmoothEmbedding I M (n := n)).normalClassL_apply x hn (0, v)

/-- The normal-space equivalence takes the difference on actual quotient representatives. -/
@[simp] theorem diagonalNormalSpaceEquiv_normalClass (x : M)
    (v : TangentSpace (I.prod I) (diagonalSmoothEmbedding I M (n := n) x)) :
    diagonalNormalSpaceEquiv I M hn x
      ((diagonalSmoothEmbedding I M (n := n)).normalClass x hn v) = v.2 - v.1 := by
  let d := diagonalSmoothEmbedding I M (n := n)
  let e := diagonalNormalSpaceEquiv I M hn x
  apply e.symm.injective
  refine (e.symm_apply_apply (d.normalClass x hn v)).trans ?_
  refine Eq.trans ?_ (diagonalNormalSpaceEquiv_symm_apply I M hn x (v.2 - v.1)).symm
  apply (d.normalClass_eq_iff x hn v (0, v.2 - v.1)).mpr
  apply (mem_diagonal_tangentRange_iff I M hn x _).mpr
  change v.1 - 0 = v.2 - (v.2 - v.1)
  abel

end Positive
end

section Bundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private theorem continuous_diagonalTangentDifference :
    Continuous (fun p : TotalSpace (E × E)
      ((diagonalSmoothEmbedding I M (n := 1) : M → M × M) *ᵖ (TangentSpace (I.prod I))) =>
        (⟨p.proj, p.2.2 - p.2.1⟩ : TangentBundle I M)) := by
  let d := diagonalSmoothEmbedding I M (n := 1)
  let P := TotalSpace (E × E) ((d : M → M × M) *ᵖ (TangentSpace (I.prod I)))
  have hpair : Continuous (fun p : P =>
      ((⟨p.proj, p.2.1⟩ : TangentBundle I M), (⟨p.proj, p.2.2⟩ : TangentBundle I M))) :=
    (contMDiff_equivTangentBundleProd (I := I) (M := M) (I' := I) (M' := M)
      (n := 0)).continuous.comp
        (Pullback.continuous_lift (E × E) (TangentSpace (I.prod I)) d)
  convert
    continuous_add_bundle (𝕜 := 𝕜) hpair.snd
      (continuous_smul_bundle (f := fun _ : P => (-1 : 𝕜)) continuous_const hpair.fst) using 1
  funext p
  apply congrArg (TotalSpace.mk p.proj)
  exact (sub_eq_add_neg p.2.2 p.2.1).trans
    (congrArg (p.2.2 + ·) (neg_one_smul 𝕜 (p.2.1 : TangentSpace I p.proj)).symm)

private theorem continuous_diagonalTangentRepresentative :
    Continuous (fun p : TangentBundle I M =>
      (⟨p.proj, (0, p.2)⟩ : TotalSpace (E × E)
        ((diagonalSmoothEmbedding I M (n := 1) : M → M × M) *ᵖ
          (TangentSpace (I.prod I))))) := by
  let d := diagonalSmoothEmbedding I M (n := 1)
  apply (inducing_pullbackTotalSpaceEmbedding (E × E) (TangentSpace (I.prod I))
    (d : M → M × M)).continuous_iff.mpr
  have hz : Continuous (fun p : TangentBundle I M =>
      ((zeroSection E (TangentSpace I) p.proj), p)) :=
    ((Bundle.Trivialization.continuous_zeroSection 𝕜).comp
      (FiberBundle.continuous_proj E (TangentSpace I))).prodMk continuous_id
  exact (FiberBundle.continuous_proj E (TangentSpace I)).prodMk
    ((contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := I) (M' := M)
      (n := 0)).continuous.comp hz)

/-- The intrinsic quotient normal bundle of the actual diagonal is homeomorphic, over the
original base, to the original tangent bundle. -/
@[expose] noncomputable def diagonalNormalBundleHomeomorph :
    TotalSpace E (fun x => (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) ≃ₜ
      TangentBundle I M where
  toFun p := ⟨p.proj, diagonalNormalSpaceEquiv I M one_ne_zero p.proj p.2⟩
  invFun p := ⟨p.proj, (diagonalNormalSpaceEquiv I M one_ne_zero p.proj).symm p.2⟩
  left_inv p := by
    exact congrArg (TotalSpace.mk p.proj)
      ((diagonalNormalSpaceEquiv I M one_ne_zero p.proj).symm_apply_apply p.2)
  right_inv p := by
    exact congrArg (TotalSpace.mk p.proj)
      ((diagonalNormalSpaceEquiv I M one_ne_zero p.proj).apply_symm_apply p.2)
  continuous_toFun := by
    rw [TauCeti.SmoothEmbedding.continuous_normalBundle_iff]
    convert continuous_diagonalTangentDifference I M using 1
    funext p
    rw [Function.comp_apply, TauCeti.SmoothEmbedding.normalQuotientMap_apply]
    exact congrArg (TotalSpace.mk p.proj)
      (diagonalNormalSpaceEquiv_normalClass I M one_ne_zero p.proj p.2)
  continuous_invFun := by
    convert ((diagonalSmoothEmbedding I M (n := 1)).isQuotientMap_normalQuotientMap
      (K := E) one_ne_zero).continuous.comp
        (continuous_diagonalTangentRepresentative I M) using 1
    funext p
    rw [Function.comp_apply, TauCeti.SmoothEmbedding.normalQuotientMap_apply]
    exact congrArg (TotalSpace.mk p.proj)
      (diagonalNormalSpaceEquiv_symm_apply I M one_ne_zero p.proj p.2)

/-- The total-space map is exactly the displayed fibrewise linear equivalence. -/
theorem diagonalNormalBundleHomeomorph_apply
    (p : TotalSpace E (fun x =>
      (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero)) :
    diagonalNormalBundleHomeomorph I M p =
      ⟨p.proj, diagonalNormalSpaceEquiv I M one_ne_zero p.proj p.2⟩ := rfl

/-- On original ambient tangent representatives the bundle map takes their difference. -/
theorem diagonalNormalBundleHomeomorph_normalQuotientMap
    (p : TotalSpace (E × E)
      ((diagonalSmoothEmbedding I M (n := 1) : M → M × M) *ᵖ (TangentSpace (I.prod I)))) :
    diagonalNormalBundleHomeomorph I M
        ((diagonalSmoothEmbedding I M (n := 1)).normalQuotientMap one_ne_zero p) =
      ⟨p.proj, p.2.2 - p.2.1⟩ := by
  rw [TauCeti.SmoothEmbedding.normalQuotientMap_apply]
  exact congrArg (TotalSpace.mk p.proj)
    (diagonalNormalSpaceEquiv_normalClass I M one_ne_zero p.proj p.2)

/-- The inverse bundle map retains the original base and the normal class of (0,v). -/
theorem diagonalNormalBundleHomeomorph_symm_apply (p : TangentBundle I M) :
    (diagonalNormalBundleHomeomorph I M).symm p =
      ⟨p.proj, (diagonalSmoothEmbedding I M (n := 1)).normalClass p.proj one_ne_zero
        (0, p.2)⟩ :=
  congrArg (TotalSpace.mk p.proj)
    (diagonalNormalSpaceEquiv_symm_apply I M one_ne_zero p.proj p.2)

/-- The homeomorphism is over the identity of the original base manifold. -/
@[simp] theorem diagonalNormalBundleHomeomorph_proj
    (p : TotalSpace E (fun x =>
      (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero)) :
    (diagonalNormalBundleHomeomorph I M p).proj = p.proj := rfl

/-- The inverse homeomorphism also lies over the identity of the original base. -/
@[simp] theorem diagonalNormalBundleHomeomorph_symm_proj (p : TangentBundle I M) :
    ((diagonalNormalBundleHomeomorph I M).symm p).proj = p.proj := rfl

/-- The actual normal zero section is carried to the actual tangent zero section. -/
@[simp] theorem diagonalNormalBundleHomeomorph_zeroSection (x : M) :
    diagonalNormalBundleHomeomorph I M
      (zeroSection E (fun x =>
        (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) x) =
      zeroSection E (TangentSpace I) x :=
  congrArg (TotalSpace.mk x) (map_zero (diagonalNormalSpaceEquiv I M one_ne_zero x))

/-- The inverse carries the original tangent zero section to the original normal zero section. -/
@[simp] theorem diagonalNormalBundleHomeomorph_symm_zeroSection (x : M) :
    (diagonalNormalBundleHomeomorph I M).symm (zeroSection E (TangentSpace I) x) =
      zeroSection E (fun x =>
        (diagonalSmoothEmbedding I M (n := 1)).NormalSpace x one_ne_zero) x :=
  congrArg (TotalSpace.mk x) (map_zero (diagonalNormalSpaceEquiv I M one_ne_zero x).symm)

end Bundle
end Smoothability
