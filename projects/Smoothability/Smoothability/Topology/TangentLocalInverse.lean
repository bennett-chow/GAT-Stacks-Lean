/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent

/-! # Local inverses retaining the base coordinate

The inverse function theorem applied to a block-triangular differential proves a local inverse
for a smooth family of fibre maps. Tangent-bundle trivializations transfer this statement to
the original total space, without changing its topology or smooth atlas.
-/

public section
open Manifold Set
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N] [IsManifold K n P]

/-- A jointly smooth family of fibre maps is locally invertible with the base retained whenever
the fibre map at the base point is locally invertible. The total differential is a linear shear. -/
theorem isLocalDiffeomorphAt_prodMk_fst_of_right {f : M × N → P} {s : Set (M × N)}
    (hf : ContMDiffOn (I.prod J) K n f s) (hs : IsOpen s) {p : M × N} (hp : p ∈ s)
    (hi : (I.prod J).IsInteriorPoint p) (hn : 1 ≤ n)
    (hr : IsLocalDiffeomorphAt J K n (fun y => f (p.1, y)) p.2) :
    IsLocalDiffeomorphAt (I.prod J) (I.prod K) n (fun q => (q.1, f q)) p := by
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
  have hdf := (hf.contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt hn0
  let e := (ContinuousLinearEquiv.refl 𝕜 (TangentSpace I p.1)).skewProd
    (hr.mfderivToContinuousLinearEquiv hn0)
    (mfderiv I K (fun x => f (x, p.2)) p.1)
  apply TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
    (contMDiff_fst.contMDiffOn.prodMk hf) hs hp hi hn (e := e)
  rw [mfderiv_prodMk mdifferentiableAt_fst hdf, mfderiv_fst,
    mfderiv_prod_eq_add_comp hdf]
  ext v
  change (v.1, mfderiv J K (fun y => f (p.1, y)) p.2 v.2 +
      mfderiv I K (fun x => f (x, p.2)) p.1 v.1) =
    (v.1, mfderiv I K (fun x => f (x, p.2)) p.1 v.1 +
      mfderiv J K (fun y => f (p.1, y)) p.2 v.2)
  exact Prod.ext rfl (add_comm _ _)

end Smoothability



namespace Smoothability
open Bundle
variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {J : ModelWithCorners 𝕜 F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- A smooth map out of the original tangent bundle gives local coordinates with the base
retained if its restriction to the original fibre is locally invertible at zero. -/
theorem isLocalDiffeomorphAt_tangentBundle_prodMk_proj {f : TangentBundle I M → N}
    {s : Set (TangentBundle I M)} (hf : ContMDiffOn I.tangent J ∞ f s)
    (hs : IsOpen s) (x : M) (hx : zeroSection E (TangentSpace I) x ∈ s)
    (hr : IsLocalDiffeomorphAt 𝓘(𝕜, E) J ∞
      (fun v : E => f (TotalSpace.mk' E x v)) 0) :
    IsLocalDiffeomorphAt I.tangent (I.prod J) ∞ (fun p => (p.proj, f p))
      (zeroSection E (TangentSpace I) x) := by
  let e := trivializationAt E (TangentSpace I) x
  let σ : M × E → TangentBundle I M := fun q => ⟨q.1, e.symmL 𝕜 q.1 q.2⟩
  have heq : EqOn σ e.toOpenPartialHomeomorph.symm e.target := by
    intro q hq
    exact (congrArg (TotalSpace.mk q.1) (e.symmL_apply (e.mem_target.mp hq) q.2)).trans
      (e.mk_symm (e.mem_target.mp hq) q.2)
  have hσ : ContMDiffOn (I.prod 𝓘(𝕜, E)) I.tangent ∞ σ e.target :=
    e.contMDiffOn_symm.congr heq
  have hσx (v : E) : σ (x, v) = TotalSpace.mk' E x v :=
    congrArg (TotalSpace.mk x) (TauCeti.Manifold.symmL_trivializationAt_self x v)
  have hσzero : σ (x, 0) = zeroSection E (TangentSpace I) x := hσx 0
  have hp : (x, (0 : E)) ∈ e.target :=
    e.mem_target.mpr (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
  let t := e.target ∩ σ ⁻¹' s
  have ht : IsOpen t := hσ.continuousOn.isOpen_inter_preimage e.open_target hs
  have hpt : (x, (0 : E)) ∈ t := by
    refine ⟨hp, ?_⟩
    change σ (x, 0) ∈ s
    rw [hσzero]
    exact hx
  have hcomp : ContMDiffOn (I.prod 𝓘(𝕜, E)) J ∞ (f ∘ σ) t :=
    hf.comp (hσ.mono inter_subset_left) inter_subset_right
  have hr' : IsLocalDiffeomorphAt 𝓘(𝕜, E) J ∞ (fun v => (f ∘ σ) (x, v)) 0 := by
    have he : (fun v => (f ∘ σ) (x, v)) = (fun v => f (TotalSpace.mk' E x v)) :=
      funext fun v => congrArg f (hσx v)
    rw [he]
    exact hr
  have hprod := isLocalDiffeomorphAt_prodMk_fst_of_right hcomp ht hpt
    BoundarylessManifold.isInteriorPoint (by simp) hr'
  let Φ : PartialDiffeomorph I.tangent (I.prod 𝓘(𝕜, E)) (TangentBundle I M) (M × E) ∞ :=
    { toPartialEquiv := e.toOpenPartialHomeomorph.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := e.contMDiffOn
      contMDiffOn_invFun := e.contMDiffOn_symm }
  have hσlocal : IsLocalDiffeomorphAt (I.prod 𝓘(𝕜, E)) I.tangent ∞ σ (x, 0) :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ.symm) hp heq
  have h := hprod.of_comp_right (f := fun p : TangentBundle I M => (p.proj, f p)) hσlocal
  exact hσzero ▸ h

end Smoothability
