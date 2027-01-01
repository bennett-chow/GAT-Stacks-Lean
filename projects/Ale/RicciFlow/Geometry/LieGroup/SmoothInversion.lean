/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # Smooth inversion follows from smooth multiplication on a Banach manifold -/

noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LieGroup
variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [ContMDiffMul I ∞ G]

private def shear : (E × E) ≃L[ℝ] (E × E) where
  toFun v := (v.1, v.1 + v.2)
  invFun v := (v.1, v.2 - v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' v w := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; abel
  map_smul' a v := by ext <;> simp [smul_add]
  continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)

set_option backward.isDefEq.respectTransparency false in
/-- Smooth multiplication on a real Banach manifold group forces smooth
inversion. No continuity of inversion is assumed: the inverse function
theorem constructs it from `(x,y) ↦ (x,xy)` at the identity. -/
theorem of_contMDiffMul : LieGroup I ∞ G := by
  let F : G × G → G × G := fun q => (q.1, q.1 * q.2)
  have hF : ContMDiff (I.prod I) (I.prod I) ∞ F :=
    contMDiff_fst.prodMk (contMDiff_mul I ∞)
  have hd : mfderiv (I.prod I) (I.prod I) F (1, 1) =
      (shear (E := E)).toContinuousLinearMap := by
    rw [mfderiv_prodMk mdifferentiableAt_fst
      ((contMDiff_mul I ∞).mdifferentiableAt (by simp)), mfderiv_fst]
    apply ContinuousLinearMap.ext
    intro v
    change E × E at v
    change (v.1, mfderiv (I.prod I) I (fun q : G × G => q.1 * q.2) (1, 1) v) =
      (v.1, v.1 + v.2)
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I ∞).mdifferentiableAt (by simp))]
    have hr : (fun z : G => z * 1) = id := funext mul_one
    have hl : (fun z : G => 1 * z) = id := funext one_mul
    rw [hr, hl, mfderiv_id]
    rfl
  have hloc : IsLocalDiffeomorphAt (I.prod I) (I.prod I) ∞ F (1, 1) := by
    apply isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      F hF.contMDiffOn isOpen_univ (1, 1) (mem_univ _) (shear (E := E))
    have h := hF.mdifferentiableAt (x := (1, 1)) (by simp) |>.hasMFDerivAt
    rwa [hd] at h
  have hFone : F (1, 1) = (1, 1) := by simp [F]
  have hinvone : ContMDiffAt I I ∞ (fun x : G => x⁻¹) 1 := by
    have hψ : ContMDiffAt (I.prod I) (I.prod I) ∞ hloc.localInverse (1, 1) := by
      simpa only [hFone] using hloc.contMDiffAt_localInverse
    have hpair : ContMDiffAt I (I.prod I) ∞ (fun x : G => (x, (1 : G))) 1 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    have hjoin : ContMDiffAt I (I.prod I) ∞ (fun x : G => hloc.localInverse (x, 1)) 1 :=
      hψ.comp (f := fun x : G => (x, (1 : G))) 1 hpair
    have hsm : ContMDiffAt I I ∞ (fun x : G => (hloc.localInverse (x, 1)).2) 1 :=
      contMDiffAt_snd.comp 1 hjoin
    apply hsm.congr_of_eventuallyEq
    have hsrc : hloc.localInverse.source ∈ 𝓝 ((1, 1) : G × G) := by
      simpa only [hFone] using
        hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hsrc]
      with x hx
    have hright := hloc.localInverse_right_inv hx
    have hfst : (hloc.localInverse (x, 1)).1 = x := congrArg Prod.fst hright
    have hmul : x * (hloc.localInverse (x, 1)).2 = 1 := by
      have h := congrArg Prod.snd hright
      change (hloc.localInverse (x, 1)).1 * (hloc.localInverse (x, 1)).2 = 1 at h
      rwa [hfst] at h
    exact inv_eq_of_mul_eq_one_right hmul
  refine { contMDiff_inv := ?_ }
  intro g
  have hlocal : ContMDiffAt I I ∞ (fun x : G => x⁻¹) (g⁻¹ * g) := by
    simpa only [inv_mul_cancel] using hinvone
  have h := (contMDiff_mul_right (I := I) (n := ∞) (a := g⁻¹)).contMDiffAt.comp g
    (hlocal.comp g (contMDiff_mul_left (I := I) (n := ∞) (a := g⁻¹)).contMDiffAt)
  simpa only [Function.comp_def, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one] using h

end LieGroup
