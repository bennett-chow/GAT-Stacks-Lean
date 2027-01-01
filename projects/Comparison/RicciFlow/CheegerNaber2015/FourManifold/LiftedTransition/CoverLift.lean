/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.EuclideanCover
import RicciFlow.CheegerNaber2015.FourManifold.Attaching.Lifts
import Mathlib.Analysis.Convex.Contractible

/-! Smooth Cartesian lifts on a whole annular overlap. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V₄) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩

/-- A radial open annulus in the Cartesian universal cover. -/
def openCartesianAnnulus (a b : ℝ) : TopologicalSpace.Opens V₄ :=
  ⟨(fun x : V₄ => ‖x‖) ⁻¹' Ioo a b,isOpen_Ioo.preimage continuous_norm⟩

private def annulusHomeomorph {a b : ℝ} (ha : 0 ≤ a) :
    openCartesianAnnulus a b ≃ₜ (S³ × Ioo a b) := by
  let P := homeomorphUnitSphereProd V₄
  let N (x : openCartesianAnnulus a b) : ({0}ᶜ : Set V₄) :=
    ⟨x.val,norm_ne_zero_iff.mp (ha.trans_lt x.property.1).ne'⟩
  let f (x : openCartesianAnnulus a b) : S³ × Ioo a b := ((P (N x)).1,⟨‖x.val‖,x.property⟩)
  let r (q : S³ × Ioo a b) : Ioi (0:ℝ) := ⟨q.2.val,ha.trans_lt q.2.property.1⟩
  let h (q : S³ × Ioo a b) := P.symm (q.1,r q)
  have hr (q : S³ × Ioo a b) : ‖(h q).val‖ = q.2.val := by
    change ‖(P.symm (q.1,r q)).val‖ = _
    rw [homeomorphUnitSphereProd_symm_apply_coe,norm_smul,Real.norm_eq_abs,
      abs_of_pos (r q).property,norm_eq_of_mem_sphere,mul_one]
  let g (q : S³ × Ioo a b) : openCartesianAnnulus a b :=
    ⟨(h q).val,by change ‖(h q).val‖ ∈ Ioo a b; rw [hr]; exact q.2.property⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    have he : ((f x).1,r (f x)) = P (N x) :=
      Prod.ext rfl (Subtype.ext (homeomorphUnitSphereProd_apply_snd_coe V₄ (N x)).symm)
    apply Subtype.ext
    change (P.symm ((f x).1,r (f x))).val = x.val
    rw [he,P.symm_apply_apply]
  · intro q
    have he : N (g q) = h q := rfl
    refine Prod.ext ?_ (Subtype.ext (hr q))
    change (P (N (g q))).1 = _
    rw [he,show h q = P.symm (q.1,r q) from rfl,P.apply_symm_apply]
  · have hn : Continuous N := continuous_subtype_val.subtype_mk _
    exact (continuous_fst.comp (P.continuous.comp hn)).prodMk
      ((continuous_norm.comp continuous_subtype_val).subtype_mk _)
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (P.symm.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))

theorem simplyConnectedSpace_openCartesianAnnulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    SimplyConnectedSpace (openCartesianAnnulus a b) := by
  let : SimplyConnectedSpace S³ :=
    RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 3) (by decide)
  let : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr hab)
  let h := ((ContinuousMap.HomotopyEquiv.refl S³).prodCongr
    (ContractibleSpace.hequiv_unit (Ioo a b)).some).trans
      (Homeomorph.prodUnique S³ Unit).toHomotopyEquiv
  exact ((annulusHomeomorph ha).toHomotopyEquiv.trans h).simplyConnectedSpace

theorem roundShellCover_smul_of_direction (Q : RoundSphereQuotient V₄ 3)
    (r : positiveRadius) (w : S³) : roundShellCover Q (r.val • w.val) = (r,Q.proj w) := by
  let P := roundPolarFour (Diffeomorph.refl (𝓡 3) S³ ∞)
  let π := rayCover Q (Diffeomorph.refl (𝓡 3) Q.Q ∞)
  have hh : roundShellCover Q ∘ (Subtype.val : puncturedFourSpace → V₄) = π ∘ P.symm :=
    Function.extend_comp Subtype.val_injective ..
  have h := congrFun hh (P (r,w))
  change roundShellCover Q (r.val • w.val) = π (P.symm (P (r,w))) at h
  rw [P.symm_apply_apply] at h
  exact h.trans (Prod.ext rfl (Diffeomorph.apply_symm_apply (Diffeomorph.refl (𝓡 3) Q.Q ∞) _))

/-- Every smooth map of a Cartesian annulus into a punctured quotient has one smooth
Cartesian lift on the entire annulus. Its chosen angular lift fixes the covering ambiguity. -/
theorem exists_smooth_roundShellCover_lift (Q : RoundSphereQuotient V₄ 3)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (f : V₄ → positiveRadius × Q.Q)
    (hf : ContMDiffOn (𝓡 4) J ∞ f (openCartesianAnnulus a b))
    (p : openCartesianAnnulus a b) (w : S³) (hw : Q.proj w = (f p.val).2) :
    ∃ L : V₄ → V₄, ContDiffOn ℝ ∞ L (openCartesianAnnulus a b) ∧
      L p.val = (f p.val).1.val • w.val ∧
      ∀ x ∈ openCartesianAnnulus a b, L x ≠ 0 ∧ roundShellCover Q (L x) = f x := by
  let U := openCartesianAnnulus a b
  let : SimplyConnectedSpace U := simplyConnectedSpace_openCartesianAnnulus ha hab
  let F (q : U) := f q.val
  have hF : ContMDiff (𝓡 4) J ∞ F := fun q =>
    contMDiffAt_subtype_iff.mpr (hf.contMDiffAt (U.isOpen.mem_nhds q.property))
  obtain ⟨D,hp,hproj,hD⟩ := DifferentialGeometry.Topology.exists_contMDiff_lift_of_simplyConnected
    Q.isCoveringMap_proj (round_quotient_local_diffeomorph Q) (Prod.snd ∘ F)
    (contMDiff_snd.comp hF) p w hw
  let L₀ (q : U) : V₄ := (F q).1.val • (D q).val
  have hL₀ : ContMDiff (𝓡 4) (𝓡 4) ∞ L₀ :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp hF)).smul ((contMDiff_coe_sphere
      (n := 3)).comp hD)
  let L := Subtype.val.extend L₀ (fun _ : V₄ => 0)
  have hL : L ∘ (Subtype.val : U → V₄) = L₀ := Function.extend_comp Subtype.val_injective ..
  have he (q : U) : L q.val = (F q).1.val • (D q).val := congrFun hL q
  refine ⟨L,contMDiffOn_iff_contDiffOn.mp (fun x hx => ?_),?_,?_⟩
  · apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (x := (⟨x,hx⟩ : U))]
    change ContMDiffAt (𝓡 4) (𝓡 4) ∞ (L ∘ Subtype.val) _
    rw [hL]
    exact hL₀.contMDiffAt
  · rw [he p,hp]
  · intro x hx
    let z : U := ⟨x,hx⟩
    change L z.val ≠ 0 ∧ roundShellCover Q (L z.val) = F z
    rw [he z,roundShellCover_smul_of_direction]
    refine ⟨?_,Prod.ext rfl (hproj z)⟩
    apply norm_ne_zero_iff.mp
    rw [norm_smul,Real.norm_eq_abs,norm_eq_of_mem_sphere,mul_one]
    exact (abs_pos.mpr (show 0 < (F z).1.val from (F z).1.property).ne').ne'

end DifferentialGeometry.FourManifold
