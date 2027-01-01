import IndexTheory.Topology.OrthogonalExteriorCoordinates
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-! # Actual Euclidean coordinate spheres and their radial derivative -/
noncomputable section
open Set Manifold Metric DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
variable (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- The actual Euclidean sphere of physical radius `r` inside the exterior. -/
def exteriorSphereMap (r : ℝ) (hr : R₀ < r) : C^∞⟮𝓡 3,S3;𝓡 4,Ext⟯ := by
  have hmem (z : S3) : r • (z : E4) ∈ Ext := by
    change R₀ < ‖r • (z : E4)‖
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (hR₀.trans_lt hr),
      mem_sphere_zero_iff_norm.mp z.property,mul_one] using hr
  refine ⟨fun z => ⟨r • (z : E4),hmem z⟩,?_⟩
  intro z
  have hf : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun y : S3 => r • (y : E4)) :=
    (contMDiff_const : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun _ : S3 => r)).smul
      (contMDiff_coe_sphere (n := 3) (m := ∞))
  exact codRestr_contMDiffAt hmem (hf z)

@[simp] theorem exteriorSphereMap_coe (r : ℝ) (hr : R₀ < r) (z : S3) :
    (exteriorSphereMap R₀ hR₀ r hr z : E4) = r • (z : E4) := rfl

private def exteriorRadialCurve (z : S3) :
    C^∞⟮𝓘(ℝ),TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi;𝓡 4,Ext⟯ := by
  have hmem (t : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi) : (t : ℝ) • (z : E4) ∈ Ext := by
    change R₀ < ‖(t : ℝ) • (z : E4)‖
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (hR₀.trans_lt t.property),
      mem_sphere_zero_iff_norm.mp z.property,mul_one] using (show R₀ < (t : ℝ) from t.property)
  refine ⟨fun t => ⟨(t : ℝ) • (z : E4),hmem t⟩,?_⟩
  intro t
  exact codRestr_contMDiffAt hmem
    ((contMDiff_subtype_val.smul contMDiff_const).contMDiffAt)

private theorem mfderiv_exteriorRadialCurve (z : S3)
    (t : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi) :
    mfderiv 𝓘(ℝ) (𝓡 4) (exteriorRadialCurve R₀ hR₀ z) t (1 : ℝ) = (z : E4) := by
  rw [← mfderiv_subtypeVal_comp]
  change mfderiv 𝓘(ℝ) (𝓡 4) (fun s : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi =>
    (s : ℝ) • (z : E4)) t (1 : ℝ) = _
  erw [DifferentialGeometry.mfderiv_restrict_open (fun s : ℝ => s • (z : E4))
    (TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi) t]
  change mfderiv 𝓘(ℝ) (𝓡 4) ((ContinuousLinearMap.id ℝ ℝ).smulRight (z : E4)) (t : ℝ) 1 = _
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  change (1 : ℝ) • (z : E4) = (z : E4)
  exact one_smul ℝ (z : E4)

variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- On the actual radius sphere, quotient direction is fixed and the shifted
radial coordinate has derivative one in the outward unit radial direction. -/
theorem mfderiv_orthogonalExteriorCoordinates_radialUnit
    (r : ℝ) (hr : R₀ < r) (z : S3) :
    mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ))
      (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀)
      (exteriorSphereMap R₀ hR₀ r hr z) (z : E4) = (0,1) := by
  let a := exteriorRadialCurve R₀ hR₀ z
  let t : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi := ⟨r,hr⟩
  let c := orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀
  have he : c ∘ a = fun s : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi =>
      (orthogonalSphereProjection ρ hdet hfree z,(s : ℝ)-R₀) := by
    funext s
    exact orthogonalExteriorCoordinates_smul ρ hdet hfree R₀ hR₀ z s.property
  have hc := mfderiv_comp_apply t
    ((orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀).contMDiff.mdifferentiable (by simp) (a t))
    (a.contMDiff.mdifferentiable (by simp) t) (1 : ℝ)
  rw [mfderiv_exteriorRadialCurve] at hc
  have hs : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ)
      (fun s : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi => (s : ℝ)-R₀) t :=
    (show ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun s : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi => (s : ℝ)-R₀) from
      contMDiff_subtype_val.sub contMDiff_const).mdifferentiable (by simp) t
  rw [he,mfderiv_prodMk mdifferentiableAt_const hs,mfderiv_const] at hc
  have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ)
      (fun s : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi => (s : ℝ)-R₀) t (1 : ℝ) = (1 : ℝ) := by
    erw [DifferentialGeometry.mfderiv_restrict_open (fun s : ℝ => s-R₀)
      (TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi) t,mfderiv_eq_fderiv]
    rw [fderiv_sub_const]
    simp only [fderiv_fun_id]
    rfl
  have hv := hc.symm
  change mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) c (a t) (z : E4) =
    (0,mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : TopologicalSpace.Opens.mk (Ioi R₀) isOpen_Ioi =>
      (s : ℝ)-R₀) t (1 : ℝ)) at hv
  rw [hd] at hv
  exact hv

/-- The same radial derivative, on the actual position vector at physical radius `r`. -/
theorem mfderiv_orthogonalExteriorCoordinates_radial
    (r : ℝ) (hr : R₀ < r) (z : S3) :
    mfderiv (𝓡 4) ((𝓡 3).prod 𝓘(ℝ))
      (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀)
      (exteriorSphereMap R₀ hR₀ r hr z) (r • (z : E4)) = (0,r) := by
  erw [map_smul,mfderiv_orthogonalExteriorCoordinates_radialUnit R₀ hR₀ ρ hdet hfree r hr z]
  change (r • (0 : EuclideanSpace ℝ (Fin 3)),r * (1 : ℝ)) = (0,r)
  simp

end IndexTheory
