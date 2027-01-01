import IndexTheory.Geometry.OrthogonalExteriorMetric
import IndexTheory.Geometry.OrientedOrthogonalSphereQuotient
import IndexTheory.Topology.OrientedPuncturedQuotient
import IndexTheory.Integration.ProductOrientation4

/-! # The actual exterior lift preserves its prescribed orientation -/
noncomputable section
open Manifold Module Set Metric DifferentialGeometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace IndexTheory

private theorem positive_comp_at
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    [IsManifold I ∞ A] [IsManifold J ∞ B] [IsManifold K ∞ C]
    {n : ℕ} {f : A → B} {g : B → C} {x : A}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) (hg : IsLocalDiffeomorphAt J K ∞ g (f x))
    (oA : ManifoldOrientation I A n) (oB : ManifoldOrientation J B n)
    (oC : ManifoldOrientation K C n)
    (hfo : Orientation.map (Fin n) (hf.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oA.orientation x) = oB.orientation (f x))
    (hgo : Orientation.map (Fin n) (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oB.orientation (f x)) = oC.orientation (g (f x))) :
    Orientation.map (Fin n) ((hf.comp K C hg).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oA.orientation x) = oC.orientation (g (f x)) := by
  have hd : ((hf.comp K C hg).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
      (hf.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.trans
        (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    exact mfderiv_comp_apply x (hg.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
  rw [hd,orientation_map_trans_fin,hfo,hgo]

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "U4" => TopologicalSpace.Opens.mk ({0}ᶜ : Set E4) isOpen_compl_singleton
local notation "IR" => (ModelWithCorners.prod 𝓘(ℝ) (𝓡 3))
local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
local notation "Q" => (Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold ρ hdet hfree)))
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

private theorem translate_real_positive (a : ℝ) :
    (DifferentialGeometry.Topology.translateDiffeomorph a).preservesOrientation
      (ManifoldOrientation.modelSpace (Basis.singleton (Fin 1) ℝ).orientation (by simp))
      (ManifoldOrientation.modelSpace (Basis.singleton (Fin 1) ℝ).orientation (by simp)) := by
  intro x
  have he : ((DifferentialGeometry.Topology.translateDiffeomorph a).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      LinearEquiv.refl ℝ ℝ := by
    apply LinearEquiv.ext
    intro v
    change mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ => y+a) x v = v
    rw [mfderiv_eq_fderiv,fderiv_add_const]
    simp only [fderiv_fun_id,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.id_apply]
    rfl
  rw [he]
  exact orientation_map_refl_apply _

/-- The actual shifted quotient coordinates carry the standard Euclidean
orientation to the canonical time-first link-cylinder orientation. -/
theorem orthogonalExteriorCoordinates_positive (x : Ext) :
    let oE := ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
    Orientation.map (Fin 4)
      ((orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      ((oE.restrictOpen Ext).orientation x) =
        (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation
            (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x) := by
  let oE := ManifoldOrientation.modelSpace
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
  let oR := radialOrthogonalSphereQuotientOrientation ρ hdet hfree
  let oC := timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
    (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
  let j : Ext → U4 := fun y => ⟨y.val, by
    change y.val ≠ 0
    exact ne_of_apply_ne norm (by simpa only [norm_zero] using ne_of_gt (hR₀.trans_lt y.property))⟩
  have hj : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ j := fun y =>
    isLocalDiffeomorphAt_subtypeCodRestrict (fun z : Ext => (j z).property)
      (isLocalDiffeomorph_subtype_val Ext y)
  have hjo : Orientation.map (Fin 4)
      (hj.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      ((oE.restrictOpen Ext).orientation x) = (oE.restrictOpen U4).orientation (j x) := by
    have hd : (hj.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
        LinearEquiv.refl ℝ E4 := by
      apply LinearEquiv.ext
      intro v
      change mfderiv (𝓡 4) (𝓡 4) j x v = v
      rw [← mfderiv_subtypeVal_comp]
      exact mfderiv_subtype_val_apply Ext x v
    rw [hd]
    exact orientation_map_refl_apply _
  let P : U4 → ℝ × Q := fun y =>
    (((puncturedOrthogonalProjection ρ hdet hfree y).2 : ℝ),
      (puncturedOrthogonalProjection ρ hdet hfree y).1)
  have hP := puncturedOrthogonalProjection_radial_isLocalDiffeomorph ρ hdet hfree
  let D := (DifferentialGeometry.Topology.translateDiffeomorph (-R₀)).prodCongr (Diffeomorph.refl (𝓡 3) Q ∞)
  have hD : D.preservesOrientation oR oR := by
    apply Diffeomorph.prodCongr_preservesOrientation (by decide) (by decide)
    · exact translate_real_positive (-R₀)
    · intro y
      have he : ((Diffeomorph.refl (𝓡 3) Q ∞).mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv =
          LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
        apply LinearEquiv.ext
        intro v
        change mfderiv (𝓡 3) (𝓡 3) id y v = v
        rw [mfderiv_id]
        rfl
      rw [he]
      exact orientation_map_refl_apply _
  let S := Diffeomorph.prodComm 𝓘(ℝ) (𝓡 3) ℝ Q ∞
  have hS : S.preservesOrientation oR oC := prodComm_preserves_timeFirstOrientation _ _
  have h₁ := positive_comp_at (hj x) (hP (j x)) (oE.restrictOpen Ext) (oE.restrictOpen U4) oR
    hjo (puncturedOrthogonalProjection_radial_positive ρ hdet hfree (j x))
  have h₂ := positive_comp_at ((hj x).comp IR (ℝ × Q) (hP (j x)))
    (D.isLocalDiffeomorph (P (j x))) (oE.restrictOpen Ext) oR oR h₁ (hD (P (j x)))
  have h₃ := positive_comp_at
    (((hj x).comp IR (ℝ × Q) (hP (j x))).comp IR (ℝ × Q) (D.isLocalDiffeomorph (P (j x))))
    (S.isLocalDiffeomorph (D (P (j x)))) (oE.restrictOpen Ext) oR oC h₂ (hS (D (P (j x))))
  have he : orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ = S ∘ D ∘ P ∘ j := by
    funext y
    apply Prod.ext
    · rfl
    · change ‖y.val‖ - R₀ = ((puncturedOrthogonalProjection ρ hdet hfree (j y)).2 : ℝ) + -R₀
      rw [puncturedOrthogonalProjection_radius]
      rfl
  have hd : ((orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      (((((hj x).comp IR (ℝ × Q) (hP (j x))).comp IR (ℝ × Q) (D.isLocalDiffeomorph (P (j x)))).comp RI (Q × ℝ)
        (S.isLocalDiffeomorph (D (P (j x))))).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 4) RI (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀) x v =
      mfderiv (𝓡 4) RI (S ∘ (D ∘ (P ∘ j))) x v
    rw [he]
  dsimp only
  rw [hd]
  rw [he]
  exact h₃


/-- An end chart with the prescribed time-first orientation induces an
orientation-preserving actual Euclidean exterior lift. -/
theorem orthogonalExteriorMap_positive
    {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
    (p : PartialDiffeomorph RI (𝓡 4) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (hpos : ∀ (z : Q) (t : ℝ) (ht : 0 < t), Orientation.map (Fin 4)
      ((p.isLocalDiffeomorphAt RI (𝓡 4) ∞
        (hsource (show (z,t) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ z,ht⟩))).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation).orientation (z,t)) =
          o.orientation (p (z,t))) (x : Ext) :
    Orientation.map (Fin 4)
      ((orthogonalExteriorMap_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (((ManifoldOrientation.modelSpace
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen Ext).orientation x) =
      o.orientation (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p x) := by
  let c := orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀
  have ht : 0 < (c x).2 := sub_pos.mpr x.property
  exact positive_comp_at
    (orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ x)
    (p.isLocalDiffeomorphAt RI (𝓡 4) ∞ (hsource ⟨mem_univ _,ht⟩))
    ((ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen Ext)
    (timeFirstOrientation (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) o
    (orthogonalExteriorCoordinates_positive ρ hdet hfree R₀ hR₀ x)
    (hpos (c x).1 (c x).2 ht)

end IndexTheory
