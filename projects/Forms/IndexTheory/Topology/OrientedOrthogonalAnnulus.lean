import IndexTheory.Topology.OrientedOrthogonalSphereQuotient
import IndexTheory.Topology.ModelOrientation
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
import DifferentialGeometry.Topology.Manifold.ProductOrientationCongruence
import DifferentialGeometry.Topology.Manifold.SpherePolarCoordinates
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Maps.Proper.Basic

/-! # Radial extensions of the actual oriented spherical quotient -/

noncomputable section
open Metric Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- Extending the actual projection by the identity in the radial coordinate
remains a smooth local diffeomorphism. -/
theorem orthogonalSphereProjection_prod_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (orthogonalSphereProjection ρ hdet hfree) (id : ℝ → ℝ)) :=
  DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.isLocalDiffeomorph_prod_real
    _ (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree)

/-- With radius first, extending the actual projection remains a smooth local
 diffeomorphism in the exterior convention. -/
theorem orthogonalSphereProjection_radial_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (id : ℝ → ℝ) (orthogonalSphereProjection ρ hdet hfree)) := by
  let A := Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 3) ℝ S3 ∞
  let B := Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ, ℝ)
    (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier ℝ ∞
  exact isLocalDiffeomorph_comp B.isLocalDiffeomorph
    (isLocalDiffeomorph_comp
      (orthogonalSphereProjection_prod_isLocalDiffeomorph ρ hdet hfree) A.isLocalDiffeomorph)

/-- The standard radial-first orientation on the unit-sphere cylinder. -/
def radialSphereOrientation :
    ManifoldOrientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × S3) 4 :=
  productOrientation 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide)
    (ManifoldOrientation.modelSpace (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp))
    (sphereOrientation 3 (by decide))

/-- The radial-first orientation on the cylinder over the actual sphere quotient. -/
def radialOrthogonalSphereQuotientOrientation :
    ManifoldOrientation (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) 4 :=
  productOrientation 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide)
    (ManifoldOrientation.modelSpace (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp))
    (orthogonalSphereQuotientManifold ρ hdet hfree).orientation

private theorem radial_projection_positive
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N]
    (f : M → N) (hp : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f)
    (hprod : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (id : ℝ → ℝ) f))
    (oM : ManifoldOrientation (𝓡 3) M 3) (oN : ManifoldOrientation (𝓡 3) N 3)
    (hpos : ∀ x, Orientation.map (Fin 3)
      (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
        oN.orientation (f x)) (z : ℝ × M) :
    let oR := ManifoldOrientation.modelSpace (Module.Basis.singleton (Fin 1) ℝ).orientation
      (by simp : Module.finrank ℝ ℝ = 1)
    Orientation.map (Fin 4) (hprod.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
        ((productOrientation 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide) oR oM).orientation z) =
      (productOrientation 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide) oR oN).orientation (z.1, f z.2) := by
  let B := (hp.mfderivToContinuousLinearEquiv (by simp) z.2).toLinearEquiv
  let A := LinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, ℝ) z.1)
  let D := (hprod.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  have hd : D = A.prodCongr B := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.map (id : ℝ → ℝ) f) z v = _
    rw [mfderiv_prodMap mdifferentiableAt_id (hp.mdifferentiable (by simp) z.2), mfderiv_id]
    rfl
  let b : Module.Basis (Fin 1) ℝ (TangentSpace 𝓘(ℝ, ℝ) z.1) :=
    Module.Basis.singleton (Fin 1) ℝ
  let oR := ManifoldOrientation.modelSpace (Module.Basis.singleton (Fin 1) ℝ).orientation
    (by simp : Module.finrank ℝ ℝ = 1)
  let c := (oM.orientation z.2).someBasis
    (by
      rw [Fintype.card_fin]
      exact oM.dimension_eq.symm)
  have hc : c.orientation = oM.orientation z.2 :=
    Orientation.someBasis_orientation _ _
  have hb : b.orientation = oR.orientation z.1 := rfl
  have hchar := productOrientation_characterization 𝓘(ℝ, ℝ) (𝓡 3)
    (by decide) (by decide) oR oM z.1 z.2 b c hb hc
  have hb' : (b.map A).orientation = oR.orientation z.1 := by
    rw [Module.Basis.orientation_map, hb]
    exact orientation_map_refl_apply _
  have hc' : (c.map B).orientation =
      oN.orientation
        (f z.2) := by
    rw [Module.Basis.orientation_map, hc]
    exact hpos z.2
  change Orientation.map (Fin 4) D _ = _
  rw [show (productOrientation 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide) oR oM).orientation z =
    (productTangentBasis 𝓘(ℝ, ℝ) (𝓡 3) b c).orientation from hchar.symm, hd]
  exact (productTangentBasis_orientation_map
    (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (J' := 𝓡 3)
    (x := z.1) (y := z.2) (x' := z.1) (y' := f z.2) b c A B).trans
    (productOrientation_characterization 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide)
      oR oN z.1 (f z.2) (b.map A) (c.map B) hb' hc')

/-- The radial extension preserves the radial-first exterior orientation. -/
theorem orthogonalSphereProjection_radial_positive (z : ℝ × S3) :
    Orientation.map (Fin 4)
        ((orthogonalSphereProjection_radial_isLocalDiffeomorph ρ hdet hfree).mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
        (radialSphereOrientation.orientation z) =
      (radialOrthogonalSphereQuotientOrientation ρ hdet hfree).orientation
        (z.1, orthogonalSphereProjection ρ hdet hfree z.2) := by
  exact radial_projection_positive (orthogonalSphereProjection ρ hdet hfree)
    (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree)
    (orthogonalSphereProjection_radial_isLocalDiffeomorph ρ hdet hfree)
    (sphereOrientation 3 (by decide))
    (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
    (orthogonalSphereProjection_positive ρ hdet hfree) z

/-- Adding a fixed radial coordinate does not change the number of sheets. -/
theorem orthogonalSphereProjection_prod_encard_fiber {Z : Type*}
    (y : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Z) :
    {x : S3 × Z |
      Prod.map (orthogonalSphereProjection ρ hdet hfree) (id : Z → Z) x = y}.encard =
      (Nat.card Γ : ℕ∞) := by
  let p := orthogonalSphereProjection ρ hdet hfree
  let e : {x : S3 × Z | Prod.map p (id : Z → Z) x = y} ≃
      {x : S3 | p x = y.1} := {
    toFun := fun x => ⟨x.1.1, congrArg Prod.fst x.2⟩
    invFun := fun x => ⟨(x.1, y.2), Prod.ext x.2 rfl⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl (congrArg Prod.snd x.2).symm)
    right_inv := fun x => rfl }
  exact (ENat.card_congr e).trans
    (orthogonalSphereProjection_encard_fiber ρ hdet hfree y.1)

/-- The radial extension is an actual covering, including on the noncompact
full radial product. -/
theorem orthogonalSphereProjection_prod_isCoveringMap
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] :
    IsCoveringMap (Prod.map (orthogonalSphereProjection ρ hdet hfree) (id : Z → Z)) := by
  let p := orthogonalSphereProjection ρ hdet hfree
  have hp := orthogonalSphereProjection_isCoveringMap ρ hdet hfree
  have hproper : IsProperMap (Prod.map p (id : Z → Z)) :=
    hp.continuous.isProperMap.prodMap isProperMap_id
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    exact Set.finite_of_encard_eq_coe
      (orthogonalSphereProjection_prod_encard_fiber ρ hdet hfree y)
  · rw [Set.preimage_univ]
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp
    intro x
    obtain ⟨e, he, hpe⟩ := hp.isLocalHomeomorph x.1
    refine ⟨e.prod (OpenPartialHomeomorph.refl Z), ⟨he, Set.mem_univ _⟩, ?_⟩
    change Prod.map (orthogonalSphereProjection ρ hdet hfree) id = _
    rw [hpe]
    rfl

/-- The projection on the actual punctured Euclidean space, expressed through
its canonical polar homeomorphism. Its first component is the unit direction
modulo the supplied representation; its second component is the positive norm. -/
def puncturedOrthogonalProjection :
    ({0}ᶜ : Set E4) →
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ioi (0 : ℝ) :=
  Prod.map (orthogonalSphereProjection ρ hdet hfree) id ∘ homeomorphUnitSphereProd E4

@[simp] theorem puncturedOrthogonalProjection_radius (x : ({0}ᶜ : Set E4)) :
    ((puncturedOrthogonalProjection ρ hdet hfree x).2 : ℝ) = ‖(x : E4)‖ :=
  homeomorphUnitSphereProd_apply_snd_coe E4 x

@[simp] theorem puncturedOrthogonalProjection_direction (x : ({0}ᶜ : Set E4)) :
    (puncturedOrthogonalProjection ρ hdet hfree x).1 =
      orthogonalSphereProjection ρ hdet hfree ((homeomorphUnitSphereProd E4 x).1) := rfl

/-- The actual projection from punctured Euclidean space is a covering. -/
theorem puncturedOrthogonalProjection_isCoveringMap :
    IsCoveringMap (puncturedOrthogonalProjection ρ hdet hfree) :=
  (orthogonalSphereProjection_prod_isCoveringMap ρ hdet hfree).comp_homeomorph (homeomorphUnitSphereProd E4)

/-- Every fiber in the punctured Euclidean covering has the original group order. -/
theorem puncturedOrthogonalProjection_encard_fiber
    (y : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ioi (0 : ℝ)) :
    {x : ({0}ᶜ : Set E4) | puncturedOrthogonalProjection ρ hdet hfree x = y}.encard =
      (Nat.card Γ : ℕ∞) := by
  let e := (homeomorphUnitSphereProd E4).toEquiv
  let p := Prod.map (orthogonalSphereProjection ρ hdet hfree) (id : Ioi (0 : ℝ) → _)
  let ef : {x : ({0}ᶜ : Set E4) | p (e x) = y} ≃
      {x : S3 × Ioi (0 : ℝ) | p x = y} := {
    toFun := fun x => ⟨e x.1, x.2⟩
    invFun := fun x => ⟨e.symm x.1, by
      change p (e (e.symm x.1)) = y
      rw [e.apply_symm_apply]
      exact x.2⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
  exact (ENat.card_congr ef).trans
    (orthogonalSphereProjection_prod_encard_fiber ρ hdet hfree y)

/-- On every positive radial ray, the actual Euclidean projection is precisely
the given sphere projection at the same radius. -/
theorem puncturedOrthogonalProjection_smul (x : S3) {r : ℝ} (hr : 0 < r) :
    puncturedOrthogonalProjection ρ hdet hfree
        ⟨r • (x : E4), smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere x)⟩ =
      (orthogonalSphereProjection ρ hdet hfree x, ⟨r, hr⟩) := by
  have he : (homeomorphUnitSphereProd E4).symm (x, ⟨r, hr⟩) =
      (⟨r • (x : E4), smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere x)⟩ :
        ({0}ᶜ : Set E4)) := rfl
  rw [← he]
  exact congrArg (Prod.map (orthogonalSphereProjection ρ hdet hfree) id)
    ((homeomorphUnitSphereProd E4).apply_symm_apply (x, ⟨r, hr⟩))

/-- The punctured Euclidean projection identifies precisely the orbits of the
original orthogonal representation, with the radial coordinate preserved. -/
theorem puncturedOrthogonalProjection_eq_iff
    (x y : ({0}ᶜ : Set E4)) :
    puncturedOrthogonalProjection ρ hdet hfree x =
        puncturedOrthogonalProjection ρ hdet hfree y ↔
      ∃ a : Γ, ρ a (y : E4) = (x : E4) := by
  let e := homeomorphUnitSphereProd E4
  constructor
  · intro h
    have hr : ((e y).2 : ℝ) = ((e x).2 : ℝ) :=
      (congrArg (fun z => (z.2 : ℝ)) h).symm
    have hd := (orthogonalSphereProjection_eq_iff ρ hdet hfree (e x).1 (e y).1).mp
      (congrArg Prod.fst h)
    obtain ⟨a, ha⟩ := hd
    refine ⟨a, ?_⟩
    have hx : ((e x).2 : ℝ) • ((e x).1 : E4) = (x : E4) :=
      congrArg Subtype.val (e.symm_apply_apply x)
    have hy : ((e y).2 : ℝ) • ((e y).1 : E4) = (y : E4) :=
      congrArg Subtype.val (e.symm_apply_apply y)
    calc
      ρ a (y : E4) = ρ a (((e y).2 : ℝ) • ((e y).1 : E4)) := congrArg (ρ a) hy.symm
      _ = ((e y).2 : ℝ) • ρ a ((e y).1 : E4) := map_smul (ρ a) _ _
      _ = (x : E4) := by rw [ha, hr, hx]
  · rintro ⟨a, ha⟩
    have hn : ‖(x : E4)‖ = ‖(y : E4)‖ := by rw [← ha, (ρ a).norm_map]
    apply Prod.ext
    · apply (orthogonalSphereProjection_eq_iff ρ hdet hfree (e x).1 (e y).1).mpr
      refine ⟨a, ?_⟩
      dsimp only [e]
      rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_fst_coe,
        map_smul, ha, hn]
    · apply Subtype.ext
      simpa only [puncturedOrthogonalProjection_radius] using hn

/-- The orthogonal action restricts to actual nonzero vectors. -/
@[instance_reducible]
def orthogonalPuncturedAction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : Γ →* (E ≃ₗᵢ[ℝ] E)) : MulAction Γ ({0}ᶜ : Set E) where
  smul a x := ⟨σ a x, fun h => x.2 ((σ a).injective (by simpa using h))⟩
  one_smul x := Subtype.ext (by
    change σ 1 (x : E) = (x : E)
    rw [map_one]
    rfl)
  mul_smul a b x := Subtype.ext (by
    change σ (a * b) (x : E) = σ a (σ b (x : E))
    rw [map_mul]
    rfl)

/-- Every quotient point and positive radius has an actual nonzero preimage. -/
theorem puncturedOrthogonalProjection_surjective :
    Function.Surjective (puncturedOrthogonalProjection ρ hdet hfree) :=
  ((orthogonalSphereProjection_surjective ρ hdet hfree).prodMap Function.surjective_id).comp (homeomorphUnitSphereProd E4).surjective

/-- The actual punctured orbit quotient is canonically the radial product of the
same spherical quotient. This homeomorphism is induced by the explicit polar map. -/
def puncturedOrthogonalQuotientHomeomorph :
    letI := orthogonalPuncturedAction ρ
    MulAction.orbitRel.Quotient Γ ({0}ᶜ : Set E4) ≃ₜ
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ioi (0 : ℝ) := by
  letI := orthogonalPuncturedAction ρ
  let p : C(({0}ᶜ : Set E4),
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ioi (0 : ℝ)) :=
    ⟨puncturedOrthogonalProjection ρ hdet hfree,
      (puncturedOrthogonalProjection_isCoveringMap ρ hdet hfree).continuous⟩
  have hq : Topology.IsQuotientMap p :=
    (puncturedOrthogonalProjection_isCoveringMap ρ hdet hfree).isQuotientMap
      (puncturedOrthogonalProjection_surjective ρ hdet hfree)
  refine (Homeomorph.Quotient.congrRight (r := MulAction.orbitRel Γ ({0}ᶜ : Set E4))
    (r' := Setoid.ker p) ?_).trans (Topology.IsQuotientMap.homeomorph (f := p) hq)
  intro x y
  change x ∈ MulAction.orbit Γ y ↔
    puncturedOrthogonalProjection ρ hdet hfree x = puncturedOrthogonalProjection ρ hdet hfree y
  rw [puncturedOrthogonalProjection_eq_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp h
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact MulAction.mem_orbit_iff.mpr ⟨a, Subtype.ext ha⟩

/-- The quotient identification sends an actual vector class to its actual
projected unit direction and positive radius. -/
theorem puncturedOrthogonalQuotientHomeomorph_projection (x : ({0}ᶜ : Set E4)) :
    letI := orthogonalPuncturedAction ρ
    puncturedOrthogonalQuotientHomeomorph ρ hdet hfree
        (Quotient.mk (MulAction.orbitRel Γ ({0}ᶜ : Set E4)) x) =
      puncturedOrthogonalProjection ρ hdet hfree x := rfl

/-- Inverse compatibility retains the actual vector orbit. -/
theorem puncturedOrthogonalQuotientHomeomorph_symm_projection (x : ({0}ᶜ : Set E4)) :
    letI := orthogonalPuncturedAction ρ
    (puncturedOrthogonalQuotientHomeomorph ρ hdet hfree).symm
        (puncturedOrthogonalProjection ρ hdet hfree x) =
      Quotient.mk (MulAction.orbitRel Γ ({0}ᶜ : Set E4)) x := by
  let := orthogonalPuncturedAction ρ
  apply (puncturedOrthogonalQuotientHomeomorph ρ hdet hfree).injective
  rw [Homeomorph.apply_symm_apply, puncturedOrthogonalQuotientHomeomorph_projection]

end IndexTheory
