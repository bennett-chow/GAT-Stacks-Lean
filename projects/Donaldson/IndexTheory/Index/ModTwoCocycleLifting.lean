import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Cochains
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBasis
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic

/-!
# Lifting mod-two cocycles on the original singular chain complex

Mod-two cochains here are integer-linear maps from the existing actual integral
singular chain groups to Z/2. Their differential uses the same original boundary.
This is a coefficient specialization, not a replacement for the existing integral
cochains or integral cohomology. The lifting theorem does not define w₂ or assert
line-bundle realization or spin-c obstruction theory.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace IndexTheory.Index

universe u

/-- The mod-two coefficient module, lifted only to match the chain universe. -/
abbrev modTwoSingularCoefficients : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (ULift.{u} (ZMod 2))

/-- Literal coefficient reduction from the existing integral coefficients. -/
def modTwoCoefficientReduction :
    integralSingularCoefficients.{u} →ₗ[ℤ] modTwoSingularCoefficients.{u} :=
  ULift.moduleEquiv.symm.toLinearMap.comp
    ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp ULift.moduleEquiv.toLinearMap)

@[simp] theorem modTwoCoefficientReduction_apply (z : integralSingularCoefficients.{u}) :
    modTwoCoefficientReduction z = ULift.up (z.down : ZMod 2) := rfl

theorem modTwoCoefficientReduction_surjective :
    Function.Surjective modTwoCoefficientReduction.{u} := by
  intro z
  exact ⟨ULift.up (z.down.cast : ℤ), ULift.ext (ZMod.intCast_zmod_cast z.down)⟩

theorem two_zsmul_integralCoefficient_injective :
    Function.Injective (fun z : integralSingularCoefficients.{u} => (2 : ℤ) • z) := by
  intro z w h
  apply ULift.ext
  have h' := congrArg ULift.down h
  change (2 : ℤ) * z.down = 2 * w.down at h'
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h'

theorem modTwoCoefficientReduction_eq_zero_iff (z : integralSingularCoefficients.{u}) :
    modTwoCoefficientReduction z = 0 ↔
      ∃ w : integralSingularCoefficients.{u}, (2 : ℤ) • w = z := by
  constructor
  · intro h
    have hd : (2 : ℤ) ∣ z.down := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd z.down 2).mp (congrArg ULift.down h)
    obtain ⟨m, hm⟩ := hd
    exact ⟨ULift.up m, ULift.ext hm.symm⟩
  · rintro ⟨w, rfl⟩
    apply ULift.ext
    change (((2 : ℤ) * w.down : ℤ) : ZMod 2) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) * w.down) 2).mpr ⟨w.down, rfl⟩

variable {X : Type u} [TopologicalSpace X]

/-- Actual singular cochains with mod-two coefficients, on the original chains. -/
abbrev modTwoSingularCochain (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  (integralSingularChains X).X n →ₗ[ℤ] modTwoSingularCoefficients.{u}

/-- Precomposition with the same original singular boundary as the integral
coboundary. -/
def modTwoSingularCoboundary (X : Type u) [TopologicalSpace X] (i j : ℕ) :
    modTwoSingularCochain i X →ₗ[ℤ] modTwoSingularCochain j X where
  toFun phi := phi.comp ((integralSingularChains X).d j i).hom
  map_add' _ _ := by ext c; rfl
  map_smul' _ _ := by ext c; rfl

/-- The mod-two differential squares to zero because the original boundary does. -/
theorem modTwoSingularCoboundary_comp_eq_zero (i j k : ℕ)
    (phi : modTwoSingularCochain i X) :
    modTwoSingularCoboundary X j k (modTwoSingularCoboundary X i j phi) = 0 := by
  apply LinearMap.ext
  intro c
  change phi ((integralSingularChains X).d j i ((integralSingularChains X).d k j c)) = 0
  have h := congrArg (fun f => f c) ((integralSingularChains X).d_comp_d k j i)
  change (integralSingularChains X).d j i ((integralSingularChains X).d k j c) = 0 at h
  rw [h, map_zero]

/-- Reduce each value of the original integral cochain modulo two. -/
def reduceModTwoCochain (n : ℕ) (X : Type u) [TopologicalSpace X] :
    integralSingularCochain n X →ₗ[ℤ] modTwoSingularCochain n X where
  toFun phi := modTwoCoefficientReduction.comp phi
  map_add' _ _ := by ext c; exact map_add _ _ _
  map_smul' k phi := by
    apply LinearMap.ext
    intro c
    exact modTwoCoefficientReduction.map_smul k (phi c)

@[simp] theorem reduceModTwoCochain_apply (n : ℕ)
    (phi : integralSingularCochain n X) (c : (integralSingularChains X).X n) :
    reduceModTwoCochain n X phi c = modTwoCoefficientReduction (phi c) := rfl

/-- Coefficient reduction commutes with the original integral differential. -/
theorem reduceModTwoCochain_coboundary (i j : ℕ) (phi : integralSingularCochain i X) :
    reduceModTwoCochain j X (integralSingularCoboundary X i j phi) =
      modTwoSingularCoboundary X i j (reduceModTwoCochain i X phi) := rfl

/-- Freeness is supplied by the actual singular simplex basis. -/
theorem reduceModTwoCochain_surjective (n : ℕ) :
    Function.Surjective (reduceModTwoCochain n X) := by
  intro phi
  exact Module.projective_lifting_property modTwoCoefficientReduction phi
    modTwoCoefficientReduction_surjective

theorem two_zsmul_integralCochain_injective (n : ℕ) :
    Function.Injective (fun phi : integralSingularCochain n X => (2 : ℤ) • phi) := by
  intro phi psi h
  apply LinearMap.ext
  intro c
  exact two_zsmul_integralCoefficient_injective (congrArg (fun f => f c) h)

/-- The kernel of coefficient reduction consists of the actual even cochains. -/
theorem reduceModTwoCochain_eq_zero_iff (n : ℕ) (phi : integralSingularCochain n X) :
    reduceModTwoCochain n X phi = 0 ↔
      ∃ psi : integralSingularCochain n X, (2 : ℤ) • psi = phi := by
  constructor
  · intro h
    have hpoint (c : (integralSingularChains X).X n) :
        ∃ z : integralSingularCoefficients.{u}, (2 : ℤ) • z = phi c :=
      (modTwoCoefficientReduction_eq_zero_iff _).mp (LinearMap.congr_fun h c)
    choose f hf using hpoint
    let psi : integralSingularCochain n X :=
      { toFun := f
        map_add' := by
          intro a b
          apply two_zsmul_integralCoefficient_injective
          change (2 : ℤ) • f (a + b) = (2 : ℤ) • (f a + f b)
          rw [smul_add, hf, hf, hf, map_add]
        map_smul' := by
          intro k a
          apply two_zsmul_integralCoefficient_injective
          dsimp only
          simp only [RingHom.id_apply, smul_comm (2 : ℤ) k, hf]
          exact phi.map_smul k a }
    exact ⟨psi, LinearMap.ext hf⟩
  · rintro ⟨psi, rfl⟩
    apply LinearMap.ext
    intro c
    exact (modTwoCoefficientReduction_eq_zero_iff _).mpr ⟨psi c, rfl⟩

/-- The original integral coboundary squares to zero, with explicit degrees. -/
theorem integralSingularCoboundary_comp_eq_zero (i j k : ℕ)
    (phi : integralSingularCochain i X) :
    integralSingularCoboundary X j k (integralSingularCoboundary X i j phi) = 0 := by
  have h := congrArg (fun f => f phi) ((integralSingularCochains X).d_comp_d i j k)
  exact h

/-- Actual third cohomology vanishing means actual third cocycles are exact. -/
theorem integralCocycleThree_exact_of_subsingleton
    (h3 : Subsingleton (integralSingularCohomology 3 X))
    (phi : integralSingularCochain 3 X)
    (hphi : integralSingularCoboundary X 3 4 phi = 0) :
    ∃ psi : integralSingularCochain 2 X, integralSingularCoboundary X 2 3 psi = phi := by
  have hvan : Subsingleton (integralSingularCohomology 3 X) ↔
      ∀ a : integralSingularCochain 3 X, integralSingularCoboundary X 3 4 a = 0 →
        ∃ b : integralSingularCochain 2 X, integralSingularCoboundary X 2 3 b = a := by
    rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ 2 3 4 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    rfl
  exact hvan.mp h3 phi hphi

/-- Every actual mod-two singular two-cocycle has a closed integral lift when
the actual third integral cohomology vanishes. -/
theorem exists_integralTwoCocycle_lift
    (h3 : Subsingleton (integralSingularCohomology 3 X))
    (phi : modTwoSingularCochain 2 X)
    (hphi : modTwoSingularCoboundary X 2 3 phi = 0) :
    ∃ psi : integralSingularCochain 2 X,
      integralSingularCoboundary X 2 3 psi = 0 ∧ reduceModTwoCochain 2 X psi = phi := by
  obtain ⟨alpha, halpha⟩ := reduceModTwoCochain_surjective (X := X) 2 phi
  have heven : reduceModTwoCochain 3 X (integralSingularCoboundary X 2 3 alpha) = 0 := by
    rw [reduceModTwoCochain_coboundary, halpha, hphi]
  obtain ⟨beta, hbeta⟩ := (reduceModTwoCochain_eq_zero_iff _ _).mp heven
  have hclosed : integralSingularCoboundary X 3 4 beta = 0 := by
    apply two_zsmul_integralCochain_injective 4
    have h := congrArg (integralSingularCoboundary X 3 4) hbeta
    simpa only [map_zsmul, integralSingularCoboundary_comp_eq_zero, smul_zero] using h
  obtain ⟨gamma, hgamma⟩ := integralCocycleThree_exact_of_subsingleton h3 beta hclosed
  refine ⟨alpha - (2 : ℤ) • gamma, ?_, ?_⟩
  · rw [map_sub, map_zsmul, hgamma, ← hbeta, sub_self]
  · have hred : reduceModTwoCochain 2 X ((2 : ℤ) • gamma) = 0 :=
      (reduceModTwoCochain_eq_zero_iff _ _).mpr ⟨gamma, rfl⟩
    rw [map_sub, halpha, hred, sub_zero]

end IndexTheory.Index
