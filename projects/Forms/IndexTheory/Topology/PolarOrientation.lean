import IndexTheory.Topology.OrientedOrthogonalAnnulus
import DifferentialGeometry.Topology.Manifold.SpherePolarCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Positive radial-first Euclidean polar coordinates -/

noncomputable section
open Metric Manifold Set Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "IR" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- Positive-radius polar coordinates are locally invertible in radial-first order. -/
theorem radialSphereMap_isLocalDiffeomorphAt (z : ℝ × S3) (hz : 0 < z.1) :
    IsLocalDiffeomorphAt IR (𝓡 4) ∞ (fun p : ℝ × S3 => p.1 • (p.2 : E4)) z :=
  ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 3) ℝ S3 ∞).isLocalDiffeomorph z).comp
    (𝓡 4) E4 (isLocalDiffeomorphAt_sphere_smul (z.2, z.1) hz)

/-- The differential of the actual radial multiplication map. -/
theorem mfderiv_radialSphereMap (z : ℝ × S3) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    mfderiv IR (𝓡 4) (fun p : ℝ × S3 => p.1 • (p.2 : E4)) z v =
      z.1 • mvfderiv (I := 𝓡 3) (Subtype.val : S3 → E4) z.2 v.2 +
        v.1 • (z.2 : E4) := by
  have hg : MDifferentiableAt IR (𝓡 4) (fun p : ℝ × S3 => (p.2 : E4)) z :=
    ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd).mdifferentiableAt (by simp)
  have h := congrArg (fun D => D v) (mvfderiv_smul mdifferentiableAt_fst hg)
  change mfderiv IR (𝓡 4) (fun p : ℝ × S3 => p.1 • (p.2 : E4)) z v =
    z.1 • mvfderiv (I := IR) (fun p : ℝ × S3 => (p.2 : E4)) z v +
      (mvfderiv (I := IR) Prod.fst z v) • (z.2 : E4) at h
  rw [h]
  have h₁ : mvfderiv (I := IR) (fun p : ℝ × S3 => (p.2 : E4)) z v =
      mvfderiv (I := 𝓡 3) (Subtype.val : S3 → E4) z.2 v.2 := by
    change mfderiv IR (𝓡 4) ((Subtype.val : S3 → E4) ∘ Prod.snd) z v = _
    erw [mfderiv_comp_apply z ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
      mdifferentiableAt_snd, mfderiv_snd]
    rfl
  have h₂ : mvfderiv (I := IR) (Prod.fst : ℝ × S3 → ℝ) z v = v.1 := by
    change mfderiv IR 𝓘(ℝ, ℝ) Prod.fst z v = v.1
    rw [mfderiv_fst]
    rfl
  rw [h₁, h₂]

/-- Radial-first polar coordinates preserve the standard Euclidean orientation.
The angular orientation is the actual outward-normal-first sphere orientation. -/
theorem radialSphereMap_positive (z : ℝ × S3) (hz : 0 < z.1) :
    Orientation.map (Fin 4)
      ((radialSphereMap_isLocalDiffeomorphAt z hz).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (radialSphereOrientation.orientation z) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((sphereOrientation 3 (by decide)).orientation z.2).someBasis (by
    rw [Fintype.card_fin]
    exact (sphereOrientation 3 (by decide)).dimension_eq.symm)
  have hb : b.orientation = (sphereOrientation 3 (by decide)).orientation z.2 :=
    Orientation.someBasis_orientation _ _
  let a : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  let c : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    (a.prod b).reindex finSumFinEquiv
  let D : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] E4 :=
    ((radialSphereMap_isLocalDiffeomorphAt z hz).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  have hc : c.orientation = radialSphereOrientation.orientation z :=
    (productTangentBasis_orientation_eq (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)
      (x := z.1) (y := z.2) a b).symm.trans
      (productOrientation_characterization 𝓘(ℝ, ℝ) (𝓡 3) (by decide) (by decide) _ _
        z.1 z.2 a b rfl hb)
  have hvec : ∀ i : Fin 4, (c.map D) i =
      (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun _ : Fin 3 => z.1) i) •
        (Fin.cons (α := fun _ => E4) (z.2 : E4)
          (fun j => mvfderiv (I := 𝓡 3) (Subtype.val : S3 → E4) z.2 (b j)) i) := by
    intro i
    rw [Basis.map_apply]
    change mfderiv IR (𝓡 4) (fun p : ℝ × S3 => p.1 • (p.2 : E4)) z (c i) = _
    rw [mfderiv_radialSphereMap]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4 :=
      mvfderiv (I := 𝓡 3) (Subtype.val : S3 → E4) z.2
    change z.1 • L ((c i).2) + (c i).1 • (z.2 : E4) =
      Fin.cons (α := fun _ => ℝ) 1 (fun _ : Fin 3 => z.1) i •
        Fin.cons (α := fun _ => E4) (z.2 : E4) (fun j => L (b j)) i
    have hc0 : c 0 = (1, 0) := by
      change ((a.prod b).reindex finSumFinEquiv) (Fin.castAdd 3 (0 : Fin 1)) = _
      rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Basis.prod_apply]
      simp [a]
    have hcs (j : Fin 3) : c j.succ = (0, b j) := by
      rw [show j.succ = Fin.natAdd 1 j by ext; simp [Nat.add_comm]]
      change ((a.prod b).reindex finSumFinEquiv) (Fin.natAdd 1 j) = _
      rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd, Basis.prod_apply]
      rfl
    cases i using Fin.cases with
    | zero => simp only [hc0, Fin.cons_zero, map_zero, smul_zero, zero_add, one_smul]
    | succ j => simp only [hcs, Fin.cons_succ, zero_smul, add_zero]
  have hdet : e.det (c.map D) = z.1 ^ 3 * sphereOutwardDeterminant 3 z.2 b := by
    have heq : ⇑(c.map D) = fun i : Fin 4 =>
        (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun _ : Fin 3 => z.1) i) •
          (Fin.cons (α := fun _ => E4) (z.2 : E4)
            (fun j => mvfderiv (I := 𝓡 3) (Subtype.val : S3 → E4) z.2 (b j)) i) :=
      funext hvec
    rw [heq, AlternatingMap.map_smul_univ]
    have hprod : (∏ i : Fin 4, Fin.cons (α := fun _ => ℝ) (1 : ℝ) (fun _ : Fin 3 => z.1) i) = z.1 ^ 3 := by
      simp [Fin.prod_univ_succ, pow_succ]
    rw [hprod]
    rfl
  have hpositive : 0 < e.det (c.map D) := by
    rw [hdet]
    exact mul_pos (pow_pos hz 3) ((sphereOrientation_characterization 3 (by decide) z.2 b).mp hb)
  change Orientation.map (Fin 4) D _ = e.orientation
  rw [← hc, ← Basis.orientation_map]
  exact ((e.orientation_eq_iff_det_pos (c.map D)).mpr hpositive).symm

/-- The ordinary Euclidean inverse polar map is locally smooth away from zero. -/
theorem radialSphereInverse_isLocalDiffeomorphAt (v : S3) (x : E4) (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 4) IR ∞
      (fun y : E4 => (‖y‖, sphereDirection v y)) x :=
  ((spherePolarChart (n := 3) v).symm.isLocalDiffeomorphAt _ _ ∞ hx).comp
    IR (ℝ × S3) ((Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ, ℝ) S3 ℝ ∞).isLocalDiffeomorph
      ((spherePolarChart (n := 3) v).symm x))

/-- The inverse polar map carries Euclidean orientation to radial-first orientation. -/
theorem radialSphereInverse_positive (v : S3) (x : E4) (hx : x ≠ 0) :
    Orientation.map (Fin 4)
      ((radialSphereInverse_isLocalDiffeomorphAt v x hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
      radialSphereOrientation.orientation (‖x‖, sphereDirection v x) := by
  let z : ℝ × S3 := (‖x‖, sphereDirection v x)
  have hz : 0 < z.1 := norm_pos_iff.mpr hx
  let D : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] E4 :=
    ((radialSphereMap_isLocalDiffeomorphAt z hz).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  let A : E4 ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    ((radialSphereInverse_isLocalDiffeomorphAt v x hx).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  have heq : (fun q : ℝ × S3 => q.1 • (q.2 : E4)) ∘
      (fun y : E4 => (‖y‖, sphereDirection v y)) = id := by
    funext y
    by_cases hy : y = 0
    · subst y
      simp
    · exact norm_smul_sphereDirection v hy
  have hchain := mfderiv_comp x
    ((radialSphereMap_isLocalDiffeomorphAt z hz).mdifferentiableAt (by simp))
    ((radialSphereInverse_isLocalDiffeomorphAt v x hx).mdifferentiableAt (by simp))
  have hAD : A.trans D = LinearEquiv.refl ℝ E4 := by
    apply LinearEquiv.ext
    intro w
    change mfderiv IR (𝓡 4) (fun q : ℝ × S3 => q.1 • (q.2 : E4)) z
      (mfderiv (𝓡 4) IR (fun y : E4 => (‖y‖, sphereDirection v y)) x w) = w
    rw [heq, mfderiv_id] at hchain
    exact (congrArg (fun L => L w) hchain).symm
  apply (Orientation.map (Fin 4) D).injective
  change Orientation.map (Fin 4) D
    (Orientation.map (Fin 4) A (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) = _
  have hmap : Orientation.map (Fin 4) D
      (Orientation.map (Fin 4) A (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
    rw [← orientation_map_trans_fin, hAD, orientation_map_refl_apply]
  exact hmap.trans (radialSphereMap_positive z hz).symm

end IndexTheory
