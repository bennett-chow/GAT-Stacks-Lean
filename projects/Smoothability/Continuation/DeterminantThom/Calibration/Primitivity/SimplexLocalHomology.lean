import Continuation.DeterminantThom.Calibration.Primitivity.BallCoordinates
import Continuation.DeterminantThom.Calibration.Primitivity.OpenCell
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


noncomputable section

namespace DifferentialGeometry.Topology

universe u

open Set
open Convexity.StdSimplex (coordinateSet)
open scoped BigOperators

def simplexCoordinateInclusion (n : ℕ) :
    C(coordinateSet ℝ (Fin (n + 1)), Fin n → ℝ) :=
  ⟨fun p i => p.val i.succ, by
      exact continuous_pi (fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩

theorem simplexCoordinateInclusion_injective (n : ℕ) :
    Function.Injective (simplexCoordinateInclusion n) := by
  intro p q h
  apply (Simplex.stdSimplexCoordinateHomeomorph n).injective
  exact Subtype.ext h

private theorem simplexCoordinateInclusion_mem_interior_iff (n : ℕ)
    (p : coordinateSet ℝ (Fin (n + 1))) :
    simplexCoordinateInclusion n p ∈ interior (Simplex.coordinateSimplex n) ↔
      p ∈ Simplex.openCell (Fin (n + 1)) := by
  rw [Simplex.interior_coordinateSimplex]
  change ((∀ i : Fin n, 0 < p.val i.succ) ∧ ∑ i : Fin n, p.val i.succ < 1) ↔
    ∀ i, 0 < p.val i
  have hs := p.property.2
  rw [Fin.sum_univ_succ] at hs
  constructor
  · rintro ⟨hp, hsum⟩ i
    exact Fin.cases (by linarith) hp i
  · intro hp
    exact ⟨fun i => hp i.succ, by linarith [hp 0]⟩

private def simplexOpenCellCoordinateHomeomorph (n : ℕ) :
    Simplex.openCell (Fin (n + 1)) ≃ₜ interior (Simplex.coordinateSimplex n) where
  toFun p := ⟨simplexCoordinateInclusion n p,
    (simplexCoordinateInclusion_mem_interior_iff n p).mpr p.property⟩
  invFun x := ⟨(Simplex.stdSimplexCoordinateHomeomorph n).symm
      ⟨x.val, interior_subset x.property⟩,
    (simplexCoordinateInclusion_mem_interior_iff n _).mp x.property⟩
  left_inv p := by
    apply Subtype.ext
    exact (Simplex.stdSimplexCoordinateHomeomorph n).symm_apply_apply p.val
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (Simplex.stdSimplexCoordinateHomeomorph n).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)

theorem simplexCoordinateInclusion_mapsTo_pointComplement (n : ℕ)
    (p : coordinateSet ℝ (Fin (n + 1))) :
    MapsTo (simplexCoordinateInclusion n) ({p}ᶜ : Set (coordinateSet ℝ (Fin (n + 1))))
      ({simplexCoordinateInclusion n p}ᶜ : Set (Fin n → ℝ)) :=
  fun _ hp => (simplexCoordinateInclusion_injective n).ne hp

theorem integralRelativeHomologyMap_simplexCoordinateInclusion_bijective
    (n k : ℕ) (p : coordinateSet ℝ (Fin (n + 1)))
    (hp : p ∈ Simplex.openCell (Fin (n + 1))) :
    Function.Bijective (integralRelativeHomologyMap k (simplexCoordinateInclusion n)
      (simplexCoordinateInclusion_mapsTo_pointComplement n p)) := by
  let f := simplexCoordinateInclusion n
  let e := simplexOpenCellCoordinateHomeomorph n
  have hUV : MapsTo f (Simplex.openCell (Fin (n + 1)))
      (interior (Simplex.coordinateSimplex n)) :=
    fun p hp => (simplexCoordinateInclusion_mem_interior_iff n p).mpr hp
  let Jx := integralLocalHomologyNeighborhoodIso k p (Simplex.openCell (Fin (n + 1)))
    Simplex.isOpen_openCell hp
  let Jy := integralLocalHomologyNeighborhoodIso k (f p)
    (interior (Simplex.coordinateSimplex n)) isOpen_interior (hUV hp)
  let L := integralLocalHomologyHomeomorphIso k e
    (⟨p, hp⟩ : Simplex.openCell (Fin (n + 1)))
  have h := integralLocalHomologyNeighborhoodIso_map k f p
    (simplexCoordinateInclusion_mapsTo_pointComplement n p)
    (Simplex.openCell (Fin (n + 1))) (interior (Simplex.coordinateSimplex n))
    Simplex.isOpen_openCell isOpen_interior hUV hp
  change (integralRelativeHomologyMap k f _).comp Jx.hom.hom =
    Jy.hom.hom.comp L.hom.hom at h
  have hcomp : Function.Bijective ((integralRelativeHomologyMap k f
      (simplexCoordinateInclusion_mapsTo_pointComplement n p)).comp Jx.hom.hom) := by
    rw [h]
    exact Jy.toLinearEquiv.bijective.comp L.toLinearEquiv.bijective
  exact (Function.Bijective.of_comp_iff _ Jx.toLinearEquiv.bijective).mp hcomp

end DifferentialGeometry.Topology
