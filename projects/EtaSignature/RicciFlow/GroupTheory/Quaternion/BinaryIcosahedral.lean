/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Quaternion.ScalarMap
import RicciFlow.Algebra.QuadraticAlgebra.Realization
import IndexTheory.Topology.SphericalCotangentDefect
import Mathlib.NumberTheory.Real.Irrational

/-! # A computable model of the actual binary icosahedral group

The coordinates are exactly one quarter of the pinned icosian data. Quaternion
operations are computed in the rational quadratic algebra. The faithful real
realization identifies this group with the existing actual icosahedral subgroup.
-/

open scoped Quaternion
open IndexTheory.SphericalCotangentDefect

namespace BinaryIcosahedral

local instance : DecidableEq ℍ[QuadraticAlgebra ℚ 5 0] :=
  (Quaternion.equivProd _).decidableEq

-- This array is exactly the pinned table, with efficient bounded lookup.
-- The following kernel proof prevents this cache from changing any coordinate.
private def coordinateData (i : Fin 120) : ℍ[ℤ√5] :=
  (#[
  ⟨⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩] : Array ℍ[ℤ√5])[i.val]'(by simp)

-- Comparing the 120 nested pinned vector entries requires deeper kernel reduction.
set_option maxRecDepth 8192 in
private theorem coordinateData_eq (i : Fin 120) : coordinateData i = icosianData i := by
  fin_cases i <;> rfl

private def quarter (z : ℤ√5) : QuadraticAlgebra ℚ 5 0 :=
  ⟨(z.re : ℚ) / 4, (z.im : ℚ) / 4⟩

/-- Exact quadratic coordinates of the existing 120 icosian points. -/
def coordinates (i : Fin 120) : ℍ[QuadraticAlgebra ℚ 5 0] :=
  let q := coordinateData i
  ⟨quarter q.re, quarter q.imI, quarter q.imJ, quarter q.imK⟩

private noncomputable def coefficientHom : QuadraticAlgebra ℚ 5 0 →+* ℝ :=
  QuadraticAlgebra.realSqrtHom 5 (by norm_num)

private theorem coefficientHom_injective : Function.Injective coefficientHom := by
  let : Fact (¬ IsSquare (5 : ℚ)) := ⟨by
    rw [← irrational_sqrt_ratCast_iff_of_nonneg (by norm_num)]
    simpa only [Rat.cast_ofNat, Nat.cast_ofNat] using
      (Nat.Prime.irrational_sqrt (show Nat.Prime 5 by decide))⟩
  exact QuadraticAlgebra.realSqrtHom_injective 5 _

/-- Realization agrees pointwise with Ayush's actual icosian enumeration. -/
theorem coordinates_real (i : Fin 120) :
    Quaternion.scalarMap (QuadraticAlgebra.realSqrtHom 5 (by norm_num)) (coordinates i) =
      icosianElt i := by
  ext <;> simp [Quaternion.scalarMap, coordinates, coordinateData_eq, quarter,
    QuadraticAlgebra.realSqrtHom_apply, icosianElt, icosianToReal, sqrtFiveToReal,
    Zsqrtd.lift] <;> ring

private theorem coordinates_unitary (i : Fin 120) :
    coordinates i ∈ unitary ℍ[QuadraticAlgebra ℚ 5 0] := by
  have h := (binaryIcosahedralEquiv i).val.property
  change star ((binaryIcosahedralEquiv i).val : ℍ) * _ = 1 ∧
    ((binaryIcosahedralEquiv i).val : ℍ) * star _ = 1 at h
  rw [binaryIcosahedralEquiv_coe] at h
  change star (coordinates i) * coordinates i = 1 ∧ coordinates i * star (coordinates i) = 1
  constructor <;> apply Quaternion.scalarMap_injective coefficientHom coefficientHom_injective
  · simpa only [map_mul, map_star, map_one, coefficientHom, coordinates_real] using h.1
  · simpa only [map_mul, map_star, map_one, coefficientHom, coordinates_real] using h.2

/-- A listed unit quaternion over the exact quadratic algebra. -/
def unit (i : Fin 120) : unitary ℍ[QuadraticAlgebra ℚ 5 0] :=
  ⟨coordinates i, coordinates_unitary i⟩

private theorem unit_real (i : Fin 120) :
    Quaternion.unitaryScalarMap coefficientHom (unit i) = (binaryIcosahedralEquiv i).val := by
  apply Subtype.ext
  exact (coordinates_real i).trans (binaryIcosahedralEquiv_coe i).symm

private theorem mul_closed (i j : Fin 120) : ∃ k, unit i * unit j = unit k := by
  let k := binaryIcosahedralEquiv.symm (binaryIcosahedralEquiv i * binaryIcosahedralEquiv j)
  refine ⟨k, ?_⟩
  apply Quaternion.unitaryScalarMap_injective coefficientHom coefficientHom_injective
  rw [map_mul, unit_real, unit_real, unit_real]
  simpa only [k, Subgroup.coe_mul] using congrArg Subtype.val
    (binaryIcosahedralEquiv.apply_symm_apply (binaryIcosahedralEquiv i *
      binaryIcosahedralEquiv j)).symm

private theorem inv_closed (i : Fin 120) : ∃ j, (unit i)⁻¹ = unit j := by
  let j := binaryIcosahedralEquiv.symm (binaryIcosahedralEquiv i)⁻¹
  refine ⟨j, ?_⟩
  apply Quaternion.unitaryScalarMap_injective coefficientHom coefficientHom_injective
  rw [map_inv, unit_real, unit_real]
  simpa only [j, Subgroup.coe_inv] using congrArg Subtype.val
    (binaryIcosahedralEquiv.apply_symm_apply (binaryIcosahedralEquiv i)⁻¹).symm

/-- The exact finite carrier, computed from the existing coordinate table. -/
def carrier : Finset (unitary ℍ[QuadraticAlgebra ℚ 5 0]) := Finset.univ.image unit

/-- The actual subgroup of exact unit quaternions on the listed 120 points. -/
def subgroup : Subgroup (unitary ℍ[QuadraticAlgebra ℚ 5 0]) where
  carrier := Set.range unit
  one_mem' := ⟨119, by decide +kernel⟩
  mul_mem' := by
    rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := mul_closed i j
    exact ⟨k, hk.symm⟩
  inv_mem' := by
    rintro a ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := inv_closed i
    exact ⟨j, hj.symm⟩

/-- The computable 120-element quaternion group. -/
abbrev Group := subgroup

instance instDecidableEq : DecidableEq Group := inferInstanceAs (DecidableEq subgroup)

instance instFintype : Fintype Group := Fintype.ofFinset carrier (by
  intro q
  change q ∈ Finset.univ.image unit ↔ ∃ i, unit i = q
  simp only [Finset.mem_image, Finset.mem_univ, true_and])

/-- The exact model has 120 distinct elements. -/
theorem card : Fintype.card Group = 120 := by decide +kernel

/-- Membership is exactly membership in the stated coordinate list. -/
theorem mem_subgroup_iff (q : unitary ℍ[QuadraticAlgebra ℚ 5 0]) :
    q ∈ subgroup ↔ ∃ i : Fin 120, (q : ℍ[QuadraticAlgebra ℚ 5 0]) = coordinates i := by
  change (∃ i, unit i = q) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi.symm⟩

/-- The actual real unit-quaternion representation. -/
noncomputable def representation : Group →* unitary ℍ :=
  (Quaternion.unitaryScalarMap coefficientHom).comp subgroup.subtype

/-- This realization of the computational group is faithful. -/
theorem representation_injective : Function.Injective representation :=
  (Quaternion.unitaryScalarMap_injective coefficientHom coefficientHom_injective).comp
    Subtype.val_injective

/-- Realization is the specified coordinatewise scalar extension. -/
theorem representation_coe (g : Group) :
    (representation g : ℍ) =
      Quaternion.scalarMap (QuadraticAlgebra.realSqrtHom 5 (by norm_num))
        (g.val : ℍ[QuadraticAlgebra ℚ 5 0]) := rfl

/-- The represented image is exactly the existing actual icosahedral subgroup. -/
theorem mem_range_representation_iff (u : unitary ℍ) :
    u ∈ Set.range representation ↔ u ∈ binaryIcosahedralGroup := by
  rw [mem_binaryIcosahedralGroup_iff]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := (mem_subgroup_iff g.val).mp g.property
    exact ⟨i, by rw [representation_coe, hi, coordinates_real]⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨unit i, ⟨i, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact (coordinates_real i).trans hi.symm

/-- Identification with the pinned actual binary icosahedral subgroup. -/
noncomputable def actualEquiv : Group ≃* binaryIcosahedralGroup :=
  MulEquiv.ofBijective
    (representation.codRestrict binaryIcosahedralGroup (fun g =>
      (mem_range_representation_iff _).mp ⟨g, rfl⟩))
    ⟨fun _ _ h => representation_injective (congrArg Subtype.val h), by
      intro g
      obtain ⟨a, ha⟩ := (mem_range_representation_iff g.val).mpr g.property
      exact ⟨a, Subtype.ext ha⟩⟩

/-- The equivalence commutes with the actual subgroup inclusion. -/
theorem actualEquiv_coe (g : Group) : (actualEquiv g).val = representation g := rfl

end BinaryIcosahedral
