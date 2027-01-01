/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionInvariants
public import Smoothability.LinearAlgebra.IntegralLattice.RealInertia
public import Smoothability.LinearAlgebra.BilinearForm.BaseChangeTower

/-! # Real extension and orientation reversal of the actual intersection signature -/

public section

noncomputable section

open IndexTheory.Donaldson DifferentialGeometry.Topology
open TauCeti.IntegralLattice
open scoped TensorProduct

namespace Smoothability

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- Direct real extension of actual singular cohomology is isometric to the real
extension of its rationalized intersection lattice. -/
def intersectionRealBaseChangeIsometry (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    ((intersectionForm u).baseChange ℝ).IsometryEquiv
      ((intersectionLattice u hu).form.baseChange ℝ) := by
  rw [intersectionLattice_form]
  exact LinearMap.BilinForm.baseChangeTowerIsometry (A := ℚ) (intersectionForm u)

/-- The actual real and rational extensions have the same two inertia indices. -/
theorem intersection_real_inertia_eq (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    _root_.sigPos ((intersectionForm u).baseChange ℝ).toQuadraticMap =
        (intersectionLattice u hu).sigPos ∧
      _root_.sigNeg ((intersectionForm u).baseChange ℝ).toQuadraticMap =
        (intersectionLattice u hu).sigNeg := by
  have he : ((intersectionForm u).baseChange ℝ).toQuadraticMap.Equivalent
      ((intersectionLattice u hu).form.baseChange ℝ).toQuadraticMap := by
    exact ⟨(intersectionRealBaseChangeIsometry u hu).toQuadraticMap⟩
  obtain ⟨hp, hn⟩ := (intersectionLattice u hu).real_inertia_eq
  exact ⟨he.sigPos_eq.trans hp, he.sigNeg_eq.trans hn⟩

/-- The integer signature is the ordinary real signature of the actual pairing. -/
theorem intersectionSignature_eq_real_inertia_difference
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    intersectionSignature u hu =
      (_root_.sigPos ((intersectionForm u).baseChange ℝ).toQuadraticMap : ℤ) -
        _root_.sigNeg ((intersectionForm u).baseChange ℝ).toQuadraticMap := by
  rw [(intersection_real_inertia_eq u hu).1, (intersection_real_inertia_eq u hu).2]
  rfl

/-- Reversing the actual fundamental class negates the ambient rational pairing. -/
theorem intersectionLattice_form_neg (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice (-u) (isFundamentalClass4_neg u hu)).form =
      -(intersectionLattice u hu).form := by
  rw [intersectionLattice_form, intersectionForm_neg, LinearMap.BilinForm.baseChange_neg,
    intersectionLattice_form]

/-- Orientation reversal exchanges the positive and negative inertia indices. -/
theorem intersection_inertia_neg (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    (intersectionLattice (-u) (isFundamentalClass4_neg u hu)).sigPos =
        (intersectionLattice u hu).sigNeg ∧
      (intersectionLattice (-u) (isFundamentalClass4_neg u hu)).sigNeg =
        (intersectionLattice u hu).sigPos := by
  simp only [TauCeti.IntegralLattice.sigPos, TauCeti.IntegralLattice.sigNeg]
  rw [intersectionLattice_form_neg u hu, LinearMap.BilinMap.toQuadraticMap_neg,
    _root_.sigPos_neg, _root_.sigNeg_neg]
  exact ⟨rfl, rfl⟩

/-- The orientation-reversed integer signature is its negative. -/
theorem intersectionSignature_neg (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    intersectionSignature (-u) (isFundamentalClass4_neg u hu) = -intersectionSignature u hu := by
  simp only [intersectionSignature, signatureNumber,
    (intersection_inertia_neg u hu).1, (intersection_inertia_neg u hu).2]
  ring

/-- The absolute signature, and hence the eleven-eighths inequality, is orientation independent. -/
theorem abs_intersectionSignature_neg (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) :
    |intersectionSignature (-u) (isFundamentalClass4_neg u hu)| = |intersectionSignature u hu| := by
  rw [intersectionSignature_neg, abs_neg]

end Smoothability
