/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import AffinePointMorphismContinuity
import Mathlib.AlgebraicGeometry.Cover.Open

/-!
# Literal scheme points, affine-open lifts and finite final topology

SOURCE only. Analytic openness of arbitrary chart images is NOT an input or
a proved output here. Its exact algebraic overlap comparison remains separate.
-/

noncomputable section
open CategoryTheory Topology MvPolynomial
namespace AlgebraicGeometry.AffineComplexCoordinates

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The literal accepted over-base carrier of an arbitrary original scheme. -/
abbrev OverPoint {X : Scheme} (fX : X ⟶ S) := {a : S ⟶ X // a ≫ fX = 𝟙 S}

/-- Derive the complex scalar action of an actual affine-cover ring from the actual base map. -/
def coverScalarMap {X : Scheme} (fX : X ⟶ S) (𝒰 : X.AffineOpenCover) (i : 𝒰.I₀) :
    ℂ →+* 𝒰.X i :=
  Spec.homEquivRingHom (𝒰.f i ≫ fX)

/-- The induced algebra's structural map is exactly the original cover/base composite. -/
theorem coverScalarMap_spec {X : Scheme} (fX : X ⟶ S)
    (𝒰 : X.AffineOpenCover) (i : 𝒰.I₀) :
    letI := (coverScalarMap fX 𝒰 i).toAlgebra
    Spec.algebraMap ℂ (𝒰.X i) = 𝒰.f i ≫ fX := by
  exact Spec.homEquivRingHom.symm_apply_apply (𝒰.f i ≫ fX)

section OpenLift

variable {X : Scheme} (fX : X ⟶ S) {A : Type} [CommRing A] [Algebra ℂ A]
  (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ fX = Spec.algebraMap ℂ A)

omit [IsOpenImmersion j] in
/-- Actual postcomposition into the original scheme carrier. -/
def coverPointMap : Point A → OverPoint fX :=
  complexPointMap (Spec.algebraMap ℂ A) fX j hj

omit [Algebra ℂ A] [IsOpenImmersion j] in
/-- The one-point complex source turns actual point membership into the range condition. -/
theorem rangeCondition (a : OverPoint fX)
    (ha : a.1 (IsLocalRing.closedPoint ℂ) ∈ Set.range j) : Set.range a.1 ⊆ Set.range j := by
  rintro _ ⟨t, rfl⟩
  have ht : t = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  simpa only [ht] using ha

/-- The actual open-immersion universal property lifts the same original scheme point. -/
def liftIntoChart (a : OverPoint fX)
    (ha : a.1 (IsLocalRing.closedPoint ℂ) ∈ Set.range j) : Point A := by
  let H := rangeCondition fX j a ha
  refine ⟨IsOpenImmersion.lift j a.1 H, ?_⟩
  rw [← hj, ← Category.assoc, IsOpenImmersion.lift_fac]
  exact a.2

/-- The lifted actual point postcomposes to the identical original point. -/
theorem liftIntoChart_fac (a : OverPoint fX)
    (ha : a.1 (IsLocalRing.closedPoint ℂ) ∈ Set.range j) :
    coverPointMap fX j hj (liftIntoChart fX j hj a ha) = a := by
  apply Subtype.ext
  exact IsOpenImmersion.lift_fac j a.1 (rangeCondition fX j a ha)

/-- An actual open immersion is injective on these actual scheme morphisms. -/
theorem coverPointMap_injective : Function.Injective (coverPointMap fX j hj) := by
  intro a b h
  apply Subtype.ext
  apply (cancel_mono j).mp
  exact congrArg Subtype.val h

/-- Exact image membership on the original carrier, before analytic openness is considered. -/
theorem coverPointMap_range :
    Set.range (coverPointMap fX j hj) =
      {a | a.1 (IsLocalRing.closedPoint ℂ) ∈ Set.range j} := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1 (IsLocalRing.closedPoint ℂ), rfl⟩
  · intro ha
    exact ⟨liftIntoChart fX j hj a ha, liftIntoChart_fac fX j hj a ha⟩

end OpenLift

section FiniteFamily

variable {X : Scheme} (fX : X ⟶ S) {N : ℕ} (A : Fin N → Type)
  [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]
  (hj : ∀ i, j i ≫ fX = Spec.algebraMap ℂ (A i))
  (n r : Fin N → ℕ)
  (P : ∀ i, Algebra.Presentation ℂ (A i) (Fin (n i)) (Fin (r i)))

omit [∀ i, IsOpenImmersion (j i)] in
/-- The finite disjoint union maps literally into the original carrier. -/
def familyPointMap : (Σ i, Point (A i)) → OverPoint fX :=
  fun a => coverPointMap fX (j a.1) (hj a.1) a.2

omit [∀ i, IsOpenImmersion (j i)] in
/-- Construct a topology on the original carrier, rather than postulating one as chart data. -/
abbrev familyFinalTopology : TopologicalSpace (OverPoint fX) :=
  let _ : ∀ i, TopologicalSpace (Point (A i)) := fun i => affineTopology (P i)
  TopologicalSpace.coinduced (familyPointMap fX A j hj) inferInstance

omit [∀ i, IsOpenImmersion (j i)] in
/-- The exact final-topology open-set condition is a theorem of its definition. -/
theorem family_isOpen_iff (V : Set (OverPoint fX)) :
    IsOpen[familyFinalTopology fX A j hj n r P] V ↔
      ∀ i, IsOpen[affineTopology (P i)] (coverPointMap fX (j i) (hj i) ⁻¹' V) := by
  let _ : ∀ i, TopologicalSpace (Point (A i)) := fun i => affineTopology (P i)
  change IsOpen[TopologicalSpace.coinduced (familyPointMap fX A j hj) inferInstance] V ↔ _
  simp only [isOpen_coinduced, isOpen_sigma_iff]
  rfl

omit [∀ i, IsOpenImmersion (j i)] in
/-- Each actual chart-point map is continuous by the constructed final topology. -/
theorem family_chart_continuous (i : Fin N) :
    @Continuous (Point (A i)) (OverPoint fX) (affineTopology (P i))
      (familyFinalTopology fX A j hj n r P) (coverPointMap fX (j i) (hj i)) := by
  let _ : ∀ i, TopologicalSpace (Point (A i)) := fun i => affineTopology (P i)
  let _ := familyFinalTopology fX A j hj n r P
  have h : @Continuous (Σ k, Point (A k)) (OverPoint fX) inferInstance
      (familyFinalTopology fX A j hj n r P) (familyPointMap fX A j hj) :=
    continuous_coinduced_rng
  exact h.comp (continuous_sigmaMk (σ := fun k : Fin N => Point (A k)) (i := i))

/-- An actual algebraic cover covers the literal over-C points using the produced lifts. -/
theorem family_covers_points
    (hc : ∀ x : X, ∃ i, x ∈ Set.range (j i)) (a : OverPoint fX) :
    ∃ i, ∃ b : Point (A i), coverPointMap fX (j i) (hj i) b = a := by
  obtain ⟨i, hi⟩ := hc (a.1 (IsLocalRing.closedPoint ℂ))
  exact ⟨i, liftIntoChart fX (j i) (hj i) a hi,
    liftIntoChart_fac fX (j i) (hj i) a hi⟩

end FiniteFamily
end AlgebraicGeometry.AffineComplexCoordinates
end
