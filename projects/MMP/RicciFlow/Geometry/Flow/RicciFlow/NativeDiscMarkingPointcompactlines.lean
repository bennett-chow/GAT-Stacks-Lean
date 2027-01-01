/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreduction

/-! # Only compactness and linear tests on integral varieties -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Only the original integral carriers and degree-one tests, with no choice of equations. -/
def nativeDiscPointCompactLines
    (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)) : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ) (n : ℕ)
    (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j], j ≫ baseℂ n = s →
    letI := τ s
    CompactSpace (ptsℂ s) ∧ nativeDiscPointLines n j (fun y : ptsℂ s => y.val)

/-- The exact output consumed by the chart and marking proofs. -/
def nativeDiscPointSeparatedLines
    (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)) : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ) (n : ℕ)
    (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j], j ≫ baseℂ n = s →
    letI := τ s
    T2Space (ptsℂ s) ∧ CompactSpace (ptsℂ s) ∧ nativeDiscPointLines n j (fun y : ptsℂ s => y.val)

/-- Compatibility with the prior locus premise, separation and the exact remaining
fiber requirement, all with the same topology on each space of complex points. -/
def nativeDiscPointCompactReductionContract : Prop :=
  ∀ τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s),
    (∀ L, nativeDiscPointLocusInput τ L → nativeDiscPointCompactLines τ) ∧
    (nativeDiscPointCompactLines τ → nativeDiscPointSeparatedLines τ ∧
      (nativeDiscPointFiberInput τ ↔ nativeDiscPointExceptionalInput τ))

open private lift_transition lift_closed lift_common from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlift
open private compact_target_test point_onto from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreduction

/-- On the integral carriers the diagonal and the graph are closed by the same
regular evaluation argument. The exceptional condition gives the remaining fibers. -/
theorem native_disc_point_compact_reduction : nativeDiscPointCompactReductionContract := by
  intro τ
  constructor
  · intro L h M _ s n j _ hj
    let := τ s
    exact (native_disc_marking_pointlocusinput τ L h s n j hj).2
  intro hl
  have hv {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ) (n : ℕ)
      (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j] (hj : j ≫ baseℂ n = s) :
      letI := τ s
      nativeDiscLocalValues (fun x : ptsℂ s => x.val (IsLocalRing.closedPoint ℂ))
        (fun x => nativeDiscPointEvaluation x.val) := by
    let := τ s
    have hx (x : ptsℂ s) : x.val ≫ j ≫ baseℂ n = 𝟙 _ := by rw [hj]; exact x.property
    exact native_disc_marking_pointreduction.{0}.1 n j _ hx
      (native_disc_marking_pointlines n j _ hx (hl s n j hj).2)
  constructor
  · intro M _ s n j _ hj
    let := τ s
    refine ⟨t2_iff_isClosed_diagonal.mpr ?_, hl s n j hj⟩
    have c := native_disc_marking_pointgrading n
    have := c.2.2.2.2.1
    have : IsProper s := by rw [← hj]; infer_instance
    have hd := lift_closed s (lift_common (gradeℂ n) j _ c.1 c.2.1)
      (fun x : ptsℂ s => x.val) (fun x : ptsℂ s => x.val)
      (fun x => x.property) (fun x => x.property) (hv s n j hj) (hv s n j hj)
    have he : Set.diagonal (ptsℂ s) = {z : ptsℂ s × ptsℂ s | z.1.val = z.2.val} :=
      Set.ext fun _ => Subtype.ext_iff
    rw [he]
    exact hd
  constructor
  · intro hf M X _ _ sM sX p h hm hx hk hb hn F x _
    exact ((hf sM sX p h hm hx).2 hk hb hn x).isPreconnected
  intro he M X _ _ sM sX p h hm hx
  subst sM
  let := τ (p ≫ sX)
  let := τ sX
  obtain ⟨r, j, hj, hs⟩ := hm
  obtain ⟨d, i, hi, ht⟩ := hx
  have := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper sX := by rw [← ht]; infer_instance
  have hp := ((native_disc_marking_pointgrading r).2.2.2.2.2 j p sX hs).2.1
  constructor
  · have := (hl sX d i ht).1
    exact compact_target_test sX d i _
      (lift_transition p _ (hv (p ≫ sX) r j hs)) (hv sX d i ht)
  · intro hk hb hn x
    refine ⟨point_onto sX p hb x, ?_⟩
    let F := fun y : ptsℂ (p ≫ sX) => (⟨y.val ≫ p, by
      rw [Category.assoc, y.property]⟩ : ptsℂ sX)
    by_cases hnt : (F ⁻¹' {x}).Nontrivial
    · exact he (p ≫ sX) sX p rfl ⟨r, j, hj, hs⟩ ⟨d, i, hi, ht⟩ hk hb hn x hnt
    · exact (Set.not_nontrivial_iff.mp hnt).isPreconnected

end DifferentialGeometry.PDE.RicciFlow
end
