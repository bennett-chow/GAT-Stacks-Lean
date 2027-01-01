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

end DifferentialGeometry.PDE.RicciFlow
end
