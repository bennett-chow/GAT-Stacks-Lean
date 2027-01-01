/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.SmoothDirichlet
import DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroTrace.Composition

/-! The smooth representative itself retains the actual weak trace condition. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A smooth interior Dirichlet solution with the canonical H01 trace directly
on that smooth representative, and with all weak-test and classical identities. -/
theorem exists_smooth_dirichlet_trace
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω) (B : SmoothEllipticBilinearForm d univ)
    (hAB : EqOn A.a B.a Ω) {u₀ f : E → ℝ}
    (hu₀ : MemW1p 2 u₀ Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hfs : ContDiffOn ℝ ∞ f Ω) :
    ∃ v : E → ℝ, MemW1p 2 v Ω ∧ MemH01 (fun x => v x - u₀ x) Ω ∧
      (∀ (hv : MemW1pWitness 2 v Ω) (φ : E → ℝ), MemH01 φ Ω →
        ∀ hφ : MemW1pWitness 2 φ Ω,
          bilinFormOfCoeff A hv hφ = ∫ x in Ω, f x * φ x) ∧
      ContDiffOn ℝ ∞ v Ω ∧
      HasWeakDiv (fun x => -f x) (fun x => matMulE (B.a x) (smoothGradField v x)) Ω ∧
      ∀ x ∈ Ω, (∑ i : Fin d, fderiv ℝ
        (fun y => (matMulE (B.a y) (smoothGradField v y)) i) x
          (EuclideanSpace.single i 1)) = -f x := by
  obtain ⟨u, v, hu, ht, hw, hs, huv, hdiv, hclassical⟩ :=
    exists_smooth_interior_dirichlet_solution_of_memLp hd hΩ hΩbdd A B hAB hu₀ hf hfs
  have hv := (hu.someWitness.congr huv).memW1p
  have ht' := ht.congr (huv.sub (EventuallyEq.rfl (f := u₀)))
  refine ⟨v, hv, ht', ?_, hs, hdiv, hclassical⟩
  intro hv' φ hφ hφw
  exact hw (hv'.congr huv.symm) φ hφ hφw
end DeGiorgi
