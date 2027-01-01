/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.InhomogeneousDirichlet
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.InhomogeneousSmoothRepresentative

/-! Actual Dirichlet solutions with smooth interior representatives and scalar forcing. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff
namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Smooth scalar forcing in L2 and genuine H1 boundary data produce a weak
Dirichlet solution with a smooth interior representative satisfying the actual
classical divergence equation. The boundary condition remains the canonical
H01 trace condition, not pointwise boundary attainment. -/
theorem exists_smooth_interior_dirichlet_solution_of_memLp
    {Ω : Set E} (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω) (B : SmoothEllipticBilinearForm d univ)
    (hAB : EqOn A.a B.a Ω) {u₀ f : E → ℝ}
    (hu₀ : MemW1p 2 u₀ Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hfs : ContDiffOn ℝ ∞ f Ω) :
    ∃ u v : E → ℝ, MemW1p 2 u Ω ∧ MemH01 (fun x => u x - u₀ x) Ω ∧
      (∀ (hu : MemW1pWitness 2 u Ω) (φ : E → ℝ), MemH01 φ Ω →
        ∀ hφ : MemW1pWitness 2 φ Ω,
          bilinFormOfCoeff A hu hφ = ∫ x in Ω, f x * φ x) ∧
      ContDiffOn ℝ ∞ v Ω ∧ u =ᵐ[volume.restrict Ω] v ∧
      HasWeakDiv (fun x => -f x) (fun x => matMulE (B.a x) (smoothGradField v x)) Ω ∧
      ∀ x ∈ Ω, (∑ i : Fin d, fderiv ℝ
        (fun y => (matMulE (B.a y) (smoothGradField v y)) i) x
          (EuclideanSpace.single i 1)) = -f x := by
  obtain ⟨u, hu, htrace, hweak⟩ := exists_dirichlet_solution_of_memLp_forcing
    hd hΩ hΩbdd A hu₀ hf
  obtain ⟨v, hvs, huv, hdiv, hclassical⟩ :=
    exists_smooth_representative_of_inhomogeneous_weak_equation hΩ hu.someWitness hf hfs
      (hweak hu.someWitness) B hAB
  exact ⟨u, v, hu, htrace, hweak, hvs, huv, hdiv, hclassical⟩
end DeGiorgi
