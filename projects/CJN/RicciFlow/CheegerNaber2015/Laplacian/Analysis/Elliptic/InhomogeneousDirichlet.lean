/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.L2Dirichlet

/-! Scalar forcing with arbitrary Sobolev Dirichlet data. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

/-- Arbitrary H1 boundary data and L2 scalar forcing have an actual weak
Dirichlet solution on every bounded open Euclidean domain. All H01 tests
and all representatives of the canonical weak gradients are allowed. -/
theorem exists_dirichlet_solution_of_memLp_forcing {Ω : Set E}
    (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω) {u₀ f : E → ℝ}
    (hu₀ : MemW1p 2 u₀ Ω) (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ u : E → ℝ, MemW1p 2 u Ω ∧
      MemH01 (fun x => u x - u₀ x) Ω ∧
      ∀ (hu : MemW1pWitness 2 u Ω) (v : E → ℝ), MemH01 v Ω →
        ∀ hv : MemW1pWitness 2 v Ω,
          bilinFormOfCoeff A hu hv = ∫ x in Ω, f x * v x := by
  obtain ⟨_, _, hsolve⟩ := exists_uniform_l2_dirichlet_bound hd hΩ hΩbdd
  obtain ⟨w, hw, _⟩ := hsolve A f hf
  obtain ⟨z, hz, hztrace⟩ := aHarmonic_replacement_exists hd hΩ hΩbdd A hu₀
  let hww := MemW1p.someWitness (MemW01p.memW1p hw.1)
  let hzw := MemW1p.someWitness hz.1
  refine ⟨fun x => w x + z x, (hww.add hzw).memW1p, ?_, ?_⟩
  · have hh := MemW01p.add hw.1 hztrace
    convert hh using 1
    ext x
    ring
  · intro hu v hv0 hv
    rw [bilinFormOfCoeff_eq_left hΩ A hu (hww.add hzw) hv,
      bilinFormOfCoeff_add_left A hww hzw hv, hw.2 hww v hv0 hv, hz.2 hzw v hv0 hv,
      add_zero]
end DeGiorgi
