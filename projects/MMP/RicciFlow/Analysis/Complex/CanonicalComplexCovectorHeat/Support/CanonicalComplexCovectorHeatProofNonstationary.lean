/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofAnalysis
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatConsumerStatement

/-! Positive physical core energy forces a nonzero generator vector and a genuinely
nonstationary heat orbit. The model-specific hypotheses are proved upstream on actual cores. -/
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof

/-- Positive form energy and the actual injective mass map force both datum and operator
value to be nonzero. No positive-energy premise is introduced into the global heat theorem. -/
theorem positive_energy_operator_nonzero
    {X : Type*} {Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (M : Z →L[ℝ] X) (e : Z →L[ℝ] Z →L[ℝ] ℝ) (hM : Function.Injective M)
    (A : X →ₗ.[ℝ] X)
    (hweak : ∀ x h, (x, h) ∈ A.graph ↔
      ∃ u : Z, M u = x ∧ ∀ v, e u v = ⟪h, M v⟫_ℝ)
    (u : Z) (h : X) (hgraph : (M u, h) ∈ A.graph) (hpos : 0 < e u u) :
    M u ≠ 0 ∧ h ≠ 0 := by
  have hu : u ≠ 0 := by
    intro hz
    subst u
    have he : e 0 0 = 0 := by rw [e.map_zero]; rfl
    exact (ne_of_gt hpos) he
  have hx : M u ≠ 0 := by
    intro hz
    apply hu
    apply hM
    exact hz.trans M.map_zero.symm
  obtain ⟨v, hv, he⟩ := (hweak (M u) h).mp hgraph
  have hvu : v = u := hM hv
  subst v
  refine ⟨hx, ?_⟩
  intro hz
  have hh := he u
  rw [hz, inner_zero_left] at hh
  exact (ne_of_gt hpos) hh

/-- The normalization isometry proves injectivity of the actual unnormalized map. -/
theorem unnormalized_injective
    {X : Type*} {Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X ≃ₗᵢ[ℝ] Y) (F : X →L[ℝ] Y)
    (hF : ∀ x, T x = ((Real.sqrt 2)⁻¹ : ℝ) • F x) : Function.Injective F := by
  intro x y hxy
  apply T.injective
  rw [hF, hF, hxy]

/-- Multiplication by the actual dC coefficient has squared Hermitian modulus one quarter. -/
theorem dc_energy_coefficient (z : ℂ) :
    star (-(Complex.I / 2)) * (-(Complex.I / 2) * z) = (1 / 4 : ℂ) * z := by
  simp only [star_neg, star_div₀, Complex.star_def, map_ofNat,
    Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The exact right generator makes every sufficiently small positive-time orbit
both nonzero and different from its initial datum. -/
theorem graph_nonstationary
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (S : ℝ → X → X)
    (hgen : ∀ x h, HasDerivWithinAt (fun t : ℝ => S t x) (-h) (Ici 0) 0 ↔
      (x, h) ∈ A.graph)
    (x h : X) (hx : x ≠ 0) (hh : h ≠ 0) (hgraph : (x, h) ∈ A.graph) :
    CanonicalComplexCovectorHeatOriginal.NonstationaryNearZero S x := by
  refine ⟨hx, ?_⟩
  exact near_zero_nonstationary (fun t => S t x) x (-h) (neg_ne_zero.mpr hh)
    ((hgen x h).mpr hgraph)
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
