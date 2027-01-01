/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes

/-!
# The exact two-term geometric residual

The actual finite cutoff residual is a principal h^N Gaussian and one annular
h^-1 Gaussian with a smooth polynomial amplitude. Natural subtraction never
appears in an exponent, and the index-zero reciprocal term is retained.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact actual residual has two Gaussian terms, with all polynomial gap
factors inside the single annular amplitude. The potential and all geometric
derivatives retain their original meaning. -/
theorem normalParametrix_residual_two_terms
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    (V : Set (ℝ × M)) (ρ : ℝ) (N : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (M × M) => (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (heik : ∀ q ∈ D, (g q.1).inner q.2.2
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) =
        4 * (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
    (heq0 : ∀ q ∈ D, coefficientTransportOperator g 0 (ψ 0) q = 0)
    (heq : ∀ j < N, ∀ q ∈ D, coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
      -coefficientHeatOperator g Q (ψ j) q)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    {s : ℝ} {q : ℝ × (M × M)} (hs : s < q.1) (hqV : (q.1, q.2.1) ∈ V) :
    coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s) q =
      gaussianPhase (Module.finrank ℝ E) (q.1 - s)
        ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
        ((q.1 - s) ^ N * (normalCutoff g D ρ q * coefficientHeatOperator g Q (ψ N) q) +
          (q.1 - s)⁻¹ * normalAnnularAmplitude g ψ D ρ N s q) := by
  rw [normalParametrix_residual_expansion g Q ψ hD V ρ N hS hψ heik heq0 heq hzero hs hqV]
  have hh : q.1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs)
  have hsum : (∑ j ∈ Finset.range (N + 1),
      ((q.1 - s) ^ j * coefficientHeatCommutator g (normalCutoff g D ρ) (ψ j) q +
        (q.1 - s) ^ j / (q.1 - s) *
          coefficientPhaseCommutator g (normalCutoff g D ρ) (ψ j) q)) =
      (q.1 - s)⁻¹ * normalAnnularAmplitude g ψ D ρ N s q := by
    rw [normalAnnularAmplitude, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    field_simp
  rw [hsum]
  ring

end HeatParametrix
