/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrix
import RicciFlow.Analysis.Heat.Evolving.CoefficientProduct
import RicciFlow.Analysis.Heat.Parametrix.FiniteResidual

/-!
# Exact residual of the actual normal Gaussian sum

This adapter uses the actual squared-distance phase and the actual intrinsic
transport and heat operators. The geometric coefficient producer supplies the
transport equations. Here finite cancellation is derived from those equations;
it is not assumed as a residual law.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual finite Gaussian sum has only its terminal coefficient residual.
All transport and eikonal inputs refer to actual geometric differential
operators. The coefficient order zero is included. -/
theorem normalGaussianSum_residual_of_transport
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (N : ℕ) {s : ℝ} {q : ℝ × (M × M)} (hs : s < q.1)
    (hS : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (M × M) => (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) q)
    (hψ : ∀ j ≤ N, ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) q)
    (heik : (g q.1).inner q.2.2
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) =
        4 * (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
    (hzero : coefficientTransportOperator g 0 (ψ 0) q = 0)
    (hstep : ∀ j < N, coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
      -coefficientHeatOperator g Q (ψ j) q) :
    coefficientHeatOperator g Q (normalGaussianSum g ψ N s) q =
      gaussianPhase (Module.finrank ℝ E) (q.1 - s)
        ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
        (q.1 - s) ^ N * coefficientHeatOperator g Q (ψ N) q := by
  have hi : ContMDiffAt I (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun x => (q.1, q.2.1, x)) q.2.2 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
  have ht : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun r => (r, q.2.1, q.2.2)) q.1 := contMDiffAt_id.prodMk contMDiffAt_const
  have hSt := (hS.comp q.1 ht).contDiffAt.differentiableAt (by simp)
  have hψt (j : ℕ) (hj : j ≤ N) :=
    ((hψ j hj).comp q.1 ht).contDiffAt.differentiableAt (by simp)
  have h := gaussianPhase_sum_range_residual (LeviCivita (g q.1)) (g q.1)
    (Module.finrank ℝ E) s (Q q.1 q.2.2) N
    (S := fun r x => (riemannianEDistOf (g r) q.2.1 x).toReal ^ 2)
    (ψ := fun j r x => ψ j (r, q.2.1, x)) (t := q.1) (x := q.2.2)
    hs ((hS.comp q.2.2 hi).of_le (by simp))
    (fun j hj => ((hψ j hj).comp q.2.2 hi).of_le (by simp)) hSt.hasDerivAt
    (fun j hj => (hψt j hj).hasDerivAt) heik ?_ ?_
  · simpa only [coefficientHeatOperator, normalGaussianSum, Function.comp_def] using h
  · simpa only [coefficientTransportOperator, normalRadialDerivative,
      geometricTransportCoefficient, Nat.cast_zero, add_zero, one_div, div_eq_mul_inv,
      mul_comm, one_mul, Function.comp_def] using hzero
  · intro j hj
    simpa only [coefficientTransportOperator, normalRadialDerivative,
      geometricTransportCoefficient, coefficientHeatOperator, one_div, div_eq_mul_inv,
      mul_comm, one_mul, Function.comp_def] using hstep j hj

/-- Exact global cutoff residual, including exterior points. Interior transport
and the zero collar are the proper inputs; the exterior equation follows from
locality even though the uncut amplitude need not be smooth there. -/
theorem normalParametrix_residual_of_transport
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
      normalCutoff g D ρ q *
        (gaussianPhase (Module.finrank ℝ E) (q.1 - s)
          ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
          (q.1 - s) ^ N * coefficientHeatOperator g Q (ψ N) q) +
        coefficientHeatCommutator g (normalCutoff g D ρ) (normalGaussianSum g ψ N s) q := by
  by_cases hq : q ∈ D
  · have hSq := hS.contMDiffAt (hD.mem_nhds hq)
    have hψq (j : ℕ) (hj : j ≤ N) := (hψ j hj).contMDiffAt (hD.mem_nhds hq)
    have hχ := (contMDiffOn_normalCutoff_interior g hD ρ hS).contMDiffAt (hD.mem_nhds hq)
    have hH : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (normalGaussianSum g ψ N s) q :=
      (contMDiffAt_normalGaussianSum g ψ N hs hSq hψq).comp q
        (contMDiffAt_const.prodMk contMDiffAt_id)
    change coefficientHeatOperator g Q
      (fun z => normalCutoff g D ρ z * normalGaussianSum g ψ N s z) q = _
    rw [coefficientHeatOperator_mul g Q
      (hχ.of_le (by simp)) (hH.of_le (by simp)),
      normalGaussianSum_residual_of_transport g Q ψ N hs hSq hψq
        (heik q hq) (heq0 q hq) (fun j hj => heq j hj q hq)]
  · have hz := hzero q hqV hq
    rw [coefficientHeatOperator_eq_zero_of_eventually_zero g Q
      (normalParametrix_eventually_zero g ψ D ρ N s hz), hz.eq_of_nhds,
      coefficientHeatCommutator_eq_zero_of_eventually_const g (normalGaussianSum g ψ N s) hz]
    simp only [Pi.zero_apply, zero_mul, add_zero]

end HeatParametrix
