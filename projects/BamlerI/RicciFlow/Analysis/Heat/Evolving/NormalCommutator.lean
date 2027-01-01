/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidual
import RicciFlow.Analysis.Heat.Parametrix.GaussianGradient

/-!
# Explicit Gaussian amplitudes of the normal cutoff commutator

The error is a finite sum of actual smooth amplitudes multiplied by the
Gaussian and powers of the gap. The `j = 0` term retains its reciprocal gap;
natural-number subtraction would erase this term incorrectly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The phase-gradient amplitude of the actual cutoff commutator. -/
def coefficientPhaseCommutator (g : ℝ → SmoothRiemannianMetric I M)
    (a f : ℝ × (M × M) → ℝ) (q : ℝ × (M × M)) : ℝ :=
  (1 / 2 : ℝ) * (g q.1).inner q.2.2
    (gradientFun (g q.1) (fun x => a (q.1, q.2.1, x)) q.2.2)
    (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) * f q

/-- Express the phase amplitude using the actual heat commutator. This identity
also transfers joint regularity without choosing coordinates for a gradient. -/
theorem coefficientPhaseCommutator_eq
    (g : ℝ → SmoothRiemannianMetric I M) (a f : ℝ × (M × M) → ℝ)
    (q : ℝ × (M × M)) :
    coefficientPhaseCommutator g a f q =
      (1 / 4 : ℝ) *
        ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 *
          coefficientHeatCommutator g a (fun _ => 1) q -
          coefficientHeatCommutator g a (fun z =>
            (riemannianEDistOf (g z.1) z.2.1 z.2.2).toReal ^ 2) q) * f q := by
  simp only [coefficientPhaseCommutator, coefficientHeatCommutator,
    gradientFun_const, map_zero, mul_zero, sub_zero, mul_one]
  ring

/-- A locally constant multiplier has zero phase commutator, even when the
raw distance phase or amplitude has no regularity at the point. -/
theorem coefficientPhaseCommutator_eq_zero_of_eventually_const
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ × (M × M) → ℝ)
    {a : ℝ × (M × M) → ℝ} {q : ℝ × (M × M)} {c : ℝ}
    (ha : a =ᶠ[𝓝 q] fun _ => c) : coefficientPhaseCommutator g a f q = 0 := by
  rw [coefficientPhaseCommutator_eq,
    coefficientHeatCommutator_eq_zero_of_eventually_const g _ ha,
    coefficientHeatCommutator_eq_zero_of_eventually_const g _ ha]
  simp

/-- A constant multiplier germ gives zero germs of both actual error
amplitudes. This controls every later derivative, not only their values. -/
theorem coefficientCommutators_eventually_zero_of_eventually_const
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ × (M × M) → ℝ)
    {a : ℝ × (M × M) → ℝ} {q : ℝ × (M × M)} {c : ℝ}
    (ha : a =ᶠ[𝓝 q] fun _ => c) :
    coefficientHeatCommutator g a f =ᶠ[𝓝 q] 0 ∧
      coefficientPhaseCommutator g a f =ᶠ[𝓝 q] 0 := by
  constructor
  · filter_upwards [ha.eventuallyEq_nhds] with z hz
    exact coefficientHeatCommutator_eq_zero_of_eventually_const g f hz
  · filter_upwards [ha.eventuallyEq_nhds] with z hz
    exact coefficientPhaseCommutator_eq_zero_of_eventually_const g f hz

/-- Exact finite expansion of the heat commutator against the actual normal
Gaussian sum. `h^j/h` is used literally, including at `j = 0`. -/
theorem coefficientHeatCommutator_normalGaussianSum
    (g : ℝ → SmoothRiemannianMetric I M) (a : ℝ × (M × M) → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (N : ℕ) (s : ℝ) (q : ℝ × (M × M))
    (hS : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
    (hψ : ∀ j ≤ N, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => ψ j (q.1, q.2.1, x)) q.2.2) :
    coefficientHeatCommutator g a (normalGaussianSum g ψ N s) q =
      gaussianPhase (Module.finrank ℝ E) (q.1 - s)
        ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
        ∑ j ∈ Finset.range (N + 1),
          ((q.1 - s) ^ j * coefficientHeatCommutator g a (ψ j) q +
            (q.1 - s) ^ j / (q.1 - s) * coefficientPhaseCommutator g a (ψ j) q) := by
  have hgrad := inner_gradientFun_gaussianPhase_sum (g q.1) (Module.finrank ℝ E)
    (q.1 - s) N hS hψ (gradientFun (g q.1) (fun x => a (q.1, q.2.1, x)) q.2.2)
  unfold coefficientHeatCommutator normalGaussianSum
  rw [hgrad]
  generalize q.1 - s = h
  simp only [coefficientPhaseCommutator, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_add, mul_sub]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact global finite residual as its principal term and two Gaussian
amplitude sums. It includes the exterior of the normal domain by locality. -/
theorem normalParametrix_residual_expansion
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
        gaussianPhase (Module.finrank ℝ E) (q.1 - s)
          ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
          ∑ j ∈ Finset.range (N + 1),
            ((q.1 - s) ^ j * coefficientHeatCommutator g (normalCutoff g D ρ) (ψ j) q +
              (q.1 - s) ^ j / (q.1 - s) *
                coefficientPhaseCommutator g (normalCutoff g D ρ) (ψ j) q) := by
  rw [normalParametrix_residual_of_transport g Q ψ hD V ρ N hS hψ heik heq0 heq hzero hs hqV]
  congr 1
  by_cases hqD : q ∈ D
  · have hi : ContMDiffAt I (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
        (fun x => (q.1, q.2.1, x)) q.2.2 :=
      contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
    exact coefficientHeatCommutator_normalGaussianSum g (normalCutoff g D ρ) ψ N s q
      (((hS.contMDiffAt (hD.mem_nhds hqD)).comp q.2.2 hi).mdifferentiableAt (by simp))
      (fun j hj => (((hψ j hj).contMDiffAt (hD.mem_nhds hqD)).comp q.2.2 hi).mdifferentiableAt
        (by simp))
  · have hz := hzero q hqV hqD
    have hC (f : ℝ × (M × M) → ℝ) :=
      coefficientHeatCommutator_eq_zero_of_eventually_const g f hz
    have hP (f : ℝ × (M × M) → ℝ) :=
      coefficientPhaseCommutator_eq_zero_of_eventually_const g f hz
    simp only [hC, hP, mul_zero, add_zero, Finset.sum_const_zero]

end HeatParametrix
