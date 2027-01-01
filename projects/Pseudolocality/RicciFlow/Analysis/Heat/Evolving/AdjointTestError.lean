/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AdjointPotentialSolution
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionODEBarrier

/-! # Later-volume mass of the actual closed kernel -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth terminal test with bounded original Laplacian and amplitude
has the exact original volume-rate ODE barrier for its actual adjoint pairing. -/
theorem closed_kernel_adjoint_test_error_bound
    (g : ℝ → SmoothRiemannianMetric I M) {K : KernelFunction M} {a b C A B s t : ℝ}
    (hK : Pseudolocality.AdjointTerminalDataLaw g K a b)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvol : ∀ r ∈ Icc a b, ∀ x, |volumeRateWithin g a b r x| ≤ C)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ r ∈ Icc a b, ∀ x, |laplacian (LeviCivita (g r)) (g r) f x| ≤ A)
    (hamp : ∀ x, |f x| ≤ B)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    |(∫ x, K x t y s * f x ∂sliceVolume g t) - f y| ≤
      RicciFlow.Analysis.ODE.initialBarrier C (A + C * B) 0 (t - s) := by
  have hu := adjointEvolution_isPotentialHeatSolution g hK ⟨has.trans_lt hst, htb⟩ hf
  have hb := hu.abs_sub_test_le_ode_barrier (hf.of_le (by decide)) C (A + C * B)
    hC (add_nonneg hA (mul_nonneg hC hB))
    (fun r hr x => neg_le_neg ((le_abs_self _).trans (hvol (-r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ x))) ?_
  · have hh := hb (-s) ⟨neg_le_neg hst.le, neg_le_neg has⟩ y
    simpa only [neg_neg, Pseudolocality.adjointEvolution, ite_eq_right hst.ne,
      RicciFlow.Analysis.ODE.initialBarrier, sub_zero, sub_neg_eq_add, neg_add_eq_sub] using hh
  · intro r hr x
    have hr' : -r ∈ Icc a b := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    change |laplacian (LeviCivita (g (-r))) (g (-r)) f x -
      (-volumeRateWithin g a b (-r) x) * f x| ≤ A + C * B
    calc
      _ ≤ |laplacian (LeviCivita (g (-r))) (g (-r)) f x| +
          |(-volumeRateWithin g a b (-r) x) * f x| := abs_sub _ _
      _ ≤ A + C * B := add_le_add (hlap (-r) hr' x) (by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (hvol (-r) hr' x) (hamp x) (abs_nonneg _) hC)

end RicciFlow.Analysis.Heat.Evolving
