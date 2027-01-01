/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBianchiTest
import OriginalDefectLimitSources

/-! # Fixed-clock convergence for mixed tests on the exhaustion -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The killed scalar is smooth only on the varying open set. No
convergence of its spatial derivatives is used. -/
def nativeMixedTestLimitContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ (O : ℕ → Set M) (u : ℕ → M → ℝ) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
    (∀ j, IsOpen (O j)) →
    (∀ j, ∀ x ∈ O j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j) x) →
    nativeScalarTestLimit g O u v →
    ∀ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport χ →
    (∀ᶠ j in atTop, tsupport (χ : M → ℝ) ⊆ O j) →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let L := fun z => ∫ x, χ x * laplacian (LeviCivita g) g z x ∂μ
    let R := fun z => ∫ x, χ x * (2 * tensorPair g (ricciBilinear g) (hessFun g z) x) ∂μ
    Tendsto (fun j => L (u j)) atTop (𝓝 (L v)) ∧
      Tendsto (fun j => R (u j)) atTop (𝓝 (R v))

/-- A fixed compact test of either contraction reduces to an admissible
scalar test. All integrals are with the same physical volume. -/
theorem native_mixed_test_limit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeMixedTestLimitContract g := by
  intro hg O u v ho hu ht χ hc hs μ L R
  obtain ⟨a, b, ha, hb, he⟩ := native_bianchi_test g hg χ hc
  have ht' (z : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
      (hz : tsupport (z : M → ℝ) ⊆ tsupport (χ : M → ℝ)) :
      Tendsto (fun j => ∫ x, u j x * z x ∂μ) atTop (𝓝 (∫ x, v x * z x ∂μ)) := by
    apply ht z ((show IsCompact (tsupport (χ : M → ℝ)) from hc).of_isClosed_subset
      (isClosed_tsupport _) hz)
    exact hs.mono fun _ h => hz.trans h
  obtain ⟨_, _, hl, hr⟩ := he univ isOpen_univ (subset_univ _) v (fun x _ => v.contMDiff x)
  have hv : L v = ∫ x, v x * a x ∂μ := hl
  have hw : R v = ∫ x, v x * b x ∂μ := hr
  rw [hv, hw]
  constructor
  · refine (ht' a ha).congr' ?_
    filter_upwards [hs] with j hj using (he (O j) (ho j) hj (u j) (hu j)).2.2.1.symm
  refine (ht' b hb).congr' ?_
  filter_upwards [hs] with j hj using (he (O j) (ho j) hj (u j) (hu j)).2.2.2.symm

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_mixed_test_limit))

end DifferentialGeometry.PDE.RicciFlow
end
