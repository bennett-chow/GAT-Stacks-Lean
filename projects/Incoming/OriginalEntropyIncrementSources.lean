/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyIncrement
import OriginalSourceHessianActionSources

/-! # Elapsed curvature and entropy on a single row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The Hessian action is the two-endpoint estimate for the prescribed
scalar path. Only the AC data enter from the Laplacian pairing. -/
def nativeWeightedRowIncrementContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T B : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    let g := S.family.metric
    let Q := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
    let A := fun t => ∫ x, Q t x ∂ν t
    let R := fun t => ∫ x, S.scalar t x ∂ν t
    let m : ℝ := Module.finrank ℝ E
    ∀ s b : ℝ, a ≤ s → s < b → b < T →
      (∀ t ∈ Icc s b, Integrable (S.scalar t) (ν t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (Q t) (ν t)) ∧
      IntegrableOn A (Ioc s b) ∧ MonotoneOn R (Icc s b) ∧
      ∀ u, nativeSourceHessianBound S ν u s b →
        let E₀ := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂ν t
        let H := fun t => ∫ x, frobeniusSqGradVector (g t)
          (fun y => gradFun (g t) (u t) y) x ∂ν t
        ∀ C q : ℝ → ℝ, AbsolutelyContinuousOnInterval C s b → IntegrableOn q (Ioc s b) →
        (∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt C (q t) t) →
        ∀ θ : ℝ, b ≤ θ → nativeSignedActionEstimate s b θ m E₀ H C q R A

/-- All-pairs Ricci action gives monotonicity and hence local
integrability of the actual scalar expectation. Its values at the
endpoints are the same ones used in the defect. -/
theorem native_row_entropy_increment {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeWeightedRowIncrementContract S := by
  intro hS a T B ν P hν hB hl hg g Q A R m s b ha hs hb
  have h := (native_row_ricci_action S hS a T B ν P hν hB hl hg).1
  obtain ⟨his, _, hq, hi, _⟩ := h s b ha hs hb
  have hm : MonotoneOn R (Icc s b) := by
    intro t ht w hw htw
    rcases htw.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hnn (z) : 0 ≤ A z := integral_nonneg (tensorSq_nonneg _ _)
    exact sub_nonneg.mp ((mul_nonneg two_pos.le (integral_nonneg hnn)).trans
      (h t w (ha.trans ht.1) hlt (hw.2.trans_lt hb)).2.2.2.2.1)
  refine ⟨?_, hq, hi, hm, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact his
    exact (h s t ha hlt (ht.2.trans_lt hb)).2.1
  intro u hu E₀ H C q hc hqi hd θ hθ
  have hr : IntegrableOn R (Icc s b) := hm.integrableOn_isCompact isCompact_Icc
  exact native_entropy_increment s b θ m E₀ H C q R A hs hθ hu.2.2.1 hu.2.2.2.2
    hc hqi hd (hr.mono_set Ioc_subset_Icc_self) hi
    (fun t ht => (h s t ha ht.1 (ht.2.trans_lt hb)).2.2.2.2.1)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_row_entropy_increment))

end DifferentialGeometry.PDE.RicciFlow
end
