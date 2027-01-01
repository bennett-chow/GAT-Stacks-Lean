/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyTensor
import OriginalEntropyIncrementSources

/-! # Forward entropy square with an independent stopping time -/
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

/-- Keep one heat and pole through the choice of θ. The Laplacian
representative is prescribed only almost everywhere, with its
derivative normalized as twice the physical Ricci contraction. -/
def nativeForwardEntropySquareContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T B : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    let g := S.family.metric
    let R := fun t => ∫ x, S.scalar t x ∂ν t
    let m : ℝ := Module.finrank ℝ E
    ∀ s b : ℝ, a ≤ s → s < b → b < T → (∀ t ∈ Ioc s b, IsKahler (g t)) →
      ∀ u, nativeSourceHessianBound S ν u s b →
      let E₀ := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂ν t
      let q := fun t => ∫ x, 2 * tensorPair (g t) (ricciBilinear (g t))
        (hessFun (g t) (u t)) x ∂ν t
      ∀ C : ℝ → ℝ, AbsolutelyContinuousOnInterval C s b → IntegrableOn q (Ioc s b) →
      (∀ᵐ t ∂volume.restrict (Ioc s b), HasDerivAt C (q t) t) →
      (∀ᵐ t ∂volume.restrict (Ioc s b), (∫ x, ΔG (g t) (u t) x ∂ν t) = C t) →
      ∀ θ : ℝ, b ≤ θ →
        let h := fun t => θ - t
        let J := fun t => E₀ t + 2 * h t * C t - h t ^ 2 * R t + m / 2 * h t
        let Z := fun t => nativeEntropyCost (g t) (u t) (h t)
        let W := fun t => ∫ x, Z t x ∂ν t
        (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (Z t) (ν t)) ∧
          IntegrableOn W (Ioc s b) ∧ 0 ≤ (∫ t in Ioc s b, W t) ∧
          J b + 2 * (∫ t in Ioc s b, W t) ≤ J s

/-- Realize the expanded time integrand on the common set of good
clocks. The boundary terms use C itself, including at the stop. -/
theorem native_forward_entropy_square {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeForwardEntropySquareContract S := by
  intro hS a T B ν P hν hB hl hg g R m s b ha hs hb hk u hu E₀ q C hc hq hd hy θ hθ h J Z W
  obtain ⟨hr, hA, _, _, hinc⟩ :=
    native_row_entropy_increment S hS a T B ν P hν hB hl hg s b ha hs hb
  obtain ⟨_, hi, _, _, hn, he⟩ := hinc u hu C q hc hq hd θ hθ
  let H := fun t => ∫ x, frobeniusSqGradVector (g t) (fun y => gradFun (g t) (u t) y) x ∂ν t
  let A := fun t => ∫ x, tensorSq (g t) (ricciBilinear (g t)) x ∂ν t
  let F := fun t => H t + C t - h t * q t - h t * R t + h t ^ 2 * A t + m / 4
  have hp : ∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (Z t) (ν t) ∧ W t = F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hA, hu.2.1, hy] with t ht hi hH htC
    have hprob := hν.1 t ⟨ha.trans ht.1.le, ht.2.trans_lt hb⟩
    obtain ⟨_, _, hZ⟩ := (native_entropy_tensor (g t) (hk t ht) (u t)).2.2
      (ν t) hprob hH hi (hr t (Ioc_subset_Icc_self ht))
    refine ⟨(hZ (h t)).1, ?_⟩
    have hval := (hZ (h t)).2
    rw [htC] at hval
    exact hval
  have hw : W =ᵐ[volume.restrict (Ioc s b)] F := hp.mono fun _ ht => ht.2
  have hw₀ (t) : 0 ≤ W t := integral_nonneg (tensorSq_nonneg _ _)
  refine ⟨hp.mono fun _ ht => ht.1, hi.congr hw.symm, integral_nonneg hw₀, ?_⟩
  rw [integral_congr_ae hw]
  exact (le_add_of_nonneg_right hn).trans he

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_forward_entropy_square))

end DifferentialGeometry.PDE.RicciFlow
end
