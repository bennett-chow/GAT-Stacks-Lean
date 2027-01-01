/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSmoothRowTesting
import OriginalConjugateSlabSources

/-! # Bounded continuous tests in the original physical volumes -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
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
local notation "II" => 𝓘(ℝ, E)

/-- Supply the continuous tests for the conjugate slab on the original flow.
The same density classes are used for each datum and each starting time. -/
def nativeCoherentTrialsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α a c T : ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    α < a → a < c → c < T → nativeVarianceGeometry S α T →
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∀ k : ∀ r, Lp ℝ 2 (μ r),
      (∀ r ∈ Icc a c, ∀ᵐ x ∂μ r, 0 ≤ k r x) →
      nativeFixedPoleHeat a T (fun r => nativeRowMeasure (μ r) (k r)) P →
      (∀ s ∈ Ico a c, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
      ∀ s ∈ Ico a c, ∀ f : M →ᵇ ℝ, ‖f‖ ≤ 1 →
        ∃ V, nativeContinuousHeat S s T V ∧ V s = f ∧
          (∀ t ∈ Icc s c, ∀ x, |V t x| ≤ 1) ∧
          (∫ x, k s x * f x ∂μ s) = ∫ x, V c x * k c x ∂μ c

/-- Construct the test path independently of the row, then use its actual trace.
Move to physical volume separately at the two prescribed clocks. -/
theorem native_coherent_trials {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCoherentTrialsContract S := by
  intro hS α a c T P hα ha hc hg μ k hk hν hF s hs f hf
  have he := (native_heat_from_geometry S hS α s T (hα.trans_le hs.1) (hs.2.trans hc) hg).1
  obtain ⟨V, hv, h0, hb, _⟩ := he 1 f f.continuous zero_le_one
    (fun x => by rw [← Real.norm_eq_abs]; exact (f.norm_coe_le_norm x).trans hf)
  refine ⟨V, hv, h0, fun t ht => hb t ⟨ht.1, ht.2.trans_lt hc⟩, ?_⟩
  let ν := fun r => nativeRowMeasure (μ r) (k r)
  have heq := native_smooth_row_testing S hS a s c T ν P hs.1 hs.2 hc hν (hF s hs) f V hv h0
  have hm (t : ℝ) (ht : t ∈ Icc a c) (u : M → ℝ) :
      (∫ x, u x ∂ν t) = ∫ x, k t x * u x ∂μ t := by
    unfold ν nativeRowMeasure
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Lp.aestronglyMeasurable _).aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hk t ht] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
  rw [← hm s (Ico_subset_Icc_self hs) f, ← heq, hm c (right_mem_Icc.mpr ha.le)]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_coherent_trials))

end DifferentialGeometry.PDE.RicciFlow
end
