/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportedTail

/-! # One sequence of tests supported off the added divisor -/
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

/-- The logarithm is required only on W. Its tests have compact
support in W but their costs are integrated on M. -/
def nativeOpenCutSequenceContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  ∀ (W : TopologicalSpace.Opens M) (c T : ℝ), nativeOpenLogSlab S W c T →
    ∃ (χ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A : ℕ → ℝ),
      (∀ n, 0 ≤ A n) ∧ Tendsto A atTop (𝓝 0) ∧
      (∀ x ∈ (W : Set M), Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
      ∀ n, HasCompactSupport (χ n) ∧ tsupport (χ n : M → ℝ) ⊆ (W : Set M) ∧
        (∀ x, χ n x ∈ Icc 0 1) ∧
        ∀ t ∈ Icc 0 T, let g := S.family.metric (c - T + t)
          let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
          Integrable (fun x => |ΔG g (χ n) x|) μ ∧
          (∫ x, |ΔG g (χ n) x| ∂μ) ≤ A n ∧
          Integrable (normGradSqFun g (χ n)) μ ∧
          (∫ x, normGradSqFun g (χ n) x ∂μ) ≤ A n

open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private lift_test lap_transfer from RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit

/-- Lift the logarithmic sequence before testing. Both costs use the
same physical volume and the same bound independent of time. -/
theorem native_open_cut_sequence {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeOpenCutSequenceContract S := by
  intro W c T h
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
  obtain ⟨L, B, hl, hp, hΔ⟩ := h
  have hs := logCut_support L hp
  have hb (n : ℕ) (x : W) : logCut L n x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec n).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hl x)))
  choose χ hc hi hχ he using fun n => lift_test W (logCut L n) (hs n) (hb n)
  let A := fun n : ℕ => 2 * |B| / ((n : ℝ) + 1)
  have ht : Tendsto A atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  refine ⟨χ, A, fun _ => by unfold A; positivity, ht, ?_, fun n => ⟨hc n, hi n, hχ n, ?_⟩⟩
  · intro x hx
    let y : W := ⟨x, hx⟩
    have eq : (fun n => χ n x) = fun n => logCut L n y := funext fun n => he n y
    rw [eq]
    exact tendsto_cutoff (-L y)
  intro t ht g μ
  have hu : (∫ x, |ΔG g (χ n) x| ∂μ) ≤ A n := by
    rw [lap_transfer g W (logCut L n) (χ n) (hi n) (he n)]
    exact (lap_cost (g.restrictOpen W) L n (hs n) B (hΔ t ht)).2.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (by positivity))
  have hm : Integrable (fun x => |ΔG g (χ n) x|) μ :=
    (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (Δ_g_contMDiff g (χ n)).continuous
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g (χ n) (hc n)))).abs
  obtain ⟨hj, hj'⟩ := gradient_cost g (χ n) (hc n) (hχ n) hm
  exact ⟨hm, hu, hj, hj'.trans hu⟩

end DifferentialGeometry.PDE.RicciFlow
end
