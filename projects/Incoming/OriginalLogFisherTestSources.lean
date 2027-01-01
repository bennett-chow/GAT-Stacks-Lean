/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLogFisherTest
import OriginalFisherVariationSources

/-! # The logarithmic test at an arbitrary proper source clock -/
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

/-- For the same coherent row, take the initial clock in the
geometric cutoff family on the chosen core. -/
def nativeStoppedLogFisherContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ s b : ℝ, s < b →
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    ∀ (ν : ℝ → Measure M) (k : Lp ℝ 2 μ) (ρ : C^∞⟮II, M; ℝ⟯) (K : ℝ)
      (U : TopologicalSpace.Opens M), nativeOpenLogSlab S U b (b - s) →
      (∀ᵐ x ∂μ, x ∈ (U : Set M)) →
      ν s = nativeRowMeasure μ k → ⇑ρ =ᵐ[μ] k → (∀ x, 0 < ρ x) → (∀ x, ρ x ≤ K) →
      (∀ v : C^∞⟮II, M; ℝ⟯, HasCompactSupport v → tsupport (⇑v) ⊆ (U : Set M) →
        ∃ u : ℝ → C^∞⟮II, M; ℝ⟯, u s = v ∧ nativeCoreSquare S ν u s b) →
      let F := normGradSqFun g (fun x => Real.log (ρ x))
      Integrable F (ν s) ∧ (∫ x, F x ∂ν s) + (∫ x, S.scalar s x ∂ν s) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (b - s))

open private fisher_log_grad fisher_reweight from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- Apply the logarithmic test on the same full-measure core,
at its initial source time, before sending the stop to the pole. -/
theorem native_stopped_log_fisher {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeStoppedLogFisherContract S := by
  intro s b hs g μ ν k ρ K U hU hfull hν hk hp hK hcore F
  have hb := native_stopped_fisher_variation S s b hs ν k ρ U hν hk hp hcore
  obtain ⟨χ, a, _, ha, ht, hχ⟩ := native_open_cut_sequence S U b (b - s) hU
  have he (j : ℕ) : Integrable (normGradSqFun g (χ j)) μ ∧
      (∫ x, normGradSqFun g (χ j) x ∂μ) ≤ a j := by
    have h := ((hχ j).2.2.2 0 (left_mem_Icc.mpr (sub_nonneg.mpr hs.le))).2.2
    simpa only [sub_sub_cancel, add_zero] using h
  have hc : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1) := by
    filter_upwards [hfull] with x hx using ht x hx
  obtain ⟨hi, h⟩ := native_log_fisher_test g ρ K _ U hp hK hb χ a
    (fun j => ⟨(hχ j).1, (hχ j).2.1, (hχ j).2.2.1⟩) hc ha he
  have hw := fisher_reweight μ k hk hp F
  have hlog : (fun x => ρ x * F x) = rowFisherDensity g ρ := fisher_log_grad g ρ hp
  rw [hlog] at hw
  rw [hν, hw.2]
  rw [hν] at h
  exact ⟨hw.1.mpr hi, le_sub_iff_add_le.mp h⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_stopped_log_fisher))

end DifferentialGeometry.PDE.RicciFlow
end
