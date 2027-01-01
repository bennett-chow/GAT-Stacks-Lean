/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBumpRate
import OriginalHermitianTraceSources

/-! # Regular terminal bump estimates -/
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

/-- The proper scalar assumptions include only compact initial traces.
Use only the regular values at a fixed terminal endpoint. -/
def nativeRegularBumpContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) : Prop :=
  IsSolutionOn S → ∀ s T : ℝ, s < T → s ∈ D.regular →
    nativeVarianceGeometry S s T →
    (∀ b ∈ Ioo s T, slabLogLaplacian S s (b - s) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioc s b, ∀ x, -C ≤ metricScalarAt (S.family.metric r) x) →
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    IsFiniteMeasure μ →
    ∀ (A : ℝ → ℝ) (L : ℝ → M → (M →ᵇ ℝ) →ₗ[ℝ] ℝ) (u : (M →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ r ∈ Ioo s T, 0 ≤ A r ∧ ∀ z, nativeHeatFunctional μ (A r) (L r z)) →
      (∀ f, nativeInteriorHeat S s T (u f)) →
      (∀ f, ∀ r ∈ Ioo s T, ∀ z, u f r z = L r z f) →
      (∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
        (∀ x, u f s x = f x) ∧ ContinuousOn (fun p : ℝ × M => u f p.1 p.2)
          (Ico s T ×ˢ (univ : Set M))) →
      ∀ (F : G → (M →ᵇ ℝ) → ℝ) (K : ℝ) (k : X → Lp ℝ 2 μ),
        (∀ y f, Tendsto (fun r => u f r (j y)) (𝓝[<] T) (𝓝 (F y f))) →
        nativeHeatRowFamily μ i K (T - s) F k →
        ∀ y, nativeBumpBound S s T (j y) (nativeRowMeasure μ (k (i y)))

/-- The terminal integral is exactly the continuous evaluation on the
given regular vertex of the completed family. -/
theorem native_regular_bump {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    {G X : Type*} [MetricSpace X] (j : G → M) (i : G → X) :
    nativeRegularBumpContract S j i := by
  intro hS s T hs hs' hg hsl μ hμ A L u hL hu he h0 F K k ht hk y
  have hν := native_row_measure μ i K (T - s) F k hk (i y)
  refine ⟨hν.1, ?_⟩
  intro h hc hh C hC hΔ
  let a : M →ᵇ ℝ := ⟨⟨h, h.contMDiff.continuous⟩,
    Metric.isBounded_range_iff.mp (hc.isCompact_range h.contMDiff.continuous).isBounded⟩
  have ha : (∫ x, h x ∂nativeRowMeasure μ (k (i y))) = F y a :=
    (hν.2.2.2.1 a).trans ((hk.2.1 a).2.1 y)
  rw [ha]
  refine native_bump_rate S hS s T hs hs' hg.1 hsl h (u a) ?_ hh C hC hΔ (j y) _ (ht y a)
  intro b hb
  obtain ⟨hinit, hj⟩ := h0 a hc h.contMDiff
  refine ⟨hc, hu a, hj.mono ?_, hinit, ‖a‖, ?_⟩
  · exact fun _ h' => ⟨⟨h'.1.1, h'.1.2.trans_lt hb.2⟩, h'.2⟩
  intro r hr x
  have hd : r ∈ Ioo s T := ⟨hr.1, hr.2.trans_lt hb.2⟩
  rw [he a r hd]
  exact (native_heat_moment μ (A r) (hL r hd).1 (L r x) ((hL r hd).2 x) a).2.1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_bump))

end DifferentialGeometry.PDE.RicciFlow
end
