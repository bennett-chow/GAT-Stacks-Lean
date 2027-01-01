/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeStaticTrace
import OriginalRowForcingSources

/-! # The terminal trace for the actual density class -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The proper Laplacian identity and a scalar lower bound suffice at the
chosen clock. The almost everywhere limit is taken at its physical volume. -/
def nativeTerminalTraceSliceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (r T : ℝ) : Prop :=
  let g := S.family.metric r
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ → (∃ d : ℝ, 0 < d ∧ slabLogLaplacian S r d) → r < T →
    ∀ n B : ℝ, 0 ≤ n → 0 ≤ B → (∀ x, -B ≤ metricScalarAt g x) →
    ∀ (F : ℝ → C^∞⟮I, M; ℝ⟯) (h : ℝ → M → ℝ) (τ : M → ℝ),
      (∀ b ∈ Ioo r T, Continuous (h b) ∧ (∀ x, 0 ≤ h b x) ∧
        (∃ L : ℝ, 0 ≤ L ∧ ∀ x, |F b x| ≤ L) ∧ ∀ x,
          ΔG g (F b) x = 2 * n - 2 * (b - r) * metricScalarAt g x - 2 * h b x) →
      (∀ᵐ x ∂μ, Tendsto (fun b => h b x) (𝓝[<] T) (𝓝 (τ x))) →
      let A := n + B * (T - r)
      Integrable τ μ ∧ (∫ x, τ x ∂μ) ≤ A * μ.real univ ∧
      ∀ {G X : Type*} [MetricSpace X] (i : G → X) (K : ℝ)
        (P : G → (M →ᵇ ℝ) → ℝ) (k : X → Lp ℝ 2 μ), 0 ≤ K →
        nativeHeatRowFamily μ i K (T - r) P k → ∀ z,
          let ν := nativeRowMeasure μ (k z)
          Integrable τ ν ∧ (∫ x, τ x ∂ν) = nativeRowEval μ k τ z ∧
            0 ≤ (∫ x, τ x ∂ν) ∧ (∫ x, τ x ∂ν) ≤ K * (A * μ.real univ)

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

/-- Use the frozen scalar identity at r and transfer its limiting bound
to the prescribed class of every pole at that same clock. -/
theorem native_terminal_trace_slice {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (r T : ℝ) :
    nativeTerminalTraceSliceContract S r T := by
  unfold nativeTerminalTraceSliceContract
  intro g μ hμ hd hr n B hn hB hR F h τ hf ht A
  obtain ⟨b, _, hb, hbT⟩ := exists_seq_strictMono_tendsto' hr
  have hlim : Tendsto b atTop (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨hbT, Eventually.of_forall fun j => (hb j).2⟩
  have ha : 0 ≤ A := add_nonneg hn (mul_nonneg hB (sub_nonneg.mpr hr.le))
  have hj (j : ℕ) : Continuous (h (b j)) ∧ (∀ x, 0 ≤ h (b j) x) ∧
      ∃ (V : C^∞⟮I, M; ℝ⟯) (L : ℝ), 0 ≤ L ∧ ∀ x, 0 ≤ V x ∧ V x ≤ L ∧
        2 * h (b j) x ≤ 2 * A + ΔG g V x := by
    obtain ⟨hc, hp, ⟨L, hL, hmax⟩, he⟩ := hf _ (hb j)
    let V : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const L + (-1 : ℝ) • F (b j)
    refine ⟨hc, hp, V, 2 * L, mul_nonneg zero_le_two hL, ?_⟩
    intro x
    have hval : V x = L - F (b j) x := by
      change L + -1 * F (b j) x = _
      rw [neg_one_mul, sub_eq_add_neg]
    have hm := abs_le.mp (hmax x)
    rw [hval]
    refine ⟨sub_nonneg.mpr hm.2, by linarith only [hm.1], ?_⟩
    unfold V
    rw [Δ_g_add, Δ_g_const, laplace_scale, he]
    unfold A
    linarith only [mul_le_mul_of_nonneg_left (hR x) (sub_nonneg.mpr (hb j).1.le),
      mul_le_mul_of_nonneg_left (hb j).2.le hB]
  have hh := native_static_trace S r hμ hd A (fun j => h (b j)) τ ha hj
    (ht.mono fun _ hx => hx.comp hlim)
  refine ⟨hh.2.1, hh.2.2.2.1, ?_⟩
  intro G X _ i K P k hK hk z
  have hm := native_row_measure μ i K (T - r) P k hk z
  have hu := hh.2.2.2.2 _ K hK hm.2.2.1
  exact ⟨hu.1, hm.2.2.2.1 τ, hu.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_terminal_trace_slice))

end DifferentialGeometry.PDE.RicciFlow
end
