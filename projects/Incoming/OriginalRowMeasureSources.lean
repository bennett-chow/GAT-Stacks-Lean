/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowMeasure
import OriginalHeatL1Sources

/-! # Coherent physical measures up to the terminal clock -/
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

/-- Assemble the single-source conclusions on the actual moving volumes.
Only proper composition and convergence on the dense regular target
are used to relate different clocks. -/
def nativeTerminalClockRowsContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {G X : Type*} [MetricSpace X]
    (j : G → M) (i : G → X) : Prop :=
  let μ := fun r => riemannianVolumeMeasure I M (S.family.metric r)
  DenseRange i → ∀ a T : ℝ, a < T → (∀ r ∈ Ico a T, IsFiniteMeasure (μ r)) →
    ∀ (K : ℝ → ℝ) (F : ℝ → G → (M →ᵇ ℝ) → ℝ) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
      (∀ r ∈ Ico a T, ∃! k : X → Lp ℝ 2 (μ r), nativeHeatRowFamily (μ r) i (K r) (T - r) (F r) k) →
      (∀ r ∈ Ico a T, ∀ y f, Tendsto (fun t => P r t f (j y)) (𝓝[<] T) (𝓝 (F r y f))) →
      (∀ v ∈ Ico a T, ∀ w ∈ Ioo v T, ∀ t ∈ Ioo w T, ∀ f, P w t (P v w f) = P v t f) →
      ∃ k : ∀ r, X → Lp ℝ 2 (μ r),
        (∀ r ∈ Ico a T, nativeHeatRowFamily (μ r) i (K r) (T - r) (F r) (k r)) ∧
        ∀ z, let ν := fun r => nativeRowMeasure (μ r) (k r z)
             nativeFixedPoleHeat a T ν P ∧
             ∀ r ∈ Ico a T, ν r ≪ μ r ∧ ν r ≤ ENNReal.ofReal (K r) • μ r ∧
               ∀ f : M → ℝ, Integrable f (μ r) →
                 Integrable f (ν r) ∧ (∫ x, f x ∂ν r) = nativeRowEval (μ r) (k r) f z

omit [I.Boundaryless] in
/-- Coherence holds with the same selected classes at all source times. -/
theorem native_terminal_clock_rows {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {G X : Type*} [MetricSpace X]
    (j : G → M) (i : G → X) : nativeTerminalClockRowsContract S j i := by
  classical
  unfold nativeTerminalClockRowsContract
  intro μ hi a T _ hμ K F P hk hlim hcomp
  let k := fun r => if hr : r ∈ Ico a T then (hk r hr).exists.choose else 0
  have he (r) (hr : r ∈ Ico a T) :
      nativeHeatRowFamily (μ r) i (K r) (T - r) (F r) (k r) := by
    rw [show k r = (hk r hr).exists.choose from dite_eq_left hr]
    exact (hk r hr).exists.choose_spec
  refine ⟨k, he, ?_⟩
  intro z ν
  have hm (r) (hr : r ∈ Ico a T) :=
    @native_row_measure M _ _ (μ r) (hμ r hr) G X _ i (K r) (T - r) (F r) (k r) (he r hr) z
  refine ⟨⟨fun r hr => (hm r hr).1, ?_⟩, ?_⟩
  · intro v hv w hw f
    have hw' : w ∈ Ico a T := ⟨hv.1.trans hw.1.le, hw.2⟩
    have hl (y : G) : F w y (P v w f) = F v y f := by
      apply tendsto_nhds_unique_of_eventuallyEq (hlim w hw' y (P v w f)) (hlim v hv y f)
      filter_upwards [Ioo_mem_nhdsLT hw.2] with t ht
      exact congrArg (fun b : M →ᵇ ℝ => b (j y)) (hcomp v hv w hw t ht f)
    have ha := (he w hw').2.1 (P v w f)
    have hb := (he v hv).2.1 f
    have hcont : nativeRowEval (μ w) (k w) (P v w f) = nativeRowEval (μ v) (k v) f :=
      hi.equalizer ha.1 hb.1 (funext fun y =>
        (ha.2.1 y).trans ((hl y).trans (hb.2.1 y).symm))
    exact ((hm w hw').2.2.2.1 (P v w f)).trans
      ((congrFun hcont z).trans ((hm v hv).2.2.2.1 f).symm)
  intro r hr
  have h := (hm r hr).2
  exact ⟨h.1, h.2.1, fun f hf => ⟨h.2.2.2 f hf, h.2.2.1 f⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_terminal_clock_rows))

end DifferentialGeometry.PDE.RicciFlow
end
