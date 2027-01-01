/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTraceJets
import OriginalMetricJetLiftSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The actual first jet of the signed trace -/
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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
variable [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open ComplexManifold

open scoped Matrix.Norms.Elementwise

/-- One smooth coefficient field works for all choices of
pointwise normalized frames on each original chart ball. -/
def nativeFirstTraceJetsContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ {N : ℕ} (x : Fin N → M) (r s : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let O := fun i => Metric.ball (c i (x i)) (s i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    (∀ i, r i ≤ s i ∧ s i < 2 * r i) →
    ∀ β S : ℝ, 0 < β → 0 < S →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u : Sc,
      let Ω := θ + manifoldDdc (canonicalRealTangentJ (E := E) (M := M)) u u.contMDiff
      IsReal11 Ω → (∀ y, PosAt Ω y) →
      let G := volumeRatio Ω h
      (∀ y, β ≤ G y) → nativeCoverJets U p G S →
      ∀ i, ∃ Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ, nativeJetBound (O i) L 1 Q ∧
        ∀ z ∈ O i, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          Matrix.of (fun j k => DifferentialForm.chartPullback (c i) Ω z
            ![d j, Complex.I • d k]) = 1 → Q z = nativeFrozenTraceMap d

/-- Use the original positive metric on the entire coordinate
target and the uniform lower bound on the doubled closed ball. -/
theorem native_first_trace_jets : nativeFirstTraceJetsContract (E := E) (M := M) := by
  intro h θ hh hp ht htp hc N x r s c U O p hr hcov hs β S hβ hS
  obtain ⟨C, hC, hm⟩ := native_first_metric_jets h θ hh hp ht htp hc x r s hr hcov hs
    β S hβ hS
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ (Module.finBasis ℝ E)
    hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨B, hb, h⟩ := native_trace_jets E 1 R C hR hC
  refine ⟨B, hb, ?_⟩
  intro u Ω ho hop D hd hj i
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨G, hg, hg', _⟩ := native_chart_connection Ω ho hop hclosed (x i)
  have hV : O i ⊆ Metric.closedBall (c i (x i)) (2 * r i) :=
    (Metric.ball_subset_ball (hs i).2.le).trans Metric.ball_subset_closedBall
  have hsub : O i ⊆ (c i).target :=
    hV.trans ((Metric.closedBall_subset_closedBall (by linarith [(hr i).1] :
      2 * r i ≤ 3 * r i)).trans (hr i).2)
  have hel (z) (hz : z ∈ O i) (a : E) : ‖a‖ ^ 2 ≤ R * G z a a := by
    rw [hg]
    exact ((hfirst u ho hop hd hj i z (hV hz)).1 a).1
  obtain ⟨Q, hQ, he⟩ := h (O i) G Metric.isOpen_ball (hm u ho hop hd hj i G hg) hel
    (fun z hz => hg'.1.2.2.1 z (hsub hz))
  refine ⟨Q, hQ, ?_⟩
  intro z hz d hd'
  exact he z hz d (by simpa only [hg] using hd')

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_first_trace_jets))

end DifferentialGeometry.PDE.RicciFlow
end
