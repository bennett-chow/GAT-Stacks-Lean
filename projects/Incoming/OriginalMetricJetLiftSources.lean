/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMetricJetLift
import OriginalDirectionSourceSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # First jets of the actual metric in operator norm -/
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

/-- The first derivative now also has a uniform half Hölder
bound as an operator on the model space. -/
def nativeFirstMetricJetsContract : Prop :=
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
      ∀ i, ∀ g : E → E →L[ℝ] E →L[ℝ] ℝ,
        (∀ z a d, g z a d = DifferentialForm.chartPullback (c i) Ω z ![a, Complex.I • d]) →
        nativeJetBound (O i) L 1 g

/-- Transfer the potential estimate to the actual chart metric.
The fixed background contributes just one fixed jet bound. -/
theorem native_first_metric_jets : nativeFirstMetricJetsContract (E := E) (M := M) := by
  intro h θ hh hp ht htp hc N x r s c U O p hr hcov hs β S hβ hS
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hk (i) : IsCompact (closure (O i)) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hsub (i) : closure (O i) ⊆ (c i).target := Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall
      (by linarith [(hr i).1, (hs i).2] : s i ≤ 3 * r i)).trans (hr i).2)
  have hv (i) : O i ⊆ (c i).target := subset_closure.trans (hsub i)
  choose Θ he hpos _hconn using fun i => native_chart_connection θ ht htp hc (x i)
  obtain ⟨K, hK, hΘ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (native_compact_jets 1 O Θ (fun _ => Metric.isOpen_ball) hk
      (fun i z hz => ((hpos i).2 z (hsub i hz)).1))).exists
  obtain ⟨C, hC, hthird⟩ := native_potential_third_jets h θ hh hp ht htp hc x r s hr hcov hs
    β S hβ hS
  refine ⟨K + C, by linarith, ?_⟩
  intro u Ω ho hop D hd hj i g hg
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨G, he', hp', _⟩ := native_chart_connection Ω ho hop hclosed (x i)
  have heq : G = g := by
    ext z a b
    exact (he' z a b).trans (hg z a b).symm
  subst G
  have hg' : nativePositiveChart (c i).target g := hp'
  refine native_metric_jet_lift E (O i) g (Θ i) (fun z => u (p i z) - u (x i))
    Metric.isOpen_ball (fun z hz => (hg'.2 z (hv i hz)).1)
    (fun z hz => hg'.1.2.2.1 z (hv i hz)) (fun z hz => (hpos i).1.2.2.1 z (hv i hz))
    ?_ 1 C K (zero_le_one.trans hC) (zero_le_one.trans hK)
    (hthird u ho hop hd hj (x i) i) (hΘ i)
  intro z hz v
  have hu : fderiv ℝ (fun q => u (p i q) - u (x i)) = fderiv ℝ (u ∘ p i) :=
    funext fun _ => fderiv_sub_const (u (x i))
  rw [hu, hg, he]
  exact congrArg (fun t : ℝ => DifferentialForm.chartPullback (c i) θ z
    ![v, Complex.I • v] + t) ((native_chart_ddc (x i) u z (hv i hz)).2 v)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_first_metric_jets))

end DifferentialGeometry.PDE.RicciFlow
end
