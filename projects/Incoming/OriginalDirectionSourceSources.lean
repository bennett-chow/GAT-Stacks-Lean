/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirectionSource
import OriginalPotentialDirectionSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The third jet of the actual centered potential -/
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

/-- Raise the actual second jet to order three without changing
any geometric or density assumptions. -/
def nativePotentialThirdJetsContract : Prop :=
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
      ∀ y : M, ∀ i, nativeJetBound (O i) L 3 (fun z => u (p i z) - u y)

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Choose the intermediate balls before the potential and
apply the signed equation to every constant first derivative. -/
theorem native_potential_third_jets : nativePotentialThirdJetsContract
    (E := E) (M := M) := by
  intro h θ hh hp ht htp hc N x r s c U O p hr hcov hs β S hβ hS
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let V := fun i => Metric.ball (c i (x i)) (2 * r i)
  let t := fun i => (s i + 2 * r i) / 2
  let Y := fun i => Metric.ball (c i (x i)) (t i)
  have ht' (i) : r i ≤ t i ∧ t i < 2 * r i := by
    unfold t
    constructor <;> linarith [(hs i).1, (hs i).2]
  have hY (i) : Y i ⊆ V i := Metric.ball_subset_ball (ht' i).2.le
  have hO (i) : closure (O i) ⊆ Y i := Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (show s i < t i by unfold t; linarith [(hs i).2]))
  have hk (i) : IsCompact (closure (V i)) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hsub (i) : closure (V i) ⊆ (c i).target := Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith [(hr i).1] : 2 * r i ≤ 3 * r i)).trans
      (hr i).2)
  have hv (i) : V i ⊆ (c i).target := subset_closure.trans (hsub i)
  choose Θ he hpos _hconn using fun i => native_chart_connection θ ht htp hc (x i)
  obtain ⟨K, hK, hΘ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (native_compact_jets 1 V Θ (fun _ => Metric.isOpen_ball) hk
      (fun i z hz => ((hpos i).2 z (hsub i hz)).1))).exists
  let b := Module.finBasis ℝ E
  obtain ⟨C, hC, h₂⟩ := native_potential_jets h θ hh hp ht htp hc x r t hr hcov ht' β S hβ hS
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ b
    hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨J, _, hL⟩ := native_chart_forcing h b hh hp x r hr hcov β S hβ hS
  obtain ⟨B, _, hsource⟩ := native_direction_source E R (max K J) hR
    (hK.trans (le_max_left _ _))
  have hko (i) : IsCompact (closure (O i)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  choose A _ha hA using fun i => native_interior_schauder E (Y i) (O i) Metric.isOpen_ball
    (convex_ball _ _) (hko i) (hO i) R hR
  obtain ⟨D, hD, ha⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (A i))).exists
  have hc' := hC.trans (le_max_left C B)
  have hb := zero_lt_one.trans_le hc'
  refine ⟨D * max C B, one_le_mul_of_one_le_of_one_le hD hc', ?_⟩
  intro u Ω ho hop Z hd hj y i
  have h₂' := h₂ u ho hop hd hj y i
  refine ⟨jet_mono (native_jet_restrict (subset_closure.trans (hO i)) h₂')
    ((le_max_left C B).trans (le_mul_of_one_le_left hb.le hD)), ?_⟩
  intro v hv'
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨G, hg, hg', _⟩ := native_chart_connection Ω ho hop hclosed (x i)
  have hf := (native_chart_trace Ω ho hop hclosed (x i) G hg).1
  have hG (z) (hz : z ∈ V i) :
      (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
      ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
        |fderiv ℝ (fun q => G q a d) z v| ≤ R := by
    simp only [hg]
    exact hfirst u ho hop hd hj i z (Metric.ball_subset_closedBall hz)
  let W := fun z => Matrix.of fun j k =>
    DifferentialForm.chartPullback (c i) Ω z ![b j, Complex.I • b k]
  let L := fun z => Real.log (Real.sqrt (W z).det)
  have hl : nativeJetBound (V i) J 1 L := native_jet_restrict
    (Metric.ball_subset_ball (by linarith [(hr i).1] : 2 * r i ≤ 3 * r i))
    (hL Ω ho hop hd hj i).1.1.1
  obtain ⟨f, hfb, hfe⟩ := hsource _ (V i) G hg' hf (hv i) (convex_ball _ _) hG
    (Θ i) L (jet_mono (hΘ i) (le_max_left _ _)) (jet_mono hl (le_max_right _ _)) v hv'
  have hfb' : nativeHalfBound (Y i) (max C B) f :=
    ⟨fun z hz => (hfb.1 z (hY i hz)).trans (le_max_right _ _),
      fun z hz w hw => (hfb.2 z (hY i hz) w (hY i hw)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩
  apply jet_mono _ (mul_le_mul_of_nonneg_right (ha i) hb.le)
  refine hA i (c i).target G hg' hf ((hY i).trans (hv i))
    (fun z hz => hG z (hY i hz)) _ f (max C B) hb
    (jet_mono (h₂'.2 v hv') (le_max_left _ _)) hfb' ?_
  intro z hz d hm
  have hz' := hY i hz
  have hmd : Matrix.of (fun j k => DifferentialForm.chartPullback (c i) Ω z
      ![d j, Complex.I • d k]) = 1 := by simpa only [hg] using hm
  have hte := ((hpos i).2 z (hv i hz')).1.differentiableAt (by simp)
  exact (native_chart_potential_direction θ u ho hop hc (x i) (Θ i) (he i)
    z (hv i hz') hte b d hmd (u y) v).trans (hfe z hz' d hm)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_potential_third_jets))

end DifferentialGeometry.PDE.RicciFlow
end
