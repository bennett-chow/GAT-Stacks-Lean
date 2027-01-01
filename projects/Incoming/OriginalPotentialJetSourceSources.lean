/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialJetSource
import OriginalLinearDirectionSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The fifth jet of the actual centered potential -/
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

/-- Raise the actual third jet to order five without changing
any geometric or density assumptions. -/
def nativePotentialFifthJetsContract : Prop :=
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
      ∀ y : M, ∀ i, nativeJetBound (O i) L 5 (fun z => u (p i z) - u y)

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

omit [Nontrivial E] [FiniteDimensional ℂ E] in
private theorem jet_lower {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {A : ℝ} {f : E → F} {k m : ℕ} (h : k ≤ m)
    (hj : nativeJetBound U A m f) : nativeJetBound U A k f := by
  induction h with
  | refl => exact hj
  | step _ ih => exact ih hj.1

private def potential_order (h θ : DifferentialForm II M 2) {N : ℕ} (x : Fin N → M)
    (r : Fin N → ℝ) (β S : ℝ) (k : ℕ) : Prop :=
  ∀ s : Fin N → ℝ,
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let O := fun i => Metric.ball (c i (x i)) (s i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, r i ≤ s i ∧ s i < 2 * r i) →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ u : Sc,
      let Ω := θ + manifoldDdc (canonicalRealTangentJ (E := E) (M := M)) u u.contMDiff
      IsReal11 Ω → (∀ y, PosAt Ω y) →
      let G := volumeRatio Ω h
      (∀ y, β ≤ G y) → nativeCoverJets U p G S →
      ∀ y : M, ∀ i, nativeJetBound (O i) L k (fun z => u (p i z) - u y)

private theorem raise_order (h θ : DifferentialForm II M 2) (hh : IsReal11 h)
    (hp : ∀ y, PosAt h y) (ht : IsReal11 θ) (htp : ∀ y, PosAt θ y)
    (hc : DifferentialForm.exteriorDerivative θ = 0) {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ)
    (β S : ℝ) (hβ : 0 < β) (hS : 0 < S) (k : ℕ) (hk : k + 1 ≤ 3) :
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    potential_order h θ x r β S (k + 2) → potential_order h θ x r β S (k + 3) := by
  intro c U p hr hcov hprev s _ _ O _ hs
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let t := fun i => (s i + 2 * r i) / 2
  let V := fun i => Metric.ball (c i (x i)) (t i)
  have ht' (i) : r i ≤ t i ∧ t i < 2 * r i := by
    unfold t
    constructor <;> linarith [(hs i).1, (hs i).2]
  have hO (i) : closure (O i) ⊆ V i := Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (show s i < t i by unfold t; linarith [(hs i).2]))
  have hsub (i) : t i ≤ 3 * r i := by linarith [(ht' i).2, (hr i).1]
  have hV (i) : closure (V i) ⊆ (c i).target := Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (hsub i)).trans (hr i).2)
  have hv (i) : V i ⊆ (c i).target := subset_closure.trans (hV i)
  have hcompact (p : E) (a : ℝ) : IsCompact (closure (Metric.ball p a)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  choose Θ he hpos _hconn using fun i => native_chart_connection θ ht htp hc (x i)
  obtain ⟨D, hΘ⟩ := (native_compact_jets (k + 1) V Θ (fun _ => Metric.isOpen_ball)
    (fun _ => hcompact _ _) (fun i z hz => ((hpos i).2 z (hV i hz)).1)).exists
  let b := Module.finBasis ℝ E
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ b
    hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨J, _, hL⟩ := native_chart_forcing h b hh hp x r hr hcov β S hβ hS
  obtain ⟨C, hC, hprev'⟩ := hprev t ht'
  let K := max C (max D J)
  have hkC : C ≤ K := le_max_left _ _
  have hkD : D ≤ K := (le_max_left D J).trans (le_max_right _ _)
  have hkJ : J ≤ K := (le_max_right D J).trans (le_max_right _ _)
  obtain ⟨B, hB, hsource⟩ := native_potential_jet_source E k R K hR (hC.trans hkC)
  choose A _ha hA using fun i => native_higher_schauder E (V i) (O i) Metric.isOpen_ball
    (convex_ball _ _) (hcompact _ _) (hO i) k R B hR ((hC.trans hkC).trans hB)
  obtain ⟨P, hP, ha⟩ := ((eventually_ge_atTop C).and
    (eventually_all.mpr fun i => eventually_ge_atTop (A i))).exists
  refine ⟨P, hC.trans hP, ?_⟩
  intro u Ω ho hop Z hd hj y i
  let w := fun z => u (p i z) - u y
  have hw : nativeJetBound (V i) C (k + 2) w := hprev' u ho hop hd hj y i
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
    exact hfirst u ho hop hd hj i z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (ht' i).2.le hz))
  let W := fun z => Matrix.of fun j l =>
    DifferentialForm.chartPullback (c i) Ω z ![b j, Complex.I • b l]
  let L := fun z => Real.log (Real.sqrt (W z).det)
  have hl : nativeJetBound (V i) J (k + 1) L := native_jet_restrict
    (Metric.ball_subset_ball (hsub i)) (jet_lower hk (hL Ω ho hop hd hj i).1)
  have hline (z) (hz : z ∈ V i) (v : E) : G z v v = Θ i z v v +
      (fderiv ℝ (fderiv ℝ w) z v v +
        fderiv ℝ (fderiv ℝ w) z (Complex.I • v) (Complex.I • v)) / 2 := by
    have hu : fderiv ℝ w = fderiv ℝ (u ∘ p i) := funext fun _ => fderiv_sub_const (u y)
    rw [hu, hg, he]
    exact congrArg (fun t : ℝ => DifferentialForm.chartPullback (c i) θ z
      ![v, Complex.I • v] + t) ((native_chart_ddc (x i) u z (hv i hz)).2 v)
  obtain ⟨Q, hQ, hframe, hs'⟩ := hsource (V i) G (Θ i) w L Metric.isOpen_ball
    (fun z hz => (hg'.2 z (hv i hz)).1) (fun z hz v => ((hG z hz).1 v).1)
    (fun z hz => hg'.1.2.2.1 z (hv i hz)) (fun z hz => (hpos i).1.2.2.1 z (hv i hz))
    hline (jet_mono hw hkC) (jet_mono (hΘ i) hkD) (jet_mono hl hkJ)
  refine ⟨jet_mono (native_jet_restrict (subset_closure.trans (hO i)) hw) hP, ?_⟩
  intro v h₁
  refine jet_mono (hA i _ G hg' hf (hv i) hG Q _ _ hframe hQ
    (jet_mono (hw.2 v h₁) (hkC.trans hB)) (hs' v h₁) ?_) (ha i)
  intro z hz
  obtain ⟨d, hm⟩ := hf z (hv i hz)
  have hmd : Matrix.of (fun j l => DifferentialForm.chartPullback (c i) Ω z
      ![d j, Complex.I • d l]) = 1 := by simpa only [hg] using hm
  have hte := ((hpos i).2 z (hv i hz)).1.differentiableAt (by simp)
  have hdir := native_chart_potential_direction θ u ho hop hc (x i) (Θ i) (he i)
    z (hv i hz) hte b d hmd (u y) v
  rw [hframe z hz d hm]
  simpa [nativeFrozenTraceMap, nativeMetricTrace] using hdir

/-- Two applications, each with its own strict interior margin.
The order of the chart log volume used in the last step is three. -/
theorem native_potential_fifth_jets : nativePotentialFifthJetsContract (E := E) (M := M) := by
  intro h θ hh hp ht htp hc N x r s c U O p hr hcov hs β S hβ hS
  have h₃ : potential_order h θ x r β S 3 :=
    fun t ht' => native_potential_third_jets h θ hh hp ht htp hc x r t hr hcov ht' β S hβ hS
  have h₄ := raise_order h θ hh hp ht htp hc x r β S hβ hS 1 (by decide) hr hcov h₃
  exact raise_order h θ hh hp ht htp hc x r β S hβ hS 2 (by decide) hr hcov h₄ s hs

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_potential_fifth_jets))

end DifferentialGeometry.PDE.RicciFlow
end
