/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGramJets
import OriginalPotentialJetSourceSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Matrix jets for the current form and the variation -/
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

local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

/-- The metric and coefficient need only the density bounds.
The last estimate is a separate implication for any scalar w. -/
def nativeThirdMatrixJetsContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2) (b : Frame), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ {N : ℕ} (x : Fin N → M) (r s : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let O := fun i => Metric.ball (c i (x i)) (s i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    (∀ i, r i ≤ s i ∧ s i < 2 * r i) →
    let V := fun w : Sc => manifoldDdc JJ w w.contMDiff
    let W := fun (η : DifferentialForm II M 2) (i : Fin N) (z : E) =>
      Matrix.of fun j k => DifferentialForm.chartPullback (c i) η z ![b j, Complex.I • b k]
    ∀ β S : ℝ, 0 < β → 0 < S →
    ∃ L : ℝ, 1 ≤ L ∧
      (∀ u : Sc, let Ω := θ + V u
        IsReal11 Ω → (∀ y, PosAt Ω y) →
        let G := volumeRatio Ω h
        (∀ y, β ≤ G y) → nativeCoverJets U p G S →
        ∀ i, nativeJetBound (O i) L 3 (W Ω i) ∧
          ∃ Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ, nativeJetBound (O i) L 3 Q ∧
            ∀ z ∈ O i, ∀ d : Frame, Matrix.of (fun j k =>
              DifferentialForm.chartPullback (c i) Ω z ![d j, Complex.I • d k]) = 1 →
              Q z = nativeFrozenTraceMap d) ∧
      ∀ (i : Fin N) (A : ℝ), 0 ≤ A → ∀ w : Sc, nativeJetBound (O i) A 5 (w ∘ p i) →
        nativeJetBound (O i) (L * A) 3 (W (V w) i)

open IsManifold
open private chart_twist from OriginalKahlerConnectionSources
open private constant_jets from RicciFlow.Geometry.Flow.RicciFlow.NativeTraceJets
open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

omit [Nontrivial E] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem variation_jets (x : M) (O : Set E) (hO : IsOpen O)
    (hs : O ⊆ (chartAt E x).target) (A : ℝ) (ha : 0 ≤ A) (w : Sc)
    (hw : nativeJetBound O A 5 (w ∘ (chartAt E x).symm)) :
    let α := DifferentialForm.chartPullback (chartAt E x) (manifoldDdc JJ w w.contMDiff)
    nativeJetBound O A 3 (fun z => chart_twist (α z)) := by
  intro α
  let c := chartAt E x
  let η := manifoldDdc JJ w w.contMDiff
  have hc : DifferentialForm.exteriorDerivative η = 0 := DifferentialForm.exteriorDerivative_sq _
  have hsym := (native_chart_swap η (isReal11_manifoldDdc w.contMDiff) hc x).1.2.2.1
  have hr : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have hd (z) (hz : z ∈ O) : ContDiffAt ℝ ∞ α z :=
    (DifferentialForm.contDiffOn_chartPullback c
      (contMDiffOn_symm_of_mem_maximalAtlas hr) η).contDiffAt (c.open_target.mem_nhds (hs hz))
  have hzero := constant_jets hO le_rfl 3 (0 : E →L[ℝ] E →L[ℝ] ℝ) (norm_zero).le
  have h := native_metric_jet_lift E O (fun z => chart_twist (α z)) (fun _ => 0)
    (w ∘ c.symm) hO
    (fun z hz => (chart_twist (E := E)).contDiff.contDiffAt.comp z (hd z hz))
    (fun z hz => hsym z (hs hz)) (fun _ _ _ _ => rfl)
    (fun z hz v => by
      rw [zero_apply, zero_apply, zero_add]
      exact (native_chart_ddc x w z (hs hz)).2 v)
    3 A 0 ha le_rfl hw hzero
  rwa [zero_add] at h

/-- The matrix and trace are controlled before w is chosen.
The same basis gives a linear estimate for its ddᶜ matrix. -/
theorem native_third_matrix_jets : nativeThirdMatrixJetsContract (E := E) (M := M) := by
  intro h θ b hh hp ht htp hc N x r s c U O p hr hcov hs V W β S hβ hS
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hk (i) : IsCompact (closure (O i)) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hsub (i) : closure (O i) ⊆ (c i).target := Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall
      (by linarith [(hr i).1, (hs i).2] : s i ≤ 3 * r i)).trans (hr i).2)
  have hv (i) : O i ⊆ (c i).target := subset_closure.trans (hsub i)
  choose Θ he hpos _hconn using fun i => native_chart_connection θ ht htp hc (x i)
  obtain ⟨K, hK, hΘ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (native_compact_jets 3 O Θ (fun _ => Metric.isOpen_ball) hk
      (fun i z hz => ((hpos i).2 z (hsub i hz)).1))).exists
  obtain ⟨C, hC, hfifth⟩ := native_potential_fifth_jets h θ hh hp ht htp hc x r s hr hcov hs
    β S hβ hS
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ b hh hp ht htp hc
    x r hr hcov β S hβ hS
  obtain ⟨D, hD, hmat⟩ := native_gram_jets E b
  obtain ⟨B, _, htrace⟩ := native_trace_jets E 3 R (K + C) hR (by linarith)
  obtain ⟨L, hdl, hbl, hml⟩ := ((eventually_ge_atTop D).and
    ((eventually_ge_atTop B).and (eventually_ge_atTop (D * (K + C))))).exists
  refine ⟨L, hD.trans hdl, ?_, ?_⟩
  · intro u Ω ho hop Z hd hj i
    have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
      unfold Ω V manifoldDdc
      rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
        zero_add]
    obtain ⟨g, hg, hg', _⟩ := native_chart_connection Ω ho hop hclosed (x i)
    have hsym := fun z hz => hg'.1.2.2.1 z (hv i hz)
    have hm : nativeJetBound (O i) (K + C) 3 g := by
      refine native_metric_jet_lift E (O i) g (Θ i) (fun z => u (p i z) - u (x i))
        Metric.isOpen_ball (fun z hz => (hg'.2 z (hv i hz)).1)
        hsym (fun z hz => (hpos i).1.2.2.1 z (hv i hz))
        ?_ 3 C K (zero_le_one.trans hC) (zero_le_one.trans hK)
        (hfifth u ho hop hd hj (x i) i) (hΘ i)
      intro z hz v
      have hu : fderiv ℝ (fun q => u (p i q) - u (x i)) = fderiv ℝ (u ∘ p i) :=
        funext fun _ => fderiv_sub_const (u (x i))
      rw [hu, hg, he]
      exact congrArg (fun t : ℝ => DifferentialForm.chartPullback (c i) θ z
        ![v, Complex.I • v] + t) ((native_chart_ddc (x i) u z (hv i hz)).2 v)
    have hel (z) (hz : z ∈ O i) (a : E) : ‖a‖ ^ 2 ≤ R * g z a a := by
      rw [hg]
      exact ((hfirst u ho hop hd hj i z
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (hs i).2.le hz))).1 a).1
    obtain ⟨Q, hQ, heq⟩ := htrace (O i) g Metric.isOpen_ball hm hel hsym
    refine ⟨?_, Q, jet_mono hQ hbl, ?_⟩
    · have hj' := hmat (O i) 3 (K + C) g Metric.isOpen_ball hm
      simp only [hg] at hj'
      exact jet_mono hj' hml
    intro z hz d hdd
    exact heq z hz d (by simpa only [hg] using hdd)
  intro i A ha w hw
  have hj := variation_jets (x i) (O i) Metric.isOpen_ball (hv i) A ha w hw
  exact jet_mono (hmat (O i) 3 A _ Metric.isOpen_ball hj) (mul_le_mul_of_nonneg_right hdl ha)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_third_matrix_jets))

end DifferentialGeometry.PDE.RicciFlow
end
