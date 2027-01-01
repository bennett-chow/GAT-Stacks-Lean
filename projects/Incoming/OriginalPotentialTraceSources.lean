/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialTrace
import OriginalJetAbsorptionSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The actual potential in the interior chart norm -/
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

/-- Only the original density floor and jet bound are assumed
besides the fixed geometry. One may center at any point. -/
def nativePotentialJetsContract : Prop :=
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
      ∀ y : M, ∀ i, nativeJetBound (O i) L 2 (fun z => u (p i z) - u y)

/-- Apply the scalar estimate with the actual pulled back metric,
using the oscillation for the centered scalar supremum. -/
theorem native_potential_jets : nativePotentialJetsContract (E := E) (M := M) := by
  intro h θ hh hp ht htp hc N x r s c U O p hr hcov hs β S hβ hS
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let V := fun i => Metric.ball (c i (x i)) (2 * r i)
  have hk (i) : IsCompact (closure (V i)) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure Metric.closure_ball_subset_closedBall
  have hsub (i) : closure (V i) ⊆ (c i).target := Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith [(hr i).1] : 2 * r i ≤ 3 * r i)).trans
      (hr i).2)
  have hv (i) : V i ⊆ (c i).target := subset_closure.trans (hsub i)
  choose Θ he hpos _hconn using fun i => native_chart_connection θ ht htp hc (x i)
  obtain ⟨K, hK, hΘ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (native_compact_jets 0 V Θ (fun _ => Metric.isOpen_ball) hk
      (fun i z hz => ((hpos i).2 z (hsub i hz)).1))).exists
  obtain ⟨C, hC, hosc⟩ := native_density_ellipticity h θ hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ (Module.finBasis ℝ E)
    hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨B, _, hsource⟩ := native_potential_trace E R K hR hK
  obtain ⟨L, hL, hl⟩ := native_atlas_schauder x r s hr hcov hs R hR
  have hb : 1 ≤ max C B := hC.trans (le_max_left _ _)
  refine ⟨L * max C B, one_le_mul_of_one_le_of_one_le hL hb, ?_⟩
  intro u Ω ho hop D hd hj y
  have hos := (hosc u ho hop hd hj).1
  have hs' (w) : ‖u w - u y‖ ≤ max C B := by
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith only [hos y w], hos w y⟩).trans (le_max_left _ _)
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  refine hl (fun w => u w - u y) (max C B) (zero_lt_one.trans_le hb) hs' ?_
  intro i
  have hdd (z) (hz : z ∈ V i) := native_chart_ddc (x i) u z (hv i hz)
  refine ⟨fun z hz => (hdd z hz).1.sub contDiffAt_const, ?_⟩
  obtain ⟨G, hg, hg', _⟩ := native_chart_connection Ω ho hop hclosed (x i)
  have hf := (native_chart_trace Ω ho hop hclosed (x i) G hg).1
  have hG (z) (hz : z ∈ V i) :
      (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
      ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
        |fderiv ℝ (fun q => G q a d) z v| ≤ R := by
    simp only [hg]
    exact hfirst u ho hop hd hj i z (Metric.ball_subset_closedBall hz)
  have hline (z) (hz : z ∈ V i) (v : E) : G z v v = Θ i z v v +
      (fderiv ℝ (fderiv ℝ (u ∘ p i)) z v v +
        fderiv ℝ (fderiv ℝ (u ∘ p i)) z (Complex.I • v) (Complex.I • v)) / 2 := by
    rw [hg, he]
    exact congrArg (fun t : ℝ => DifferentialForm.chartPullback (c i) θ z
      ![v, Complex.I • v] + t) ((hdd z hz).2 v)
  obtain ⟨f, hfb, hfe⟩ := hsource _ (V i) G hg' hf (hv i) (convex_ball _ _) hG
    (Θ i) (u ∘ p i) ⟨(hΘ i).2.1, (hΘ i).2.2⟩ hline
  refine ⟨G, f, hg', hf, hG, ?_, fun z hz d hd' => hfe z hz d hd' (u y)⟩
  exact ⟨fun z hz => (hfb.1 z hz).trans (le_max_right _ _),
    fun z hz w hw => (hfb.2 z hz w hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_potential_jets))

end DifferentialGeometry.PDE.RicciFlow
end
