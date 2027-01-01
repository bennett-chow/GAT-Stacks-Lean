/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMeanAbsorption
import OriginalPoissonEnergySources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Uniform second jets of the Poisson velocity -/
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

/-- The mean uses the physical metric of the current form.
A single bound precedes both the form and its velocity. -/
def nativeVelocitySecondJetsContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2) (B : Sc), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ {N : ℕ} (x : Fin N → M) (r s : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let O := fun i => Metric.ball (c i (x i)) (s i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    (∀ i, r i ≤ s i ∧ s i < 2 * r i) →
    let A := volumeRatio θ h
    ∀ β S : ℝ, 0 < β → 0 < S → ∃ C : ℝ, 1 ≤ C ∧ ∀ u : Sc,
      let Ω := θ + manifoldDdc JJ u u.contMDiff
      ∀ (ho : IsReal11 Ω) (hop : ∀ y, PosAt Ω y),
      let G := volumeRatio Ω h
      let g := metricOfPositiveReal11Form JJ Ω canonicalRealTangentJ_sq ho hop
      (∀ y, β ≤ G y) → nativeCoverJets U p G S →
      ∀ w : Sc, (∫ y, w y ∂riemannianVolumeMeasure II M g) = 0 →
        (∀ y, ΔG g w y = 2 * (B y - A y) / G y) →
        (∀ y, ‖w y‖ ≤ C) ∧ ∀ i, nativeJetBound (O i) C 2 (w ∘ p i)

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Normalize with the actual evolving mean, use the fixed volume
to exclude large slopes, and retain a margin for the interior jets. -/
theorem native_velocity_second_jets : nativeVelocitySecondJetsContract (E := E) (M := M) := by
  intro h θ B hh hp ht htp hc N x r s c U O p hr hcov hs A β S hβ hS
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let q := metricOfPositiveReal11Form JJ h canonicalRealTangentJ_sq hh hp
  let μ := riemannianVolumeMeasure II M q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure q
  let K := fun i => Metric.closedBall (c i (x i)) (r i)
  let t := fun i => (s i + 2 * r i) / 2
  let Y := fun i => Metric.ball (c i (x i)) (t i)
  let V := fun i => Metric.ball (c i (x i)) (2 * r i)
  have ht' (i) : r i ≤ t i ∧ t i < 2 * r i := by
    unfold t
    constructor <;> linarith [(hs i).1, (hs i).2]
  have hO (i) : O i ⊆ Y i :=
    Metric.ball_subset_ball (show s i ≤ t i by unfold t; linarith [(hs i).2])
  have hk (i) : K i ⊆ Y i :=
    Metric.closedBall_subset_ball (by unfold t; linarith [(hs i).1, (hs i).2])
  have hy (i) : Y i ⊆ V i := Metric.ball_subset_ball (ht' i).2.le
  have hv (i) : V i ⊆ (c i).target := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith [(hr i).1] : 2 * r i ≤ 3 * r i)).trans
      (hr i).2)
  obtain ⟨D, hD, hsource⟩ := native_velocity_source_jets h θ B hh hp ht htp x r hr hcov β S hβ hS
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ (Module.finBasis ℝ E)
    hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨L, hL, hsch⟩ := native_atlas_schauder x r t hr hcov ht' R hR
  obtain ⟨P, hP, henergy⟩ := native_velocity_energy h θ B hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨a, ha, hmean⟩ := native_chart_mean_bound E M (fun i => c i (x i)) r p
    (fun i => (hr i).1) hcov
  have he : 0 < 1 / 2 / a := by have := zero_lt_one.trans_le ha; positivity
  choose J _hJ hslope using fun i =>
    native_local_energy_slope E M μ (K i) (Y i) (p i) (isCompact_closedBall _ _)
      Metric.isOpen_ball (hk i) (fun _ hw hsub => (c i).symm.isOpen_image_of_subset_source
        hw (hsub.trans ((hy i).trans (hv i)))) L P (1 / 2 / a) hL hP he
  obtain ⟨C, hC, hbound⟩ := native_mean_absorption E M U Y p
    (fun i => Metric.ball_subset_closedBall.trans (hk i)) a D L J ha hD hL
  refine ⟨C, hC, ?_⟩
  intro u Ω ho hop G g hlo hj w hw hΔ
  let ν := riemannianVolumeMeasure II M g
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hn : 0 < ν.real univ := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero ν univ_nonempty)
    (measure_ne_top _ _)
  have hi : Integrable (fun y => w y) ν :=
    w.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  have hs' (X : ℝ) (hd : D ≤ X) (hx : ∀ y, ‖w y‖ ≤ X) :
      ∀ i, nativeJetBound (Y i) (L * X) 2 (w ∘ p i) := by
    refine hsch w X (zero_lt_one.trans_le (hD.trans hd)) hx ?_
    intro i
    obtain ⟨T, hg, hg', _⟩ := native_chart_connection Ω ho hop hclosed (x i)
    have hf := (native_chart_trace Ω ho hop hclosed (x i) T hg).1
    have hF := jet_mono (hsource G hlo hj i) hd
    refine ⟨fun z hz => (native_chart_ddc (x i) w z (hv i hz)).1,
      T, fun z => -(2 * (B (p i z) - A (p i z)) / G (p i z)), hg', hf, ?_,
      ⟨hF.1.1.1.2.1, hF.1.1.1.2.2⟩, ?_⟩
    · intro z hz
      simp only [hg]
      exact hfirst u ho hop hlo hj i z (Metric.ball_subset_closedBall hz)
    intro z hz d hm
    exact (native_chart_laplacian Ω ho hop hclosed w (x i) z (hv i hz) d
      (by simpa only [hg] using hm)).trans (congrArg Neg.neg (hΔ (p i z)))
  have hb := hbound w w.contMDiff.continuous
    (fun d hd => hmean ν hn w d hd w.contMDiff.continuous hi hw) hs' (by
      intro X _ hx i hjx hu
      obtain ⟨H, hi', hm, hE, hH⟩ := henergy u ho hop hlo hj w X hx hΔ
      intro z hz
      exact hslope i X H (w ∘ p i) hjx hi' hm hE hu (fun y h => hH i y (hy i h))
        z (Metric.ball_subset_closedBall hz))
  exact ⟨hb.1, fun i => native_jet_restrict (hO i) (hb.2 i)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_velocity_second_jets))

end DifferentialGeometry.PDE.RicciFlow
end
