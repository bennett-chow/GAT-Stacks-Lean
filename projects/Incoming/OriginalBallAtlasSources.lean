/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallAtlas
import OriginalCompactJetsSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Actual holomorphic chart frames -/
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

/-- A priori bounds on the ordinary coordinate pullbacks. These
involve no extraneous tangent trivialization or chosen frames on M. -/
def nativePoissonBallEstimates (h θ : DifferentialForm II M 2) (B : Sc) (e : Frame) : Prop :=
  ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let p := fun i => (c i).symm
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    let J := canonicalRealTangentJ (E := E) (M := M)
    let A := volumeRatio θ h
    let V := fun w : Sc => manifoldDdc J w w.contMDiff
    let W := fun (η : DifferentialForm II M 2) (i : Fin N) (z : E) =>
      Matrix.of fun j k => DifferentialForm.chartPullback (c i) η z ![e j, Complex.I • e k]
    ∀ β S : ℝ, 0 < β → 0 < S → ∃ L : ℝ, ∀ u : Sc,
      let Ω := θ + V u
      ∀ (ho : IsReal11 Ω) (hop : ∀ x, PosAt Ω x),
      let G := volumeRatio Ω h
      let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho hop
      let ν := riemannianVolumeMeasure II M g
      (∀ y, β ≤ G y) → nativeCoverJets U (fun i => (p i : E → M)) G S →
      ∀ w : Sc, (∫ y, w y ∂ν) = 0 →
        (∀ y, ΔG g w y = 2 * (B y - A y) / G y) →
        ∀ i, nativeJetBound (U i) L 3 (W Ω i) ∧ nativeJetBound (U i) L 3 (W (V w) i)

/-- Reduce the step predicate to the analytic estimates in
genuine charts of the given compact complex manifold. -/
def nativeBallStepContract (h θ : DifferentialForm II M 2) (B : Sc) (e : Frame) : Prop :=
  IsReal11 h → (∀ y, PosAt h y) → IsReal11 θ → (∀ y, PosAt θ y) → (∀ y, 0 < B y) →
  nativePoissonBallEstimates h θ B e → nativePoissonStepControl h θ B

open private jet_congr from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open IsManifold
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)

omit [Nontrivial E] [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem chart_frames (x : M) (e : Frame) :
    ∃ b : E → Frame, ∀ z ∈ (chartAt E x).target, ∀ j,
      b z j = mfderiv II II (chartAt E x).symm z (e j) := by
  classical
  let c := chartAt E x
  have hc : c.MDifferentiable II II := mdifferentiable_chart x
  let T (z : E) (hz : z ∈ c.target) : E ≃ₗ[ℝ] E := (hc.symm.mfderiv hz).toLinearEquiv
  refine ⟨fun z => if hz : z ∈ c.target then e.map (T z hz) else e, ?_⟩
  intro z hz j
  dsimp only
  rw [dite_eq_left (show z ∈ c.target from hz), Module.Basis.map_apply]
  rfl

omit [Nontrivial E] [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem chart_gram_eq (x : M) (e : Frame) (b : E → Frame)
    (hb : ∀ z ∈ (chartAt E x).target, ∀ j,
      b z j = mfderiv II II (chartAt E x).symm z (e j))
    (η : DifferentialForm II M 2) (z : E) (hz : z ∈ (chartAt E x).target) :
    gram (b z) (η ((chartAt E x).symm z)) (JJ ((chartAt E x).symm z)) =
      Matrix.of (fun j k =>
        DifferentialForm.chartPullback (chartAt E x) η z ![e j, Complex.I • e k]) := by
  let c := chartAt E x
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M := chart_mem_maximalAtlas x
  ext j k
  rw [gram_apply (V := E) (b z) (η (c.symm z)) (JJ (c.symm z)), Matrix.of_apply,
    hb z hz j, hb z hz k]
  have hj : JJ (c.symm z) (mfderiv II II c.symm z (e k)) =
      mfderiv II II c.symm z (Complex.I • e k) :=
    ComplexManifold.PotentialCurrent.canonicalJ_mfderiv_symm hc hz (e k)
  change η (c.symm z) ![mfderiv II II c.symm z (e j),
    JJ (c.symm z) (mfderiv II II c.symm z (e k))] =
      η (c.symm z) (fun i => mfderiv II II c.symm z (![e j, Complex.I • e k] i))
  rw [hj]
  apply congrArg (η (c.symm z))
  funext i
  fin_cases i <;> rfl

omit [Nontrivial E] [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem chart_matrix_smooth (x : M) (e : Frame) (η : DifferentialForm II M 2)
    (z : E) (hz : z ∈ (chartAt E x).target) :
    ContDiffAt ℝ ∞ (fun y => Matrix.of (fun j k =>
      DifferentialForm.chartPullback (chartAt E x) η y ![e j, Complex.I • e k])) z := by
  let c := chartAt E x
  have hc : c ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas x
  have hs := contMDiffOn_symm_of_mem_maximalAtlas hc
  have hd := (DifferentialForm.contDiffOn_chartPullback c hs η).contDiffAt
    (c.open_target.mem_nhds hz)
  refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k => ?_
  exact (ContinuousAlternatingMap.apply ℝ E ℝ ![e j, Complex.I • e k]).contDiff.contDiffAt.comp
    z hd

omit [ConnectedSpace M] in
/-- Only estimates for the genuine coordinate matrices on the ball cover remain. -/
theorem native_ball_step (h θ : DifferentialForm II M 2) (B : Sc) (e : Frame) :
    nativeBallStepContract h θ B e := by
  intro hh hhp ht htp hb hest
  obtain ⟨N, x, r, hr, hcov⟩ := native_ball_atlas E M
  let c (i : Fin N) := chartAt E (x i)
  let U (i : Fin N) := Metric.ball (c i (x i)) (r i)
  let p (i : Fin N) := ((c i).symm : E → M)
  have hu : ∀ i, IsOpen (U i) := fun _ => Metric.isOpen_ball
  have hk (i) : IsCompact (closure (U i)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hsub (i) : closure (U i) ⊆ (c i).target := by
    refine Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall ?_).trans (hr i).2)
    linarith only [(hr i).1]
  choose b hfr using fun i => chart_frames (x i) e
  refine native_fixed_chart_control h θ B hh hhp ht htp hb U p b hu hk hcov ?_ ?_ ?_
  · intro i y hy
    have hc : c i ∈ maximalAtlas II ∞ M := chart_mem_maximalAtlas _
    have hs := contMDiffAt_symm_of_mem_maximalAtlas hc (hsub i hy)
    exact contMDiffAt_iff_contDiffAt.mp (B.contMDiff.contMDiffAt.comp y hs)
  · intro η i y hy
    refine (chart_matrix_smooth (x i) e η y (hsub i hy)).congr_of_eventuallyEq ?_
    filter_upwards [(c i).open_target.mem_nhds (hsub i hy)] with z hz
    exact chart_gram_eq (x i) e (b i) (hfr i) η z hz
  · intro β S hβ hS
    obtain ⟨L, hL⟩ := hest x r hr hcov β S hβ hS
    refine ⟨L, ?_⟩
    intro u Ω ho hop G g ν hlo hg w hw hΔ i
    obtain ⟨h₁, h₂⟩ := hL u ho hop hlo hg w hw hΔ i
    refine ⟨jet_congr (hu i) h₁ ?_, jet_congr (hu i) h₂ ?_⟩
    · intro z hz
      exact (chart_gram_eq (x i) e (b i) (hfr i) Ω z (hsub i (subset_closure hz))).symm
    · intro z hz
      exact (chart_gram_eq (x i) e (b i) (hfr i) _ z (hsub i (subset_closure hz))).symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_ball_step))

end DifferentialGeometry.PDE.RicciFlow
end
