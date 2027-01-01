/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartMetricOrders
import OriginalUniformContactSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # The uniform first derivative on the doubled balls -/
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

/-- Two metric orders and first derivatives for the actual
current metric on a fixed atlas. All constants precede the
potential, and the density need only satisfy the given bounds. -/
def nativeFirstBallDerivativeContract : Prop :=
  ∀ (h θ : DifferentialForm II M 2) (b : Frame), IsReal11 h → (∀ y, PosAt h y) →
    IsReal11 θ → (∀ y, PosAt θ y) → DifferentialForm.exteriorDerivative θ = 0 →
    ∀ {N : ℕ} (x : Fin N → M) (r : Fin N → ℝ),
    let c := fun i => chartAt E (x i)
    let U := fun i => Metric.ball (c i (x i)) (r i)
    let V := fun i => Metric.closedBall (c i (x i)) (2 * r i)
    let p := fun i => ((c i).symm : E → M)
    (∀ i, 0 < r i ∧ Metric.closedBall (c i (x i)) (3 * r i) ⊆ (c i).target) →
    (∀ y : M, ∃ i z, z ∈ U i ∧ p i z = y) →
    ∀ β S : ℝ, 0 < β → 0 < S →
    ∃ D : ℝ, 1 ≤ D ∧ (∀ i, ‖b i‖ ≤ D) ∧ ∀ u : Sc,
      let Ω := θ + manifoldDdc (canonicalRealTangentJ (E := E) (M := M)) u u.contMDiff
      IsReal11 Ω → (∀ y, PosAt Ω y) →
      let G := volumeRatio Ω h
      (∀ y, β ≤ G y) → nativeCoverJets U p G S →
      ∀ i, let g := fun z a d => DifferentialForm.chartPullback (c i) Ω z ![a, Complex.I • d]
      ∀ z ∈ V i, (∀ a, ‖a‖ ^ 2 ≤ D * g z a a ∧ g z a a ≤ D * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => g q a d) z v| ≤ D

omit [Nontrivial E] [CompactSpace M] [ConnectedSpace M] [T2Space M] in
private theorem local_first_estimate (x : M) (b : Frame) (r : ℝ) (hr : 0 < r)
    (hs : Metric.closedBall (chartAt E x x) (3 * r) ⊆ (chartAt E x).target)
    (θ : DifferentialForm II M 2) (htp : ∀ y, PosAt θ y) (C L : ℝ)
    (hc : 1 ≤ C) (hl : 0 ≤ L) :
    let c := chartAt E x
    ∀ᶠ D : ℝ in atTop, ∀ Ω : DifferentialForm II M 2, IsReal11 Ω → (∀ y, PosAt Ω y) →
      DifferentialForm.exteriorDerivative Ω = 0 →
      let g := fun z a d => DifferentialForm.chartPullback c Ω z ![a, Complex.I • d]
      let W := fun z => Matrix.of fun i j => g z (b i) (b j)
      nativeJetBound (Metric.ball (c x) (3 * r)) L 3
        (fun z => Real.log (Real.sqrt (W z).det)) →
      (∀ (y : M) (w : TangentSpace II y),
        let J := canonicalRealTangentJ (E := E) (M := M)
        θ y ![w, J y w] ≤ C * Ω y ![w, J y w] ∧
          Ω y ![w, J y w] ≤ C * θ y ![w, J y w]) →
      ∀ z ∈ Metric.closedBall (c x) (2 * r),
        (∀ a, ‖a‖ ^ 2 ≤ D * g z a a ∧ g z a a ≤ D * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => g q a d) z v| ≤ D := by
  intro c
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let V := Metric.closedBall (c x) (5 * r / 2)
  let U := Metric.ball (c x) (3 * r)
  have hk : IsCompact V := isCompact_closedBall _ _
  have hv : V ⊆ U := Metric.closedBall_subset_ball (by linarith)
  have hu : U ⊆ c.target := Metric.ball_subset_closedBall.trans hs
  let ρ : ContDiffBump (c x) := ⟨2 * r, 5 * r / 2, by positivity, by linarith⟩
  have hi (z : E) (_ : z ∈ V) (hn : ρ z ≠ 0) : V ∈ 𝓝 z :=
    Metric.closedBall_mem_nhds_of_mem (lt_of_not_ge fun h => hn (ρ.zero_of_le_dist h))
  have horder := native_chart_metric_orders x V θ C hk (hv.trans hu) htp hc
  obtain ⟨R, hR, hb, h₁⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_all.mpr fun i => eventually_ge_atTop ‖b i‖).and horder)).exists
  obtain ⟨D, _, hD⟩ := native_chart_cutoff_derivative x b V U ρ R L hk Metric.isOpen_ball
    hv hu (fun _ _ => ρ.contDiffAt) hi hR hl hb
  filter_upwards [eventually_ge_atTop D, horder] with K hK h₂
  intro Ω ho hp hclosed g W hjet hcomp z hz
  have hz' : z ∈ V := Metric.closedBall_subset_closedBall (by linarith : 2*r ≤ 5*r/2) hz
  refine ⟨h₂ Ω hcomp z hz', ?_⟩
  intro a d v ha hd hv'
  have h := hD Ω ho hp hclosed hjet (h₁ Ω hcomp) z hz' a d v ha hd hv'
  rw [ρ.one_of_mem_closedBall hz, one_mul] at h
  exact h.trans hK

/-- Choose all constants on the finite atlas before selecting
the potential. The log volume and metric orders come from the
same density floor and the jets on the original covering balls. -/
theorem native_first_ball_derivative : nativeFirstBallDerivativeContract (E := E) (M := M) := by
  intro h θ b hh hhp ht htp hc N x r c U V p hr hcov β S hβ hs
  obtain ⟨C, hC, hord⟩ := native_density_ellipticity h θ hh hhp ht htp hc x r hr hcov β S hβ hs
  obtain ⟨L, hL, hf⟩ := native_chart_forcing h b hh hhp x r hr hcov β S hβ hs
  obtain ⟨D, hD, hb, hl⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_all.mpr fun i => eventually_ge_atTop ‖b i‖).and
      (eventually_all.mpr fun i => local_first_estimate (x i) b (r i) (hr i).1 (hr i).2
        θ htp C L hC hL))).exists
  refine ⟨D, hD, hb, ?_⟩
  intro u Ω ho hop G hfloor hjet i
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  exact hl i Ω ho hop hclosed (hf Ω ho hop hfloor hjet i).1
    (hord u ho hop hfloor hjet).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_first_ball_derivative))

end DifferentialGeometry.PDE.RicciFlow
end
