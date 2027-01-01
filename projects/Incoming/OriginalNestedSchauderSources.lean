/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeNestedSchauder
import OriginalMeanAbsorptionSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Fixed-class finite Poisson steps and geometric Sobolev -/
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
def nativeVelocityFifthJetsContract : Prop :=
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
        ∀ i, nativeJetBound (O i) C 5 (w ∘ p i)

/-- No analytic step estimate is assumed for the fixed smooth class. -/
def nativeFixedPoissonControlContract (h θ : DifferentialForm II M 2) : Prop :=
  IsReal11 h → (∀ y, PosAt h y) → IsReal11 θ → (∀ y, PosAt θ y) →
  DifferentialForm.exteriorDerivative θ = 0 →
  ∀ B : Sc, (∀ y, 0 < B y) → nativePoissonStepControl h θ B

/-- The relative factors are independent of the number of steps. -/
def nativeFixedPoissonHalfContract (h θ : DifferentialForm II M 2) : Prop :=
  ∀ (hh : IsReal11 h) (hhp : ∀ x, PosAt h x),
  IsReal11 θ → (∀ x, PosAt θ x) → DifferentialForm.exteriorDerivative θ = 0 →
  let J := canonicalRealTangentJ (E := E) (M := M)
  let q := metricOfPositiveReal11Form J h canonicalRealTangentJ_sq hh hhp
  let μ := riemannianVolumeMeasure II M q
  ∀ B : Sc, (∀ x, 0 < B x) → (∫ x, B x ∂μ) = (∫ x, volumeRatio θ h x ∂μ) →
    ∃ u : Sc, (∀ x, u x ≤ 0) ∧ (∃ x, u x = 0) ∧
      let Ω := θ + manifoldDdc J u u.contMDiff
      (∀ x, PosAt Ω x) ∧
        ∀ x, B x / 2 ≤ volumeRatio Ω h x ∧ volumeRatio Ω h x ≤ 3 * B x / 2

variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : IsManifold 𝓘(ℝ, E) ∞ U := ComplexManifold.realIsManifold
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- One set of constants works before choosing the slice,
the physical test and the thickening. No auxiliary existence,
velocity or step bound is required as input. -/
def nativeFixedPoissonSobolevContract (h : DifferentialForm II M 2) (j : U → M) : Prop :=
  ∀ (hh : IsReal11 h) (hhp : ∀ x, PosAt h x),
  let J := canonicalRealTangentJ (E := E) (M := M)
  let g₀ := metricOfPositiveReal11Form J h canonicalRealTangentJ_sq hh hhp
  let ν₀ := riemannianVolumeMeasure II M g₀
  let μ := (ν₀ univ)⁻¹ • ν₀
  let n : ℝ := Module.finrank ℂ E
  ∀ (K C B δ Q : ℝ), 0 < n → 0 ≤ K → 0 ≤ C → 0 ≤ B → 0 < δ →
    1 < Q → 1 - 1 / Q ≤ 1 / (2 * n) →
    ∃ a c D S : ℝ, 0 < a ∧ 0 < c ∧ 0 < D ∧ 0 < S ∧
    ∀ (θ₀ : DifferentialForm II M 2) (g : SmoothRiemannianMetric II U),
  ∀ hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j,
  Function.Injective j → IsOpenMap j → (∀ x, Function.Injective (mfderiv II II j x)) →
  let θ := fun ε : ℝ => θ₀ + ε • h
  let P := fun a : DifferentialForm II M 2 =>
    DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) a
  let η := P h
  let J' := ComplexManifold.canonicalRealTangentJ (E := E) (M := U)
  let α := ComplexManifold.canonicalFundamentalForm g
  let normalized := fun v : Sc => (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0
  let L := fun ε => ∫ x, volumeRatio (θ ε) h x ∂μ
  let ν := riemannianVolumeMeasure II U g
  ∀ (p q H ρ : ℝ) (f : M → ℝ) (φ : C^∞⟮II, U; ℝ⟯),
    p.HolderConjugate q → (∀ x, |φ x| ≤ B) →
    CanonicalKahlerPotential.IsKahler g → α = P θ₀ + manifoldDdc J' φ φ.contMDiff →
    (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
      (∫ x, (-v x) ^ (2 * n * q) ∂μ) ^ (1 / q) ≤ C) →
    0 < ρ → (∀ x, 0 ≤ f x) → MemLp f (ENNReal.ofReal p) μ →
    lpNorm f (ENNReal.ofReal p) μ ≤ K → ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f (range j) →
    Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)) →
    (∀ x, f (j x) = ρ * volumeRatio α η x) →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ IsReal11 (θ ε) ∧ (∀ x, PosAt (θ ε) x) ∧
      (∀ x, SemiposAt (H • h - θ ε) x) ∧
      DifferentialForm.exteriorDerivative (θ ε) = 0 ∧
      2 * δ ≤ L ε * ρ) →
    nativeSupportSmall g (1 / (2 * n)) a c ∧ nativeSupportAll g (1 - 1 / Q) D ∧
    ∀ u : U → ℝ, ContMDiff II 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
      (∫ x, |u x| ^ (2 * Q) ∂ν) ^ (1 / Q) ≤
        S * ((∫ x, g.inner x (gradFun g u x) (gradFun g u x) ∂ν) + ∫ x, u x ^ 2 ∂ν)

open private jet_mono from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition

/-- Use the actual negative trace on the velocity at each point,
without making a differentiable choice of orthonormal frame. -/
theorem native_velocity_fifth_jets : nativeVelocityFifthJetsContract (E := E) (M := M) := by
  intro h θ B hh hp ht htp hc N x r s c U O p hr hcov hs A β S hβ hS
  let t := fun i => (s i + 2 * r i) / 2
  let V := fun i => Metric.ball (c i (x i)) (t i)
  have hst (i) : s i < t i := by unfold t; linarith [(hs i).2]
  have ht' (i) : r i ≤ t i ∧ t i < 2 * r i := by
    unfold t
    constructor <;> linarith [(hs i).1, (hs i).2]
  have hv (i) : V i ⊆ (c i).target := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall
      (by linarith [(ht' i).2, (hr i).1] : t i ≤ 3 * r i)).trans (hr i).2)
  let b := Module.finBasis ℝ E
  obtain ⟨R, hR, _, hfirst⟩ := native_first_ball_derivative h θ b
    hh hp ht htp hc x r hr hcov β S hβ hS
  obtain ⟨D, hD, hf⟩ := native_velocity_source_jets h θ B hh hp ht htp x r hr hcov β S hβ hS
  obtain ⟨L, _, hQ, _⟩ := native_third_matrix_jets h θ b hh hp ht htp hc
    x r t hr hcov ht' β S hβ hS
  obtain ⟨P, _, h₂⟩ := native_velocity_second_jets h θ B hh hp ht htp hc
    x r t hr hcov ht' β S hβ hS
  let C := max D (max L P)
  have hcd : D ≤ C := le_max_left _ _
  have hcl : L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcp : P ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  choose K _hK hsch using fun i => native_nested_schauder E (native_higher_schauder E)
    (c i (x i)) (s i) (t i) ((hr i).1.trans_le (hs i).1) (hst i) 3 R C hR (hD.trans hcd)
  obtain ⟨Z, hZ, hz⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (K i))).exists
  refine ⟨Z, hZ, ?_⟩
  intro u Ω ho hop G g hlo hj w hw hΔ i
  have hclosed : DifferentialForm.exteriorDerivative Ω = 0 := by
    unfold Ω manifoldDdc
    rw [DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_sq,
      zero_add]
  obtain ⟨Q, hq, hframe⟩ := (hQ u ho hop hlo hj i).2
  obtain ⟨T, he, he', _⟩ := native_chart_connection Ω ho hop hclosed (x i)
  have hd := (native_chart_trace Ω ho hop hclosed (x i) T he).1
  have hE (z : E) (d : Frame) (hm : Matrix.of (fun j k => T z (d j) (d k)) = 1) :
      Matrix.of (fun j k => DifferentialForm.chartPullback (c i) Ω z ![d j, Complex.I • d k]) =
        1 := by simpa only [he] using hm
  have hw₂ := (h₂ u ho hop hlo hj w hw hΔ).2 i
  have hF := native_jet_restrict (Metric.ball_subset_ball (ht' i).2.le) (hf G hlo hj i)
  refine jet_mono (hsch i _ T he' hd (hv i) ?_ Q (w ∘ p i) _
    (fun z h d hm => hframe z h d (hE z d hm)) (jet_mono hq hcl)
    (jet_mono hw₂ hcp) (jet_mono hF hcd) ?_) (hz i)
  · intro z hz'
    simp only [he]
    exact hfirst u ho hop hlo hj i z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (ht' i).2.le hz'))
  intro z h
  obtain ⟨d, hm⟩ := hd z (hv i h)
  have hm' := hE z d hm
  rw [hframe z h d hm']
  have hh' := (native_chart_laplacian Ω ho hop hclosed w (x i) z (hv i h) d hm').trans
    (congrArg Neg.neg (hΔ (p i z)))
  simpa [nativeFrozenTraceMap, nativeMetricTrace, p, c] using hh'

/-- Bound both matrix jets on the original cover. In particular
the variation need not be positive. -/
theorem native_fixed_poisson_control (h θ : DifferentialForm II M 2) :
    nativeFixedPoissonControlContract h θ := by
  intro hh hp ht htp hc B hb
  let b := Module.finBasis ℝ E
  refine native_ball_step h θ B b hh hp ht htp hb ?_
  intro N x r c W p hr hcov J A V Z β S hβ hS
  have hs (i) : r i ≤ r i ∧ r i < 2 * r i := ⟨le_rfl, by linarith [(hr i).1]⟩
  obtain ⟨L, _, hΩ, hv⟩ := native_third_matrix_jets h θ b hh hp ht htp hc
    x r r hr hcov hs β S hβ hS
  obtain ⟨C, hC, hw⟩ := native_velocity_fifth_jets h θ B hh hp ht htp hc
    x r r hr hcov hs β S hβ hS
  refine ⟨max L (L * C), ?_⟩
  intro u Ω ho hop G g ν hlo hj w hm hΔ i
  exact ⟨jet_mono (hΩ u ho hop hlo hj i).1 (le_max_left _ _),
    jet_mono (hv i C (zero_le_one.trans hC) w (hw u ho hop hlo hj w hm hΔ i))
      (le_max_right _ _)⟩

/-- Positive smooth data of the right total mass admit the
relative half-density estimate by a finite sequence of steps. -/
theorem native_fixed_poisson_half (h θ : DifferentialForm II M 2) :
    nativeFixedPoissonHalfContract h θ := by
  intro hh hp ht htp hc J q μ B hb hm
  exact native_poisson_half h θ hh hp ht htp hc B hb hm
    (native_fixed_poisson_control h θ hh hp ht htp hc B hb)

/-- Supply the estimates for each individual smooth auxiliary
test after the common physical Sobolev constants are fixed. -/
theorem native_fixed_poisson_sobolev (h : DifferentialForm II M 2) (j : U → M) :
    nativeFixedPoissonSobolevContract h j := by
  intro hh hhp J g₀ ν₀ μ n K C B δ Q hn hK hC hB hδ hQ hpow
  obtain ⟨a, c, D, S, ha, hc, hD, hS, hbound⟩ :=
    native_poisson_sobolev h j hh hhp K C B δ Q hn hK hC hB hδ hQ hpow
  refine ⟨a, c, D, S, ha, hc, hD, hS, ?_⟩
  intro θ₀ g hj hinj hop hi θ P η J' α normalized L ν p q H ρ f φ hpq hφ hg hα hmom
    hρ hf hmem hKf hs hmap hratio hthick
  apply hbound θ₀ g hj hinj hop hi p q H ρ f φ hpq hφ hg hα hmom hρ hf hmem hKf hs hmap hratio
  filter_upwards [hthick] with ε hε
  obtain ⟨hL, hθ, hθp, hle, hclosed, hlow⟩ := hε
  refine ⟨hL, hθ, hθp, hle, hclosed, ?_, hlow⟩
  intro F hF _
  exact native_fixed_poisson_control h (θ ε) hh hhp hθ hθp hclosed (L ε • F)
    (fun x => mul_pos hL (hF x))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_velocity_fifth_jets))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fixed_poisson_control))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fixed_poisson_half))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_fixed_poisson_sobolev))

end DifferentialGeometry.PDE.RicciFlow
end
