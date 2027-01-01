/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartPower
import OriginalCompactAnchorSources
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullback

/-! # Normalized resolution moments and Sobolev -/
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

/-- Use the original normalized reference volume. The lower
form bound is fixed, and the zero of v can vary. -/
def nativeResolutionMomentContract (g : SmoothRiemannianMetric II M)
    (θ : DifferentialForm II M 2) : Prop :=
  let ν := riemannianVolumeMeasure II M g
  let μ := (ν univ)⁻¹ • ν
  ∀ k : ℝ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ v : Sc, (∀ x, v x ≤ 0) → (∃ x, v x = 0) →
      (∀ x, SemiposAt (θ + manifoldDdc JJ v v.contMDiff) x) →
      (∫ x, (-v x) ^ k ∂μ) ≤ C

variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : IsManifold 𝓘(ℝ, E) ∞ U := ComplexManifold.realIsManifold
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- The physical density exponents and upper form coefficient
precede the uniform constants. The moment input is discharged. -/
def nativeMomentSobolevContract (h : DifferentialForm II M 2) (j : U → M) : Prop :=
  ∀ (hh : IsReal11 h) (hhp : ∀ x, PosAt h x),
  let J := canonicalRealTangentJ (E := E) (M := M)
  let g₀ := metricOfPositiveReal11Form J h canonicalRealTangentJ_sq hh hhp
  let ν₀ := riemannianVolumeMeasure II M g₀
  let μ := (ν₀ univ)⁻¹ • ν₀
  let n : ℝ := Module.finrank ℂ E
  ∀ (K B δ Q p q H : ℝ), p.HolderConjugate q → 0 < n → 0 ≤ K → 0 ≤ B → 0 < δ →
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
  let L := fun ε => ∫ x, volumeRatio (θ ε) h x ∂μ
  let ν := riemannianVolumeMeasure II U g
  ∀ (ρ : ℝ) (f : M → ℝ) (φ : C^∞⟮II, U; ℝ⟯),
    (∀ x, |φ x| ≤ B) →
    CanonicalKahlerPotential.IsKahler g → α = P θ₀ + manifoldDdc J' φ φ.contMDiff →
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

open Metric
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [Nontrivial E] in
/-- Evaluate the actual lower form bound on the chart tangent
and its canonical complex rotation. Propagate the resulting
power estimate in the reference measure. -/
theorem native_resolution_moment (g : SmoothRiemannianMetric II M)
    (θ : DifferentialForm II M 2) : nativeResolutionMomentContract g θ := by
  unfold nativeResolutionMomentContract
  intro ν μ k hk
  let P := fun f : M → ℝ => ∃ v : Sc, f = (fun x => (-v x) ^ k) ∧
    (∀ x, v x ≤ 0) ∧ (∀ x, SemiposAt (θ + manifoldDdc JJ v v.contMDiff) x)
  obtain ⟨C, hC, h⟩ := native_reference_anchor g P (by
    intro x c
    obtain ⟨V, D, hv, hd, hD⟩ := native_form_line_bound θ x
    have hx : c.target ∈ 𝓝 (c x) :=
      c.open_target.mem_nhds (c.map_source (mem_chart_source E x))
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hv hx)
    let r := s / 20
    have hr : 0 < r := by unfold r; positivity
    have hr' : closedBall (c x) (10 * r) ⊆ V ∩ c.target :=
      (closedBall_subset_ball (by unfold r; linarith)).trans hsub
    have ht : closedBall (c x) (10 * r) ⊆ c.target := hr'.trans inter_subset_right
    refine ⟨r, hr, (closedBall_subset_closedBall (by linarith)).trans ht, ?_⟩
    intro B hB
    obtain ⟨A, hA⟩ := native_chart_power (modelHaar (E := E))
      (native_anchored_exponential _) (c x) r k (2 * D) B hr hk (by positivity) hB
    refine ⟨A, ?_⟩
    rintro _ ⟨v, rfl, hn, hl⟩ _ _ hy
    refine hA (v ∘ c.symm) (v.contMDiff.continuous.comp_continuousOn
      (c.continuousOn_symm.mono ht)) ?_ (fun _ _ => hn _) hy
    intro p hp
    have hp' := hr' (ball_subset_closedBall hp)
    obtain ⟨hf, he⟩ := native_chart_ddc x v p hp'.2
    refine ⟨hf.of_le (by simp), fun w => ?_⟩
    obtain ⟨hb, hw⟩ := hD p hp' w
    have hdd := (hw (manifoldDdc JJ v v.contMDiff)).trans (he w)
    have hpos := hl (c.symm p) (mfderiv II II c.symm p w)
    rw [form_add_apply, hdd] at hpos
    unfold c at hpos ⊢
    simp only [Function.comp_def]
    linarith only [hpos, hb])
  refine ⟨C, hC, ?_⟩
  rintro v hn ⟨x, hx⟩ hl
  refine h _ ⟨v, rfl, hn, hl⟩ (v.contMDiff.continuous.neg.rpow_const (fun _ => Or.inr hk.le))
    (fun z => Real.rpow_nonneg (neg_nonneg.mpr (hn z)) k) ⟨x, ?_⟩
  simp only [hx, neg_zero, Real.zero_rpow hk.ne']

/-- Fix the actual exponent and the upper form bound before the
uniform Sobolev constants. The moment contributes its 1/q power. -/
theorem native_moment_sobolev (h : DifferentialForm II M 2) (j : U → M) :
    nativeMomentSobolevContract h j := by
  intro hh hhp J g₀ ν₀ μ n K B δ Q p q H hpq hn hK hB hδ hQ hpow
  have hq : 0 < q := zero_lt_one.trans hpq.symm.lt
  obtain ⟨C, hC, hm⟩ := native_resolution_moment g₀ (H • h) (2 * n * q) (by positivity)
  obtain ⟨a, c, D, S, ha, hc, hD, hS, hbound⟩ := native_fixed_poisson_sobolev h j hh hhp
    K (C ^ (1 / q)) B δ Q hn hK (by positivity) hB hδ hQ hpow
  refine ⟨a, c, D, S, ha, hc, hD, hS, ?_⟩
  intro θ₀ g hj hinj hop hi θ P η J' α L ν ρ f φ hφ hg hα hρ hf hmem hKf hs hmap hratio hthick
  refine hbound θ₀ g hj hinj hop hi p q H ρ f φ hpq hφ hg hα ?_ hρ hf hmem hKf hs
    hmap hratio hthick
  intro v hv hl
  exact Real.rpow_le_rpow
    (integral_nonneg fun x => Real.rpow_nonneg (neg_nonneg.mpr (hv.1 x)) _)
    (hm v hv.1 hv.2 hl) (by positivity)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_resolution_moment))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_moment_sobolev))

end DifferentialGeometry.PDE.RicciFlow
end
