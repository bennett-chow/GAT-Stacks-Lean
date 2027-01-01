/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonBalance
import OriginalPoissonStepsSources

/-! # Core Sobolev from fixed-class Poisson estimates -/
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

variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : IsManifold 𝓘(ℝ, E) ∞ U := ComplexManifold.realIsManifold
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- One set of constants works before choosing the slice,
the physical test and the thickening. The analytic controls
on the Poisson steps may depend on all three. -/
def nativePoissonSobolevContract (h : DifferentialForm II M 2) (j : U → M) : Prop :=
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
      (∀ F : Sc, (∀ x, 0 < F x) → (∫ x, F x ∂μ) = 1 →
        nativePoissonStepControl h (θ ε) (L ε • F)) ∧
      2 * δ ≤ L ε * ρ) →
    nativeSupportSmall g (1 / (2 * n)) a c ∧ nativeSupportAll g (1 - 1 / Q) D ∧
    ∀ u : U → ℝ, ContMDiff II 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
      (∫ x, |u x| ^ (2 * Q) ∂ν) ^ (1 / Q) ≤
        S * ((∫ x, g.inner x (gradFun g u x) (gradFun g u x) ∂ν) + ∫ x, u x ^ 2 ∂ν)

/-- Fix the Sobolev and support constants before varying the
physical metric, density, compact test and auxiliary class. -/
theorem native_poisson_sobolev (h : DifferentialForm II M 2) (j : U → M) :
    nativePoissonSobolevContract h j := by
  unfold nativePoissonSobolevContract
  intro hh hhp J g₀ ν₀ μ n K C B δ Q hn hK hC hB hδ hQ hpow
  have : IsFiniteMeasure ν₀ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  have : ν₀.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g₀
  obtain ⟨hμ, hbalance⟩ := native_poisson_balance ν₀ (isOpen_univ.measure_ne_zero _ univ_nonempty)
  obtain ⟨a, c, ha, hc, hclass⟩ := native_square_geometric μ h j K C B δ hn hK hC hB hδ
  let σ := 1 - 1 / Q
  have hσ : 0 < σ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hQ)).mpr hQ)
  let D := max c ((min 1 a) ^ (-σ))
  have hD : 0 < D := hc.trans_le (le_max_left _ _)
  obtain ⟨S, hS, hSob⟩ := native_core_sobolev (E := E) (M := U) Q D hQ hD
  refine ⟨a, c, D, S, ha, hc, hD, hS, ?_⟩
  intro θ₀ g hj hinj hop hi θ P η J' α normalized L ν p q H ρ f φ hpq hφ hg hα hmom
    hρ hf hmem hKf hs hmap hratio hthick
  have he := hclass θ₀ g hμ hj hinj hop hi p q H ρ L f φ hpq hφ hg hα hh hhp hmom
    hρ hf hmem hKf hs hmap hratio
  suffices ht : nativeSupportSmall g (1 / (2 * n)) a c ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ 1 / (2 * n) → nativeSupportAll g σ (max c ((min 1 a) ^ (-σ))) by
    have hall := ht.2 σ hσ hpow
    exact ⟨ht.1, hall, hSob g hall⟩
  apply he
  filter_upwards [hthick] with ε hε
  obtain ⟨hL, hθ, hθp, hle, hclosed, hcontrol, hlow⟩ := hε
  refine ⟨hL, hθ, hθp, hle, ?_, hlow⟩
  intro F hF hunit
  have hp (x : M) : 0 < (L ε • F) x := mul_pos hL (hF x)
  have hm := hbalance (volumeRatio (θ ε) h) F (L ε) rfl hunit
  obtain ⟨u, hu, hx, hpos, hdet⟩ := native_poisson_half h (θ ε) hh hhp hθ hθp
    hclosed (L ε • F) hp hm (hcontrol F hF hunit)
  exact ⟨u, ⟨⟨hu, hx⟩, hpos⟩, fun x => (hdet x).1⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_poisson_sobolev))

end DifferentialGeometry.PDE.RicciFlow
end
