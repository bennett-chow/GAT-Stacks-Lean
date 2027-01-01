/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoreSobolev
import OriginalSupportUniformSources

/-! # Uniform core Sobolev inequality -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
variable [T2Space U] [SigmaCompactSpace U]
private local instance : IsManifold 𝓘(ℝ, E) ∞ U := ComplexManifold.realIsManifold
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- The same constants work across slices satisfying the original
bounds with the specified uniform parameters. -/
def nativeUniformCoreSobolevContract (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : Prop :=
  let n : ℝ := Module.finrank ℂ E
  ∀ (m : ℕ) (K C B δ : ℝ),
    0 < n → 2 * Module.finrank ℂ E ≤ m → 0 ≤ K → 0 ≤ C → 0 ≤ B → 0 < δ →
    ∀ Q : ℝ, 1 < Q → 1 - 1 / Q ≤ 1 / n - 1 / (m : ℝ) →
    ∃ S : ℝ, 0 < S ∧
    ∀ (θ₀ : DifferentialForm II M 2) (g : SmoothRiemannianMetric II U),
  IsProbabilityMeasure μ → μ.IsOpenPosMeasure →
  ∀ hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j,
  Function.Injective j → IsOpenMap j → (∀ x, Function.Injective (mfderiv II II j x)) →
  let θ := fun ε : ℝ => θ₀ + ε • h
  let P := fun a : DifferentialForm II M 2 =>
    DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) a
  let η := P h
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let J' := ComplexManifold.canonicalRealTangentJ (E := E) (M := U)
  let α := ComplexManifold.canonicalFundamentalForm g
  let Ω := fun ε (v : Sc) => θ ε + manifoldDdc J v v.contMDiff
  let normalized := fun v : Sc => (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0
  let good := fun ε (v : Sc) => normalized v ∧ ∀ x, PosAt (Ω ε v) x
  let ν := riemannianVolumeMeasure II U g
  ∀ (p q H ρ : ℝ) (L : ℝ → ℝ) (f : M → ℝ) (φ : C^∞⟮II, U; ℝ⟯),
    p.HolderConjugate q → (∀ x, |φ x| ≤ B) →
    CanonicalKahlerPotential.IsKahler g → α = P θ₀ + manifoldDdc J' φ φ.contMDiff →
    IsReal11 h → (∀ x, PosAt h x) →
    (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
      (∫ x, (-v x) ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) →
    0 < ρ → (∀ x, 0 ≤ f x) → MemLp f (ENNReal.ofReal p) μ →
    lpNorm f (ENNReal.ofReal p) μ ≤ K → ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f (range j) →
    Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)) →
    (∀ x, f (j x) = ρ * volumeRatio α η x) →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ IsReal11 (θ ε) ∧ (∀ x, PosAt (θ ε) x) ∧
      (∀ x, SemiposAt (H • h - θ ε) x) ∧
      (∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
        ∃ v, good ε v ∧ ∀ x, volumeRatio (Ω ε v) h x = L ε * G x) ∧
      2 * δ ≤ L ε * ρ) →
    ∀ u : U → ℝ, ContMDiff II 𝓘(ℝ, ℝ) ∞ u → HasCompactSupport u →
      (∫ x, |u x| ^ (2 * Q) ∂ν) ^ (1 / Q) ≤
        S * ((∫ x, g.inner x (gradFun g u x) (gradFun g u x) ∂ν) + ∫ x, u x ^ 2 ∂ν)

/-- Use one S before varying the metric, volume density and test. -/
theorem native_uniform_core_sobolev (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : nativeUniformCoreSobolevContract μ h j := by
  unfold nativeUniformCoreSobolevContract
  intro n m K C B δ hn hmn hK hC hB hδ Q hQ hpow
  obtain ⟨a, c, ha, hc, hclass⟩ := native_support_uniform μ h j m K C B δ hn hmn hK hC hB hδ
  let σ := 1 - 1 / Q
  have hσ : 0 < σ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hQ)).mpr hQ)
  let D := max c ((min 1 a) ^ (-σ))
  obtain ⟨S, hS, hSob⟩ := native_core_sobolev (E := E) (M := U) Q D hQ
    (hc.trans_le (le_max_left _ _))
  refine ⟨S, hS, ?_⟩
  intro θ₀ g hμ hopen hj hinj hjopen hi θ P η J J' α Ω normalized good ν p q H ρ L f φ
    hpq hφ hg hα hh hhp hmom hρ hf hmem hKf hs hmap hratio hthick
  have he := hclass θ₀ g hμ hopen hj hinj hjopen hi p q H ρ L f φ hpq hφ hg hα hh hhp hmom
    hρ hf hmem hKf hs hmap hratio hthick
  exact hSob g (he.2 σ hσ hpow)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_uniform_core_sobolev))

end DifferentialGeometry.PDE.RicciFlow
end
