/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportUniform
import OriginalSupportDensitySources

/-! # Uniform physical support bound -/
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
def nativeUniformSupportContract (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : Prop :=
  let n : ℝ := Module.finrank ℂ E
  ∀ (m : ℕ) (K C B δ : ℝ),
    0 < n → 2 * Module.finrank ℂ E ≤ m → 0 ≤ K → 0 ≤ C → 0 ≤ B → 0 < δ →
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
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
    nativeSupportSmall g (1 / n - 1 / (m : ℝ)) a c ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 / n - 1 / (m : ℝ) →
      nativeSupportAll g σ (max c ((min 1 a) ^ (-σ)))

/-- Choose the threshold and factor before any of the varying data. -/
theorem native_support_uniform (μ : Measure M) (h : DifferentialForm II M 2)
    (j : U → M) : nativeUniformSupportContract μ h j := by
  unfold nativeUniformSupportContract
  intro n m K C B δ hn hmn hK hC hB hδ
  let d := δ ^ (1 / n) / 2
  let a := min 1 (d ^ n)
  let G := n * δ ^ (1 / n) / 2
  let H₀ := 1 + 2 * B + 4 * (1 + (1 + K) * C) ^ (1 / (m : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have hG : 0 < G := by unfold G; positivity
  have hc : 0 < H₀ / G := by unfold H₀; positivity
  refine ⟨a, H₀ / G, ha, hc, ?_⟩
  intro θ₀ g hμ hopen hj hinj hjopen hi θ P η J J' α Ω normalized good ν p q H ρ L f φ
    hpq hφ hg hα hh hhp hmom hρ hf hmem hKf hs hmap hratio hthick
  have hsmall : nativeSupportSmall g (1 / n - 1 / (m : ℝ)) a (H₀ / G) := by
    intro V z hV hz hzcompact hzV hb
    have hthin : ν.real V ^ (1 / n) ≤ d := by
      refine (Real.rpow_le_rpow hb.1.le (hb.2.trans (min_le_right _ _))
        (show 0 ≤ 1 / n by positivity)).trans ?_
      rw [← Real.rpow_mul hd.le, mul_one_div_cancel hn.ne', Real.rpow_one]
    have hgain := native_support_energy μ θ₀ h g j hμ hopen hj hinj hjopen hi m p q H K C
      (ν.real V) B δ ρ L f V φ ⟨z, hz⟩ hn hmn hpq hK hC
      ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ hδ hthin hB hφ hzcompact hg hα hh hhp hmom
      hρ hf hmem hKf hs hmap hratio hV hzV rfl hthick
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hG, mul_comm _ G]
    exact hgain
  exact ⟨hsmall, fun σ hσ hσγ => native_support_all g _ _ _ σ ha hc hσ hσγ hsmall⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_support_uniform))

end DifferentialGeometry.PDE.RicciFlow
end
