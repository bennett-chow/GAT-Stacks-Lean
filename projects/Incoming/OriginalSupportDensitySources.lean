/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportDensity
import OriginalSupportPullbackSources

/-! # Small-support energy for the physical density -/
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

/-- Work with the original physical volume, written on the resolution
in units of the background probability measure. -/
def nativeSupportEnergyContract (μ : Measure M) (θ₀ h : DifferentialForm II M 2)
    (g : SmoothRiemannianMetric II U) (j : U → M) : Prop :=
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
  let n : ℝ := Module.finrank ℂ E
  let ν := riemannianVolumeMeasure II U g
  ∀ (m : ℕ) (p q H K C b B δ ρ : ℝ) (L : ℝ → ℝ) (f : M → ℝ) (V : Set U)
    (φ z : C^∞⟮II, U; ℝ⟯),
    0 < n → 2 * Module.finrank ℂ E ≤ m → p.HolderConjugate q → 0 ≤ K → 0 ≤ C →
    b ∈ Ioc (0 : ℝ) 1 → 0 < δ → b ^ (1 / n) ≤ δ ^ (1 / n) / 2 →
    0 ≤ B → (∀ x, |φ x| ≤ B) → HasCompactSupport z →
    CanonicalKahlerPotential.IsKahler g → α = P θ₀ + manifoldDdc J' φ φ.contMDiff →
    IsReal11 h → (∀ x, PosAt h x) →
    (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
      (∫ x, (-v x) ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) →
    0 < ρ → (∀ x, 0 ≤ f x) → MemLp f (ENNReal.ofReal p) μ →
    lpNorm f (ENNReal.ofReal p) μ ≤ K → ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f (range j) →
    Measure.map j ν = μ.withDensity (fun x => ENNReal.ofReal (f x)) →
    (∀ x, f (j x) = ρ * volumeRatio α η x) →
    IsOpen V → tsupport z ⊆ V → b = ν.real V →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ IsReal11 (θ ε) ∧ (∀ x, PosAt (θ ε) x) ∧
      (∀ x, SemiposAt (H • h - θ ε) x) ∧
      (∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
        ∃ v, good ε v ∧ ∀ x, volumeRatio (Ω ε v) h x = L ε * G x) ∧
      2 * δ ≤ L ε * ρ) →
    n * δ ^ (1 / n) / 2 * (∫ x, z x ^ 2 ∂ν) ≤
      (1 + 2 * B + 4 * (1 + (1 + K) * C) ^ (1 / (m : ℝ))) *
        b ^ (1 / n - 1 / (m : ℝ)) * ∫ x, normGradSqFun g z x ∂ν

/-- Normalize using the mass of V, before choosing the thickening. -/
theorem native_support_energy (μ : Measure M) (θ₀ h : DifferentialForm II M 2)
    (g : SmoothRiemannianMetric II U) (j : U → M) :
    nativeSupportEnergyContract μ θ₀ h g j := by
  intro hμ hopen hj hinj hjopen hi θ P η J J' α Ω normalized good n ν m p q H K C b B δ ρ L
    f V φ z hn hmn hpq hK hC hb hδ hsmall hB hφ hz hg hα hh hhp hmom hρ hf hmem hKf hs
    hmap hratio hV hzV hbV hthick
  have hcont := hj.continuous
  have hW := hjopen V hV
  have hmass : (∫ y in j '' V, f y ∂μ) ≤ b := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf)
      hmem.aestronglyMeasurable.restrict, ← withDensity_apply _ hW.measurableSet, ← hmap,
      Measure.map_apply hcont.measurable hW.measurableSet, hinj.preimage_image, hbV]
    exact le_rfl
  obtain ⟨F, hF, hunit, hnorm, hbound⟩ := native_support_density (E := E) μ hμ p K b f
    (j '' V) (j '' tsupport z) hpq.lt hb hf hmem hKf hW (hz.image hcont)
    (image_mono hzV) (hs.mono (image_subset_range _ _)) hmass
  refine native_support_thickening μ θ₀ h g j hμ hopen hj hi m p q H (1 + K) C b B δ
    L F φ z hn hmn hpq (by positivity) hC hb hδ hsmall hB hφ hz hg hα hh hhp hmom hF hunit
    hnorm ?_
  filter_upwards [hthick] with ε he
  obtain ⟨hL, hθ, hθp, hle, solve, hlow⟩ := he
  refine ⟨hL, hθ, hθp, hle, solve, ?_⟩
  intro x hx
  have hloc := hbound (j x) (mem_image_of_mem j hx)
  rw [hratio] at hloc
  have hr : 0 ≤ volumeRatio α η x := Real.sqrt_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hlow hr, mul_le_mul_of_nonneg_left hloc hL.le]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_support_energy))

end DifferentialGeometry.PDE.RicciFlow
end
