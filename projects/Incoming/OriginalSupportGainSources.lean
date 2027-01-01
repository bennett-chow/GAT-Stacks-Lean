/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportGain
import OriginalPiconeSources

/-! # Small-support comparison from a volume ratio -/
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
variable [CompactSpace M] [Nonempty M]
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

/-- The class and volume ratio may depend on ε. The scalar data and
the energy constant are fixed before choosing the thickening. -/
def nativeSupportVolumeContract (μ : Measure M) (θ : ℝ → DifferentialForm II M 2)
    (h : DifferentialForm II M 2) (g : SmoothRiemannianMetric II U)
    (η : DifferentialForm II U 2) (j : U → M) : Prop :=
  IsProbabilityMeasure μ → μ.IsOpenPosMeasure → ContMDiff II II ∞ j →
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let J' := ComplexManifold.canonicalRealTangentJ (E := E) (M := U)
  let α := ComplexManifold.canonicalFundamentalForm g
  let Ω := fun ε (v : Sc) => θ ε + manifoldDdc J v v.contMDiff
  let normalized := fun v : Sc => (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0
  let good := fun ε (v : Sc) => normalized v ∧ ∀ x, PosAt (Ω ε v) x
  let n : ℝ := Module.finrank ℂ E
  let ν := riemannianVolumeMeasure II U g
  ∀ (m : ℕ) (p q H K C b B δ : ℝ) (L : ℝ → ℝ) (F : Sc) (φ z : C^∞⟮II, U; ℝ⟯),
    0 < n → 2 * Module.finrank ℂ E ≤ m → p.HolderConjugate q → 0 ≤ K → 0 ≤ C →
    b ∈ Ioc (0 : ℝ) 1 → 0 < δ → b ^ (1 / n) ≤ δ ^ (1 / n) / 2 →
    0 ≤ B → (∀ x, |φ x| ≤ B) → HasCompactSupport z →
    CanonicalKahlerPotential.IsKahler g → IsReal11 η → (∀ x, PosAt η x) →
    IsReal11 h → (∀ x, PosAt h x) →
    (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
      (∫ x, (-v x) ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) →
    (∀ x, 0 < F x) → (∫ x, F x ∂μ) = 1 → (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ K / b →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ IsReal11 (θ ε) ∧ (∀ x, PosAt (θ ε) x) ∧
      (∀ x, SemiposAt (H • h - θ ε) x) ∧
      (∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
        ∃ v, good ε v ∧ ∀ x, volumeRatio (Ω ε v) h x = L ε * G x) ∧
      (∀ x ∈ tsupport z, δ * volumeRatio α η x ≤ b * (L ε * F (j x))) ∧
      ∀ v, good ε v → ∀ Y : C^∞⟮II, U; ℝ⟯, (∀ y, Y y = 1 + B + φ y - v (j y)) →
        let β := α + ε • η - manifoldDdc J' Y Y.contMDiff
        ∀ x ∈ tsupport z, PosAt β x ∧ volumeRatio β η x = volumeRatio (Ω ε v) h (j x)) →
    n * δ ^ (1 / n) / 2 * (∫ x, z x ^ 2 ∂ν) ≤
      (1 + 2 * B + 4 * (1 + K * C) ^ (1 / (m : ℝ))) *
        b ^ (1 / n - 1 / (m : ℝ)) * ∫ x, normGradSqFun g z x ∂ν

/-- Choose a single ε for this z before solving the compact equation. -/
theorem native_support_volume (μ : Measure M) (θ : ℝ → DifferentialForm II M 2)
    (h : DifferentialForm II M 2) (g : SmoothRiemannianMetric II U)
    (η : DifferentialForm II U 2) (j : U → M) :
    nativeSupportVolumeContract μ θ h g η j := by
  intro hμ hopen hj J J' α Ω normalized good n ν m p q H K C b B δ L F φ z hn hmn hpq
    hK hC hb hδ hsmall hB hφ hz hg hη hηp hh hhp hmom hf hmass hnorm hthick
  obtain ⟨ε, hε, hp⟩ := ((native_support_gain g η hg hη hηp hn b δ hb.1 hδ hsmall
    (tsupport z) hz).and hthick).exists
  obtain ⟨hL, hθ, hθp, hle, solve, hbound, hpull⟩ := hp
  refine native_small_support_power μ (θ ε) h g j hμ hopen hj m p q H K C (L ε) b B
    (n * δ ^ (1 / n) / 2) F φ z hn hmn hpq hK hC hL hb hB (by positivity)
    hφ hz hθ hh hθp hhp hle hmom solve hf hmass hnorm ?_
  intro v hv he x hx
  let Y : C^∞⟮II, U; ℝ⟯ := ⟨fun y => 1 + B + φ y - v (j y),
    (contMDiff_const.add φ.contMDiff).sub (v.contMDiff.comp hj)⟩
  obtain ⟨hp, heq⟩ := hpull v hv Y (fun _ => rfl) x hx
  apply hε Y x hx hp
  rw [heq, he]
  exact hbound x hx

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_support_volume))

end DifferentialGeometry.PDE.RicciFlow
end
