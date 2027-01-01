/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProfileIntegral
import OriginalScaledBoundsSources

/-! # Vanishing total error on the scored physical profile -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Energy convergence inside the same existential as the earlier profile. -/
def nativeEnergyPair {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (a T B l y C : ℝ)
    (ν : ℝ → ℝ → Measure M) (ρ : ℝ → Sc)
    (r lam : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (u : ℕ → ℝ → Sc) : Prop :=
  let g := S.family.metric
  let m : ℝ := Module.finrank ℝ E
  let F := fun t => normGradSqFun (g t) (fun x => Real.log (ρ t x))
  let R := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
  let A := fun t => nativeSolitonSquare (g t) (ρ t) (T - t)
  let H := fun i t => frobeniusSqGradVector (g t) (fun x => gradFun (g t) (u i t) x)
  ∃ (q : ℕ → ℝ) (v : ℕ → Sc),
    let t := fun i => T - q i
    let X := fun i x => (u i (t i) x - w i y) / Real.sqrt (q i)
    let Y := fun i x => v i x / Real.sqrt (q i)
    let Z := fun i x => gradFun (g (t i)) (v i) x -
      ComplexManifold.canonicalRealTangentJ x (gradFun (g (t i)) (u i (t i)) x)
    let err := fun i x => (g (t i)).inner x (Z i x) (Z i x)
    let ℬ := fun i => nativeProfileEnergy (g (t i)) (ρ (t i)) (u i (t i)) (v i) (q i) (w i y)
    (∀ i, Integrable (ℬ i) (ν y (t i))) ∧
    Tendsto (fun i => ∫ x, ℬ i x ∂ν y (t i)) atTop (𝓝 0) ∧
    nativeScoreFields (fun i => g (t i)) (fun i => ρ (t i)) (fun i => u i (t i))
      q X Y (fun i => ν y (t i)) ∧
    StrictAnti q ∧ Tendsto q atTop (𝓝[>] 0) ∧
    (∀ i, q i ∈ Icc (lam i / 32) (lam i / 16) ∧
      t i ∈ Ioo (r i) T ∩ Ico (T - lam i / 4) T ∧
      let N := ν y (t i)
      Integrable (F (t i)) N ∧ Integrable (R (t i)) N ∧
      Integrable (H i (t i)) N ∧ Integrable (A (t i)) N ∧
      q i * (∫ x, F (t i) x ∂N) ≤ m / 2 + B * q i ∧
      q i ^ 2 * (∫ x, R (t i) x ∂N) ≤ 32 * (8 * m + B * (T - a) / 2 + 1) ∧
      Integrable (err i) N ∧ Integrable (X i) N ∧ Integrable (Y i) N ∧
      (∫ x, X i x ∂N) = 0 ∧ (∫ x, Y i x ∂N) = 0 ∧
      (∃ K : ℝ, ∀ x, |X i x| ≤ K ∧ |Y i x| ≤ K) ∧
      ∀ b, Integrable (X i) (ν b (t i)) ∧
        (∫ x, X i x ∂ν b (t i)) = (w i b - w i y) / Real.sqrt (q i)) ∧
    Tendsto (fun i => ∫ x, normGradSqFun (g (t i)) (u i (t i)) x ∂ν y (t i)) atTop (𝓝 1) ∧
    Tendsto (fun i => ∫ x, err i x ∂ν y (t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => q i * (∫ x, H i (t i) x ∂ν y (t i)) +
      q i ^ 2 * ∫ x, A (t i) x ∂ν y (t i)) atTop (𝓝 0) ∧
    nativeProfileControl (fun i b => ν b (t i)) X l y C q ∧
    (∀ i, let N := ν y (t i)
      let D₁ := normGradSqFun (g (t i)) (u i (t i))
      let D₂ := normGradSqFun (g (t i)) (v i)
      Integrable D₁ N ∧ Integrable D₂ N ∧
      Integrable (fun x => X i x ^ 2) N ∧ Integrable (fun x => Y i x ^ 2) N ∧
      (∫ x, X i x ^ 2 ∂N) ≤ 2 * (∫ x, D₁ x ∂N) ∧ (∫ x, D₁ x ∂N) ≤ 1 ∧
      (∫ x, Y i x ^ 2 ∂N) ≤ 2 * (∫ x, D₂ x ∂N) ∧
      (∫ x, D₂ x ∂N) ≤ 2 * ((∫ x, err i x ∂N) + 1)) ∧
    (∀ᶠ i in atTop, let N := ν y (t i)
      (∫ x, X i x ^ 2 ∂N) + (∫ x, Y i x ^ 2 ∂N) ≤ 8 ∧
      1 / 2 ≤ N.real {x | |X i x| ≤ 4 ∧ |Y i x| ≤ 4}) ∧
    ∀ L : ℝ, 0 ≤ L → ∀ᶠ i in atTop, ∀ z ∈ Icc 0 L,
      y + z * √(q i) ≤ l ∧
      |(∫ x, X i x ∂ν (y + z * √(q i)) (t i)) - z| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L

/-- Use the probability assertion for the fixed base row at each sample.
No new selection or additional almost-everywhere property is required. -/
def nativeProfileVanishingContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (a T B l y C : ℝ) (ν : ℝ → ℝ → Measure M) (ρ : ℝ → Sc) (r lam : ℕ → ℝ)
      (w : ℕ → ℝ → ℝ) (u : ℕ → ℝ → Sc),
    (∀ t ∈ Ioo a T, IsProbabilityMeasure (ν y t)) → (∀ i, a < r i) →
    nativeScoredPair S a T B l y C ν ρ r lam w u →
    nativeEnergyPair S a T B l y C ν ρ r lam w u

omit [SigmaCompactSpace M] in
/-- The profile is fixed before the smallness tolerance is chosen.
Only the base probability row occurs in the six-term integral. -/
theorem native_profile_vanishing {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeProfileVanishingContract S := by
  intro a T B l y C ν ρ r lam w u hprob ha hpair
  obtain ⟨q, v, hp⟩ := hpair
  have hp₀ := hp
  obtain ⟨hscore, _, _, htime, hnorm, herr, hsmall, _, hboth, _⟩ := hp
  obtain ⟨hi, hX, hY⟩ := hscore
  let t := fun i => T - q i
  let g := S.family.metric
  let N := fun i => ν y (t i)
  let Z := fun i => nativeSolitonSquare (g (t i)) (ρ (t i)) (T - t i)
  have heq (i) : Z i = nativeSolitonSquare (g (t i)) (ρ (t i)) (q i) := by
    unfold Z
    rw [show T - t i = q i from sub_sub_cancel _ _]
  have hi' (i) := by
    obtain ⟨_, ht, _, _, hD, hS, _, _, hZ, _⟩ := htime i
    have hν : IsProbabilityMeasure (N i) := hprob _ ⟨(ha i).trans ht.1.1, ht.1.2⟩
    have hs : Integrable (Z i) (N i) := hS
    rw [heq] at hs
    exact native_profile_integral (g (t i)) (N i) hν (ρ (t i)) (u i (t i)) (v i)
      (q i) (w i y) (hboth i).1 hZ hD hs (hi i).1 (hi i).2
  refine ⟨q, v, fun i => (hi' i).1, ?_, hp₀⟩
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hh := ((((h1.sub hnorm).add herr).add hX).add hY).add hsmall
  rw [sub_self, add_zero, add_zero, add_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards with i
  have h := (hi' i).2
  rw [← heq] at h
  exact h.symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_profile_vanishing))

end DifferentialGeometry.PDE.RicciFlow
end
