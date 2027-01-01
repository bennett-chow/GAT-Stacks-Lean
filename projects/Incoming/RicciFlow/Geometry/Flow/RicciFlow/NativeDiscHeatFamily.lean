/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogGeometry

/-! # One family for proper heat and all later smoothing estimates -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open scoped BoundedContinuousFunction

/-- Select the proper scalar family before any smoothing exponent
or terminal data. Uniqueness transfers every later estimate to it. -/
def nativeDiscHeatFamilyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ T : ℝ, (∀ s ∈ Ioo 0 T, ∀ f : M →ᵇ ℝ, ∃ U, nativeContinuousHeat S s T U ∧
    U s = f ∧ ∀ V, nativeContinuousHeat S s T V → V s = f → EqOn U V (Ico s T)) →
    ∃ P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ,
      (∀ s ∈ Ioo 0 T, ∀ f : M →ᵇ ℝ,
        nativeContinuousHeat S s T (fun t x => P s t f x) ∧ P s s f = f ∧
        ∀ V, nativeContinuousHeat S s T V → V s = f → ∀ t ∈ Ico s T, ∀ x, P s t f x = V t x) ∧
      (∀ a ∈ Ioo 0 T, ∀ A K, nativeScalarSmoothing S a T A K →
        ∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∀ t ∈ Ioo s T, ∀ x,
          P s t f x ≤ A s t * ∫ y, f y ∂riemannianVolumeMeasure II M (S.family.metric s)) ∧
      ∀ s t : ℝ, ∀ x, ∀ F : (M →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ f, F f = P s t f x) →
        F 1 = 1 → (∀ f : M →ᵇ ℝ, (∀ y, 0 ≤ f y) → 0 ≤ F f) →
        ∀ f : M →ᵇ ℝ, P s t f x ^ 2 ≤ P s t (f * f) x

open private boundedSlices from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths

/-- Bundle the continuous slices once. Uniqueness on the half-open
interval identifies the witnesses of any later smoothing estimate.
Jensen's square uses only positivity and preservation of constants. -/
theorem native_disc_heat_family {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscHeatFamilyContract S := by
  classical
  intro T heat
  have paths (s) (hs : s ∈ Ioo 0 T) (f : M →ᵇ ℝ) :
      ∃ Q : ℝ → M →ᵇ ℝ, nativeContinuousHeat S s T (fun t x => Q t x) ∧ Q s = f ∧
        ∀ V, nativeContinuousHeat S s T V → V s = f → ∀ t ∈ Ico s T, ∀ x, Q t x = V t x := by
    obtain ⟨U, hu, h₀, huniq⟩ := heat s hs f
    obtain ⟨Q, hQ, he, _⟩ := boundedSlices S hs.2 f hu h₀
    have hstart : (fun x => Q s x) = ⇑f := by rw [he]
    refine ⟨Q, hQ, he, ?_⟩
    intro V hv hv₀ t ht x
    exact congrFun (((huniq _ hQ hstart ht).symm).trans (huniq V hv hv₀ ht)) x
  choose! Q hQ using paths
  let P := fun s t f => Q s f t
  refine ⟨P, hQ, ?_, ?_⟩
  · intro a ha A K hsm s hs f hf t ht x
    obtain ⟨U, hu, h₀, hb⟩ := (hsm s hs).2.2 f
    exact ((hQ s ⟨ha.1.trans_le hs.1, hs.2⟩ f).2.2 U hu h₀ t ⟨ht.1.le, ht.2⟩ x).trans_le
      (hb hf t ht x)
  intro s t x F he h₁ hp f
  have h := hp (f * f - (2 * F f) • f + (F f ^ 2) • 1) (by
    intro y
    change 0 ≤ f y * f y - (2 * F f) * f y + F f ^ 2 * 1
    nlinarith only [sq_nonneg (f y - F f)])
  rw [map_add, map_sub, map_smul, map_smul, h₁, smul_eq_mul, smul_eq_mul] at h
  rw [← he f, ← he (f * f)]
  linarith only [h]

end DifferentialGeometry.PDE.RicciFlow
end
