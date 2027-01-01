/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowGram

/-! # Tangent pullback of an affine projection -/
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
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The original tangent embedding in axis i of a divisor chart. -/
def nativeDiscBranchAxis {n : ℕ} (i : Fin (n + 2)) : Model (n + 1) →L[ℂ] Model (n + 2) :=
  (swapCoord n i).toContinuousLinearEquiv.toContinuousLinearMap.comp (tangentInclusion n)

/-- Local affine data at one point of an exceptional branch.
All evaluations, projection and vanishing concern this branch alone. -/
def nativeDiscAffineBranch (Θ : Form E M 2) {n : ℕ} (ψ : Model (n + 2) → M)
    (i : Fin (n + 2)) (y : Model (n + 1)) : Prop :=
  let T := nativeDiscBranchAxis i
  let p := ψ (T y)
  ∃ (A K : Type) (_ : CommRing A) (_ : Field K) (_ : Algebra A K) (_ : IsDomain A)
    (_ : IsNoetherianRing A) (_ : IsIntegrallyClosed A) (_ : IsFractionRing A K)
    (_ : Algebra ℂ A) (l m : ℕ) (x : Fin l → K) (z : Fin m → A)
    (e : Model (n + 1) → A →ₐ[ℂ] ℂ) (ρ : M → Fin m → ℂ)
    (H : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ),
    (∃ j, x j = 1) ∧ Algebra.trdeg ℂ A ≤ ↑(n + 2) ∧
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin m → ℂ) ∞ ρ p ∧
    (∀ᶠ w in 𝓝 y, ρ (ψ (T w)) = fun j => e w (z j)) ∧
    (∀ a ∈ nativeDiscDenominators A x, ∀ j, ∀ b : A, algebraMap A K b = a • x j →
      ∀ᶠ w in 𝓝 y, e w b = 0) ∧
    let D := mfderiv II 𝓘(ℝ, Fin m → ℂ) ρ p
    ∀ u v, Θ p ![u, J p v] = H (D u) (D v)

/-- Differentiate the same physical affine map through
the same axis and full chart, and identify its real pairing. -/
def nativeDiscRowPullbackContract (Θ : Form E M 2) : Prop :=
  ∀ (n m : ℕ) (ψ : Model (n + 2) → M) (i : Fin (n + 2)) (y : Model (n + 1))
    (ρ : M → Fin m → ℂ) (H : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ),
    let T := nativeDiscBranchAxis i
    let p := ψ (T y)
    let D := mfderiv II 𝓘(ℝ, Fin m → ℂ) ρ p
    ContMDiffAt 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ ψ (T y) →
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin m → ℂ) ∞ ρ p →
    (∀ u v, Θ p ![u, J p v] = H (D u) (D v)) →
    let b := tangentBilinear (swappedField (nativeDiscChartField Θ ψ) i (tangentInclusion n y))
    ∃ L : Model (n + 1) →L[ℂ] (Fin m → ℂ),
      HasStrictFDerivAt (fun w => ρ (ψ (T w))) L y ∧ ∀ u v, b u v = H (L u) (L v)

open private chart_field_apply from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartTensors

omit [FiniteDimensional ℂ E] in
/-- Differentiate the composite through the full chart and
restrict it to the branch, using scalar restriction for its real evaluation. -/
theorem native_disc_row_pullback (Θ : Form E M 2) : nativeDiscRowPullbackContract Θ := by
  intro n m ψ i y ρ H T p D hψ hρ hH b
  let f := ρ ∘ ψ
  have hd : ContDiffAt ℂ ∞ f (T y) :=
    contMDiffAt_iff_contDiffAt.mp (hρ.comp (T y) hψ)
  let L := (fderiv ℂ f (T y)).comp T
  refine ⟨L, (hd.hasStrictFDerivAt (by simp)).comp y T.hasStrictFDerivAt, ?_⟩
  let d := mfderiv 𝓘(ℝ, Model (n + 2)) II ψ (T y)
  have he (v) : L v = D (d (T v)) := by
    have h := mfderiv_comp (T y)
      (ComplexManifold.mdifferentiableAt_real_of_complex (hρ.mdifferentiableAt (by simp)))
      (ComplexManifold.mdifferentiableAt_real_of_complex (hψ.mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at h
    have hc : fderiv ℝ f (T y) (T v) = D (d (T v)) := by
      exact DFunLike.congr_fun h (T v)
    rw [(hd.differentiableAt (by simp)).fderiv_restrictScalars ℝ] at hc
    exact hc
  intro u v
  change nativeDiscChartField Θ ψ (T y) (T u) (T v) = H (L u) (L v)
  rw [chart_field_apply, he u, he v]
  exact hH _ _

end DifferentialGeometry.PDE.RicciFlow
end
