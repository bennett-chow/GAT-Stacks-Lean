/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockSpeed
import OriginalDiscClockBoundsSources

/-! # Physical speeds and the terminal lag -/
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

/-- Recover all positive-restart scalar caps from the affine
path with the actual reference and the weak terminal sign. -/
def nativeDiscAffineSpeedContract (h : SmoothRiemannianMetric II M) : Prop :=
  let J := canonicalRealTangentJ (E := E) (M := M)
  ∀ (f : ℝ → C^∞⟮II, M; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II M)
    (R : M → ℝ) (A χ : DifferentialForm II M 2) (T : ℝ),
    nativeDiscAffineClockPath h f g R A χ T →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ A x e + T * χ x e) →
    let v := fun t x => 2 * Real.log (riemannianVolumeDensity h (g t) x / R x)
    ∀ s ∈ Ioo 0 T, ∃ B : ℝ, 0 < B ∧
      (∀ t ∈ Ico s T, ∀ x, |f t x| ≤ B ∧ v t x ≤ B ∧ |(T - t) * v t x| ≤ B ∧
        |(T - t) * v t x + f t x| ≤ B) ∧
      ∀ b ∈ Ico s T, ∀ t ∈ Icc s b, ∀ x, |v t x| ≤ B + B / (T - b)

/-- Choose the earlier anchor before invoking the potential
estimate. The terminal lag and the density use the same time. -/
theorem native_disc_affine_speed (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineSpeedContract h := by
  intro f g R A χ T hp hend v s hs
  have ha : s / 2 ∈ Ioo 0 T := ⟨half_pos hs.1, (half_lt_self hs.1).trans hs.2⟩
  have h₁ : s / 2 ≤ (T + s / 2) / 2 := by linarith only [ha.2]
  have h₂ : (T + s / 2) / 2 < T := by linarith only [ha.2]
  obtain ⟨C, hC⟩ := hp.2.2.2.2.1 (s / 2) _ ha.1 h₁ h₂
  have hu := native_disc_affine_bounds h f g R A χ T hp hend _ ha |C| (abs_nonneg _)
    (fun t ht x => (hC t ht x).trans (le_abs_self _))
  have hT := hs.1.trans hs.2
  refine native_disc_clock_speed (fun t x => f t x) v T s _ (Module.finrank ℝ E)
    hs.1 hs.2 ?_ (Nat.cast_nonneg _) hu ?_
  · positivity
  intro t ht b hb x
  exact (native_disc_affine_concavity h f g R A χ T hp x).2.2 t
    ⟨hs.1.trans_le ht.1, ht.2⟩ b ⟨ha.1.trans_le hb.1, hb.2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_speed))

end DifferentialGeometry.PDE.RicciFlow
end
