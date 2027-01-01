/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIntrinsicLevi
import OriginalDiscPowerComparisonSources

/-! # The physical metric in the restarted chart -/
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

/-- At physical time s+t the background potential of
the restarted problem represents the form A+sχ. Recover
the moving quadratic form on the same inverse chart. -/
def nativeDiscMetricSliceContract (g : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahler.Hermitian g →
  ∀ (A χ : Form E M 2) (s t : ℝ) (f : Sc),
    canonicalFundamentalForm g = A + (s + t) • χ + manifoldDdc J f f.contMDiff →
    ∀ (ψ : E → M) (x : E) (u P Q : E → ℝ),
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ψ x → u =ᶠ[𝓝 x] (⇑f ∘ ψ) →
      let d := mfderiv II II ψ x
      (∀ w, nativeDiscLevi P x w = (A + s • χ) (ψ x) ![d w, J (ψ x) (d w)]) →
      (∀ w, nativeDiscLevi Q x w = χ (ψ x) ![d w, J (ψ x) (d w)]) →
      ContDiffAt ℝ 2 u x ∧ ∀ w, g.inner (ψ x) (d w) (d w) =
        nativeDiscLevi u x w + nativeDiscLevi P x w + t * nativeDiscLevi Q x w

/-- The affine intercept is the background at s. The real
Hermitian diagonal removes J from both slots of the metric. -/
theorem native_disc_metric_slice (g : SmoothRiemannianMetric II M) :
    nativeDiscMetricSliceContract g := by
  intro hg A χ s t f he ψ x u P Q hψ hu d hp hq
  obtain ⟨hs, hl⟩ := native_disc_intrinsic_levi f ψ x u hψ hu
  refine ⟨hs, ?_⟩
  intro w
  let B (β : Form E M 2) := β (ψ x) ![d w, J (ψ x) (d w)]
  have hm : g.inner (ψ x) (d w) (d w) =
      B A + (s + t) * B χ + B (manifoldDdc J f f.contMDiff) := by
    change _ = (A + (s + t) • χ + manifoldDdc J f f.contMDiff) (ψ x) ![d w, J (ψ x) (d w)]
    rw [← he, canonicalFundamentalForm_apply g hg, hg]
  rw [hm, hl w, hp w, hq w]
  change _ = B (manifoldDdc J f f.contMDiff) + (B A + s * B χ) + t * B χ
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_metric_slice))

end DifferentialGeometry.PDE.RicciFlow
end
