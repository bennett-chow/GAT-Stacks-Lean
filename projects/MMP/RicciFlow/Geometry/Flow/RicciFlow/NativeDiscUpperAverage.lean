/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitEnvelope

/-! # Upper limits of bounded physical averages -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- One-sided passage of bounded integral inequalities.
Only upper control of each limiting integrand is needed. -/
def nativeDiscUpperAverageContract : Prop :=
  ∀ {ι Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (l : Filter ι) [l.NeBot] [l.IsCountablyGenerated] (F : ι → Z → ℝ)
    (G : Z → ℝ) (v : ι → ℝ) (u B : ℝ), Integrable G μ → Tendsto v l (𝓝 u) →
    (∀ᶠ i in l, AEStronglyMeasurable (F i) μ ∧
      (∀ᵐ z ∂μ, |F i z| ≤ B) ∧ v i ≤ ∫ z, F i z ∂μ) →
    (∀ᵐ z ∂μ, ∀ b : ℝ, G z < b → ∀ᶠ i in l, F i z < b) →
    u ≤ ∫ z, G z ∂μ

/-- Replace each integrand by its maximum with the limit
majorant. Only the positive excess remains and ordinary
dominated convergence applies to these maxima. -/
theorem native_disc_upper_average : nativeDiscUpperAverageContract := by
  intro ι Z _ μ _ l _ _ F G v u B hG hv hi he
  let H := fun i => F i ⊔ G
  have h : Tendsto (fun i => ∫ z, H i z ∂μ) l (𝓝 (∫ z, G z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |B| + |G z|)
      (hi.mono fun _ h' => h'.1.sup hG.aestronglyMeasurable)
      ?_ ((integrable_const _).add hG.abs) ?_
    · filter_upwards [hi] with i h'
      filter_upwards [h'.2.1] with z hz
      rw [Real.norm_eq_abs]
      change |max (F i z) (G z)| ≤ _
      rcases max_choice (F i z) (G z) with h₁ | h₁
      · rw [h₁]
        exact (hz.trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _))
      rw [h₁]
      exact le_add_of_nonneg_left (abs_nonneg _)
    filter_upwards [he] with z hz
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact Eventually.of_forall fun i => hb.trans_le (le_max_right (F i z) (G z))
    intro b hb
    exact (hz b hb).mono fun _ h' => max_lt h' hb
  refine le_of_tendsto_of_tendsto hv h ?_
  filter_upwards [hi] with i h'
  have hf : Integrable (F i) μ := (integrable_const B).mono' h'.1
    (h'.2.1.mono fun z hz => by simpa only [Real.norm_eq_abs] using hz)
  exact h'.2.2.trans (integral_mono_ae hf (hf.sup hG)
    (ae_of_all _ fun z => le_max_left (F i z) (G z)))

end DifferentialGeometry.PDE.RicciFlow
end
