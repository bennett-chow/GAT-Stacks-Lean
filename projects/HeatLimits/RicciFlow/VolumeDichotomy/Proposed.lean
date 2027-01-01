/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Geometry

/-! # Proposed principal source interfaces: statements, not proved results

The intended producers have normalized four-dimensional classical singularity
models as inputs. That domain still needs a concrete convergence adapter.
No statement below asserts that these propositions hold for arbitrary metrics.
Source: `VolumeDichotomy02.tex`, `LWmoment`, `maincal`, `signed-test`, `signed-bianchi`.
-/

noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Lipschitz continuity using the actual metric's extended distance and
the original manifold topology; no arbitrary auxiliary metric is selected. -/
def RiemannianLocallyLipschitz (g : SmoothRiemannianMetric I M) (F : M → ℝ) : Prop :=
  ∀ x : M, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    edist (F y) (F z) ≤ (K : ℝ≥0∞) * riemannianEDistOf g y z

/-- Exact subcritical potential-sublevel moment proposed from Li–Wang.
The integrability clause prevents the Bochner integral's default zero from
making the inequality vacuous. This is an unproved interface. -/
def LiWangMomentStatement (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    IntegrableOn (fun x => metricScalarAt g x ^ (2 - ε)) {x | f x ≤ t}
      (riemannianVolumeMeasure I M g) ∧
    (∫ x in {x | f x ≤ t}, metricScalarAt g x ^ (2 - ε)
      ∂riemannianVolumeMeasure I M g) ≤ C * (1 + t) ^ (1 + ε)

/-- A single locally Lipschitz F, independent of T, with the complete numerical
and integrability domain required for `maincal` and the partition argument.
Identification of transposePairing with the distributional Q pairing is open. -/
def CalibrationStatement (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∃ F : M → ℝ, RiemannianLocallyLipschitz g F ∧
    ∃ p η c C T₀ : ℝ, WeightBounds (metricScalarAt g) F p c C ∧
      0 < η ∧ η < 1 ∧ 4 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        Integrable (fun x => F x * gaussianWeight (f : M → ℝ) T x)
          (riemannianVolumeMeasure I M g) ∧
        Integrable (fun x => F x * gaussianTranspose (f : M → ℝ) (metricScalarAt g) T x)
          (riemannianVolumeMeasure I M g) ∧
        Integrable (fun x => metricScalarAt g x * F x * gaussianWeight (f : M → ℝ) T x)
          (riemannianVolumeMeasure I M g) ∧
        Integrable (fun x => f x * F x * gaussianWeight (f : M → ℝ) T x)
          (riemannianVolumeMeasure I M g) ∧
        transposePairing (riemannianVolumeMeasure I M g) (f : M → ℝ)
          (metricScalarAt g) F T ≤ C * T ^ (1 - η)

/-- With the manuscript's frozen divergence coefficient from ω=4w²,
the coefficient at b=0 is 2γ-4. This is algebra, not the Bianchi identity. -/
theorem frozen_horizontal_coefficient (γ w : ℝ) (hw : w ≠ 0) :
    2 * γ - 4 * w / (w - (0 : ℝ) / 2) = 2 * γ - 4 := by
  field_simp [hw]
  ring

theorem frozen_horizontal_cancellation_iff (γ w : ℝ) (hw : w ≠ 0) :
    2 * γ - 4 * w / (w - (0 : ℝ) / 2) = 0 ↔ γ = 2 := by
  rw [frozen_horizontal_coefficient γ w hw]
  constructor <;> intro h <;> linarith

/-- Recomputing the reaction dγ=(2-γ)w+2γw² gives this different
general-γ residual, as displayed immediately after `signed-test`. -/
theorem varying_reaction_residual (γ w : ℝ) (hw : w ≠ 0) :
    2 * γ - ((2 - γ) + 4 * γ * w) / (2 * w) = (γ - 2) / (2 * w) := by
  field_simp
  ring

theorem varying_reaction_cancellation_iff (γ w : ℝ) (hw : w ≠ 0) :
    2 * γ - ((2 - γ) + 4 * γ * w) / (2 * w) = 0 ↔ γ = 2 := by
  rw [varying_reaction_residual γ w hw]
  simp only [div_eq_zero_iff, sub_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, hw,
    or_self, or_false]

end RicciFlow.VolumeDichotomy
