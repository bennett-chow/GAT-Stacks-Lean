/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPeakProfile

/-! # Logarithmic peak transfer in a compact chart neighborhood -/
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

/-- The measure and the logarithmic constants are fixed before
the test. The smaller scale in the logarithmic estimate may
depend on the smooth center and test. -/
def nativeDiscPieceLog {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  ∃ (μ : Measure N) (d : ℕ) (c D L : ℝ), IsFiniteMeasure μ ∧ (∀ᵐ y ∂μ, y ∈ S) ∧
    0 < c ∧ 0 < D ∧ 0 ≤ L ∧
    ∀ w : N → ℝ, Measurable w → (∀ z, 0 ≤ w z) →
      (∀ z ∈ K, ContDiffAt ℝ ∞ w z ∧ ∀ v, 0 ≤ nativeDiscLevi w z v) →
      ∀ᶠ y in 𝓝[S] x, nativeLogarithmicTest μ d c D L w y

/-- Recover a maximum at a point of the piece without
requiring any regularity of the closure at the center. -/
def nativeDiscPeakPointContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [MeasurableSpace N] [BorelSpace N] (S K : Set N) (x : N) (V : N → ℝ),
    S ⊆ K → x ∈ K → x ∈ closure S → Measurable V → (∀ y ∈ S, V y ≤ V x) →
    nativeDiscPieceLog S K x →
    (∀ n : ℕ, ∃ (w : ℕ → N → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ j, Measurable (w j) ∧ (∀ z, 0 ≤ w j z) ∧ ∀ z ∈ K,
        |w j z| ≤ B ∧ ContDiffAt ℝ ∞ (w j) z ∧ ∀ d, 0 ≤ nativeDiscLevi (w j) z d) ∧
      ∀ z ∈ K, Tendsto (fun j => w j z) atTop (𝓝 (max 0 (1 + (n : ℝ) * (V z - V x))))) →
    ∃ y ∈ S, V y = V x

/-- Use the logarithmic estimate separately for each smooth
test. Its multiplier stays fixed in both successive limits. -/
theorem native_disc_peak_point : nativeDiscPeakPointContract := by
  intro N _ _ _ _ _ S K x V hsk hx hx' hm hmax hlog hpeak
  obtain ⟨μ, d, c, D, L, hμ, ha, hc, hD, hL, ht⟩ := hlog
  apply native_submean_peak S V x hm hmax
  refine ⟨μ, 2 * L / (c * D), hμ, ha, ?_⟩
  intro n
  obtain ⟨w, B, _, hw, hlim⟩ := hpeak n
  refine ⟨w, B, ?_, fun z hz => hlim z (insert_subset hx hsk hz)⟩
  intro j
  obtain ⟨hjm, hjn, hj⟩ := hw j
  have hb : ∀ᵐ z ∂μ, ‖w j z‖ ≤ B :=
    ha.mono fun z hz => (Real.norm_eq_abs _).trans_le (hj z (hsk hz)).1
  have hi := Integrable.of_bound hjm.aestronglyMeasurable B hb
  refine ⟨hjm.aestronglyMeasurable, hb, ?_⟩
  exact native_logarithmic_mean S x hx' μ d c D L hc hD hL (w j) hi
    (ae_of_all _ hjn) (hj x hx).2.1.continuousAt
    (ht (w j) hjm hjn fun z hz => (hj z hz).2)

end DifferentialGeometry.PDE.RicciFlow
end
