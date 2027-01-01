/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCutoffCost

/-! # Local physical comparison in fixed coordinates -/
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

open DifferentialGeometry.Geometry FCapacityCanonicalApproximation

/-- A comparison on the image of a compact chart region
suffices. The constants are fixed before the moving metric. -/
def nativeDiscLocalOrdersContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ x : M,
    let c := chartAt E x
    ∀ (V : Set E) (l L : ℝ), IsCompact V → V ⊆ c.target → 0 < l → 0 < L →
      ∃ R : ℝ, 1 ≤ R ∧ ∀ g : SmoothRiemannianMetric II M,
        (∀ y ∈ c.symm '' V, ∀ v : TangentSpace II y,
          l * h.inner y v v ≤ g.inner y v v ∧ g.inner y v v ≤ L * h.inner y v v) →
        ∀ z ∈ V, ∀ a : E,
          let H := pullbackMetricCoefficients g c.symm
          ‖a‖ ^ 2 ≤ R * H z a a ∧ H z a a ≤ R * ‖a‖ ^ 2

omit [T2Space M] [SigmaCompactSpace M] in
/-- Bound the fixed quadratic form and its reciprocal on
the compact product with the unit sphere, then restore scale. -/
theorem native_disc_local_orders (h : SmoothRiemannianMetric II M) :
    nativeDiscLocalOrdersContract h := by
  intro x c V l L hc hu hl hL
  let H := pullbackMetricCoefficients h c.symm
  let W := V ×ˢ Metric.sphere (0 : E) 1
  let Q := fun p : E × E => H p.1 p.2 p.2
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  obtain ⟨_, hs, hp, _⟩ := native_disc_pullback_metric h c hm
  have hw : IsCompact W := hc.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn Q W :=
    ((hs.continuousOn.comp continuousOn_fst (fun _ h => hu h.1)).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  have hpos (p) (h : p ∈ W) : 0 < l * Q p :=
    mul_pos hl ((hp _ (hu h.1)).2 p.2 (Metric.ne_of_mem_sphere h.2 one_ne_zero))
  obtain ⟨A, hA⟩ := hw.exists_bound_of_continuousOn
    ((continuousOn_const (c := l) |>.mul hQ).inv₀ fun p h => (hpos p h).ne')
  obtain ⟨B, hB⟩ := hw.exists_bound_of_continuousOn ((continuousOn_const (c := L)).mul hQ)
  obtain ⟨R, hr, ha, hb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop A).and (eventually_ge_atTop B))).exists
  refine ⟨R, hr, ?_⟩
  intro g hg z hz a G
  by_cases h₀ : a = 0
  · simp [h₀]
  let u := ‖a‖⁻¹ • a
  have hn : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h₀
  have hzu : (z, u) ∈ W := ⟨hz, by simpa [Metric.mem_sphere] using hn⟩
  have h₁ : (l * Q (z, u))⁻¹ ≤ R := (le_abs_self _).trans ((hA _ hzu).trans ha)
  have h₂ : L * Q (z, u) ≤ R := (le_abs_self _).trans ((hB _ hzu).trans hb)
  obtain ⟨hlo, hhi⟩ := hg (c.symm z) ⟨z, hz, rfl⟩ (mfderiv II II c.symm z u)
  have hu₁ : 1 ≤ R * G z u u := ((inv_le_iff_one_le_mul₀ (hpos _ hzu)).mp h₁).trans
    (mul_le_mul_of_nonneg_left hlo (zero_le_one.trans hr))
  have hu₂ : G z u u ≤ R := hhi.trans h₂
  have he : G z a a = ‖a‖ ^ 2 * G z u u := by
    have he' : a = ‖a‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀) a).symm
    calc
      _ = G z (‖a‖ • u) (‖a‖ • u) := congrArg₂ (fun v w => G z v w) he' he'
      _ = _ := by simp only [map_smul, _root_.smul_apply, smul_eq_mul, sq, mul_assoc]
  rw [he, mul_left_comm R]
  exact ⟨by simpa using mul_le_mul_of_nonneg_left hu₁ (sq_nonneg ‖a‖),
    by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left hu₂ (sq_nonneg ‖a‖)⟩

end DifferentialGeometry.PDE.RicciFlow
end
