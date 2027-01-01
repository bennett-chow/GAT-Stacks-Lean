/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentHeatLifts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldPhysicalHeights
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldRescaledPhase

/-! # Full-slice heat phases on blowdowns of the physical steady orbifold -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped ENNReal NNReal Topology
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates X F) (hI : Iio (0 : ℝ) ⊆ I)

theorem CylindricalModel.hasHeatLiftsOn_of_tangent (S : CylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) (fun _ => g.lengthEDist)
      (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : 0 < E) (hen : ∀ x, g.scalar x + g.energy f x = E)
    (b : I) (hb : (b : ℝ) < 0) (p : F.Slice b) {Q : MetricFlowPair.{v} (Iic (0 : ℝ))}
    (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 0))
    (hT : F.IsTangentFlowAlong b p Q l) {T : ℝ} (h : 0 < T) :
    HasHeatLiftsOn Q.flow (Ioo (-T) 0) E := by
  classical
  let u := fun n (s : (F.rescaledPointedPair b p (l n)).times) (x : _) =>
    (l n : ℝ) * f (steadyPoint e b p (l n) s x)
  have hu (n s) : LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0) (u n s) :=
    S.lipschitzWith_rescaled_steady_potential F e hI b p _ he.distance hE hen hb.le s
  apply hasHeatLiftsOn_of_centered_rows F hI b hb p l hT h u hu
  intro a t hat k hk ha ht o x
  let : ∀ n, NeZero ((l ∘ k) n) := fun n => inferInstanceAs (NeZero (l (k n)))
  have hh := S.tendsto_rescaled_pointed_centered_phase F e hI b p he hen hb.le (l ∘ k)
    (hl.comp hk.tendsto_atTop) hat ha ht o x 1
  apply hh.congr
  intro n
  rw [heatCircle_eq_integral _ ((hu _ _).continuous.measurable.sub_const _)]
  simp only [u, circlePhase, one_mul, one_pow, neg_mul, Function.comp_apply]

end BryantOrbifold
