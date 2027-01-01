/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldScalarDissipation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpacetimeMomentRecovery

/-! # Vanishing spacetime Ricci energy for genuine orbifold backward rows -/
noncomputable section
open Set Filter MeasureTheory Bamler Topology
open scoped ENNReal NNReal Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

omit [MeasurableSpace X] [BorelSpace X] in
/-- The centered squared Ricci norm with its orbifold smoothness witness. -/
theorem CylindricalModel.smoothOnLifts_ricciDissipation (S : CylindricalModel g f) :
    SmoothOnLifts A g.ricciDissipation := by
  let U : SmoothFunction A := ⟨fun y => -driftedHeatOperator g f g.smoothScalar y,fun p =>
    (smooth_driftedHeatOperator g f g.smoothScalar p).neg⟩
  have hU (x : X) : U x = g.ricciDissipation x := by
    change -driftedHeatOperator g f g.scalar x = _
    rw [S.drift_scalar_eq_neg_ricciDissipation,neg_neg]
  rw [← funext hU]
  exact U.smooth_lift

/-- Global spacetime energy of twice the squared Ricci norm on the measured
orbifold. The cutoff recovery integrates over all quotient singularities. -/
theorem CylindricalModel.lintegral_ricci_dissipation_le (S : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (r : Iio (0 : ℝ)) (q : X) {a b : ℝ} (hab : a ≤ b) (hb : b < r) :
    (∫⁻ s in Ioc a b, pastExtendedMean e r q g.ricciDissipation s) ≤
      ENNReal.ofReal (2 / ((r : ℝ) - b)) := by
  let : ConnectedSpace X := S.connected
  let : CompleteSpace X := S.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric S.length
  have h0 (x : X) : 0 ≤ g.ricciDissipation x :=
    mul_nonneg (by norm_num) (normSq0S_nonneg _ _ _ _)
  let U : SmoothFunction A := ⟨g.ricciDissipation,S.smoothOnLifts_ricciDissipation⟩
  apply lintegral_pastExtendedMean_le_of_compact_tests e r q hab hb g.ricciDissipation
  intro n
  obtain ⟨φ,hφ,hone,_,h01⟩ := A.exists_smooth_cutoff (isCompact_compactCovering X n) isOpen_univ
    (subset_univ _)
  let w : SmoothFunction A := ⟨fun x => φ x * U x,fun p => (φ.smooth_lift p).mul (U.smooth_lift p)⟩
  have hw (x : X) : 0 ≤ w x := mul_nonneg (h01 x).1 (h0 x)
  have hwr (x : X) : w x ≤ g.ricciDissipation x := by
    change φ x * U x ≤ _
    exact mul_le_of_le_one_left (h0 x) (h01 x).2
  refine ⟨w,w.continuous,hφ.mul_right,hw,fun y hy => ?_,
    continuousOn_pastTestMean e r q w hb
      (he.continuous_integral_backwardProbabilityIn r q w.smooth_lift hφ.mul_right hw w.continuous),
    S.integral_ricci_dissipation_test_le he w hφ.mul_right hw hwr r q hab hb⟩
  change φ y * U y = _
  rw [hone hy]
  exact one_mul _

/-- The full curvature dissipation vanishes on a slab retreating into the
physical past. Terminal poles and both endpoints may vary along any filter. -/
theorem CylindricalModel.tendsto_ricci_dissipation_zero (S : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {ι : Type*} {l : Filter ι} (r : ι → Iio (0 : ℝ)) (q : ι → X) (a b : ι → ℝ)
    (hab : ∀ᶠ i in l, a i ≤ b i) (hb : ∀ᶠ i in l, b i < r i)
    (ht : Tendsto (fun i => (r i : ℝ) - b i) l atTop) :
    Tendsto (fun i => ∫⁻ s in Ioc (a i) (b i),
      pastExtendedMean e (r i) (q i) g.ricciDissipation s) l (𝓝 0) := by
  apply tendsto_zero_of_reciprocal_time_bound ht
  filter_upwards [hab,hb] with i ha hb'
  exact S.lintegral_ricci_dissipation_le he _ _ ha hb'

end BryantOrbifold
