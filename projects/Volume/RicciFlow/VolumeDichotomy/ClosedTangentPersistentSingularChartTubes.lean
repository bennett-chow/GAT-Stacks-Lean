/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSpatialSingularChartTubes
import RicciFlow.VolumeDichotomy.ClosedTangentPersistentSingularDimension
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonPoleWindow
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonSpatialDiameter
import RicciFlow.VolumeDichotomy.ClosedTangentDenseTrajectoryMoments

/-! # Cubic coordinate-tube bounds for the persistent spacetime singular set -/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

include P in
/-- On each bounded part of a Lipschitz metric chart in the prescribed soliton model,
the Euclidean volume of the radius-r tube over the persistent singular points is O(r³).
In particular, costs of order r⁻² in the bounded heat-equation cutoff tend to zero. -/
theorem persistent_singular_coordinate_tube_volume
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (o : X) (Z : Set X) (dense : Dense Z)
    (drift : ∀ k : ℕ, ∃ D : ℝ≥0, ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (hst : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball o k ∩ Z,
        (∫⁻ z, edist (S.phiInv s x) z ∂Q.flow.kernel
          ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ hst (S.phiInv t x)) ≤
          (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞)) :
    let tq (t : Iio (0 : ℝ)) : ↥(Q.times ∩ Iio (0 : ℝ)) :=
      ⟨t,full.ge (mem_Iic.mpr t.2.le),t.2⟩
    let bad := {x : X | ∀ t : Iio (0 : ℝ), (t : ℝ) ∈ Icc (-2) (-1) →
      ¬ (closedLimitStrictPast Q full).HasLocalDimension ⟨t,S.phiInv (tq t) x⟩ 4}
    ∀ (k : ℕ) (U : Set X) (f : X → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
      LipschitzOnWith L f U → ∃ A > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ r, 0 < r → r < R₀ →
        volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) < ⊤ ∧
        volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) ≤ A * r ^ 3 := by
  intro tq bad k U f L lip
  obtain ⟨K,hK,R₀,hR₀,covers⟩ :=
    P.persistent_spacetime_singular_covers_of_dense_trajectory_drift hdim full pole hH
      h17 hthree S o Z dense drift k 1 zero_lt_one
  let unit := ball (0 : EuclideanSpace ℝ (Fin 4)) 1
  let b := (1 + 2 * (L : ℝ)) ^ 4 * volume.real unit
  have hb : 0 ≤ b := mul_nonneg (pow_nonneg (by positivity) _) measureReal_nonneg
  refine ⟨K*b+1,by positivity,R₀,hR₀,?_⟩
  intro r hr small
  obtain ⟨C,cap,num⟩ := covers r hr small
  have bound := volume_chart_thickening_le_of_spatial_cover hr C cap f lip
  have finite : volume unit ≠ ⊤ := (measure_ball_lt_top ..).ne
  have fin : (C.card : ℝ≥0∞) * ENNReal.ofReal (((1 + 2 * (L : ℝ)) * r) ^ 4) *
      volume unit ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top C.card) ENNReal.ofReal_ne_top) finite
  refine ⟨lt_of_le_of_lt bound (lt_top_iff_ne_top.mpr fin),?_⟩
  have ht := ENNReal.toReal_mono fin bound
  have re : volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ bad) ∩ U))) ≤
      C.card * (r^4 * b) := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (show 0 ≤ ((1 + 2 * (L : ℝ)) * r) ^ 4 by positivity)] at ht
    simpa only [b,unit,Measure.real,mul_pow,
      mul_assoc,mul_left_comm,mul_comm] using ht
  have count : (C.card : ℝ) ≤ K * r⁻¹ := by
    rw [← Real.rpow_neg_one]
    simpa using num
  calc
    _ ≤ C.card * (r^4 * b) := re
    _ ≤ K*r⁻¹ * (r^4 * b) := mul_le_mul_of_nonneg_right count (mul_nonneg (by positivity) hb)
    _ = K*b * r^3 := by field_simp
    _ ≤ (K*b+1) * r^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
