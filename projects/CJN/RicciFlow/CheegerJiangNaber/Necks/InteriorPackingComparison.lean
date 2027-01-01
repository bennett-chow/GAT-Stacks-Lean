/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.LocalPackingComparison
import RicciFlow.MeasureTheory.Measure.LocalLimitSupport

/-! Limit support and packing comparison inside the open neck ball.
Boundary mass in the common ambient weak limit is permitted; the conclusion
restricts explicitly to the observation ball. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology CompactlySupported

namespace CheegerJiangNaber.NeckGeometry
variable {X ι : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {L : Filter ι} [NeBot L]

/-- Relative closedness of the centers gives the open interior complement. -/
theorem isOpen_ball_sdiff_centers (N : NeckGeometry n k δ η p) :
    IsOpen (ball p 2 \ N.centers) := by
  obtain ⟨F, hF, heq⟩ := N.centers_eq_closed_inter_ball
  have hsets : ball p 2 \ N.centers = ball p 2 \ F := by
    rw [heq]
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  rw [hsets]
  exact isOpen_ball.sdiff hF

/-- Local common-ambient approximation of the center sets derives the
interior support conclusion for the limiting measure. -/
theorem limit_mass_outside_centers_eq_zero (N : NeckGeometry n k δ η p)
    {ν : Measure X} {νs : ι → Measure X}
    [IsFiniteMeasureOnCompacts ν] [∀ i, IsFiniteMeasureOnCompacts (νs i)]
    (hν : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂νs i) L
      (𝓝 (∫⁻ x, f x ∂ν))) {Cs : ι → Set X}
    (hsupport : ∀ i, νs i (Cs i)ᶜ = 0)
    (happrox : ∀ K : Set X, IsCompact K → K ⊆ ball p 2 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in L, ∀ y ∈ Cs i ∩ K, ∃ z ∈ N.centers, dist y z < ε) :
    ν (ball p 2 \ N.centers) = 0 :=
  measure_diff_eq_zero_of_compactTest_tendsto_of_local_approximation hν
    N.isOpen_ball_sdiff_centers hsupport happrox

/-- Comparison inside the open neck ball permits arbitrary limiting mass on
its outer boundary. Only the complement of the centers inside the ball is null. -/
theorem measure_restrict_ball_le_packing_of_zero_and_atoms
    (N : NeckGeometry n k δ η p) (ν : Measure X) (A : ℝ≥0∞)
    (hsupport : ν (ball p 2 \ N.centers) = 0)
    (hzero : ν.restrict (zeroRadiusCenters N.centers N.radius) ≤
      A • (normalizedHausdorffMeasure k X).restrict (zeroRadiusCenters N.centers N.radius))
    (hatom : ∀ x : PositiveRadiusCenter N.centers N.radius,
      ν {(x.1 : X)} ≤ A * (N.radius x.1 : ℝ≥0∞) ^ k) :
    ν.restrict (ball p 2) ≤ A • neckPackingMeasure k N.centers N.radius := by
  apply N.measure_le_packing_of_zero_and_atoms (ν.restrict (ball p 2)) A ?_ ?_ ?_
  · rw [Measure.restrict_apply N.measurable_centers.compl]
    simpa only [sdiff_eq_compl_inter] using hsupport
  · rw [Measure.restrict_restrict N.measurable_zeroRadiusCenters]
    have hsub : zeroRadiusCenters N.centers N.radius ⊆ ball p 2 := by
      rintro x ⟨y, _, rfl⟩
      exact N.centers_subset y.property
    simpa only [inter_eq_left.mpr hsub] using hzero
  · intro x
    exact (Measure.restrict_le_self {(x.1 : X)}).trans (hatom x)

/-- The local weak-limit comparison on the open neck ball, without any
assumption excluding outer-boundary mass. -/
theorem localLimit_restrict_ball_le_packing (N : NeckGeometry n k δ η p)
    {ν : Measure X} {νs : ι → Measure X}
    [IsFiniteMeasureOnCompacts ν] [∀ i, IsFiniteMeasureOnCompacts (νs i)]
    (hν : ∀ f : C_c(X, ℝ≥0), Tendsto (fun i => ∫⁻ x, f x ∂νs i) L
      (𝓝 (∫⁻ x, f x ∂ν)))
    (A C : ℝ≥0) (hC : 0 < C) (hCA : C ≤ A * hausdorffVolumeNormalization k)
    (hsupport : ν (ball p 2 \ N.centers) = 0)
    (hzero : ∀ ρ : ℝ, ρ < 2 → ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ zeroRadiusCenters N.centers N.radius ∩ closedBall p ρ,
        ∃ (xs : ι → X) (rs : ι → ℝ), Tendsto xs L (𝓝 x) ∧ Tendsto rs L (𝓝 0) ∧
          ∀ i, ∀ s : ℝ, 0 < s → rs i ≤ s → s ≤ R →
            νs i (ball (xs i) s) ≤ (C : ℝ≥0∞) * ENNReal.ofReal s ^ k)
    (hatom : ∀ x : PositiveRadiusCenter N.centers N.radius,
      ν {(x.1 : X)} ≤ (A : ℝ≥0∞) * (N.radius x.1 : ℝ≥0∞) ^ k) :
    ν.restrict (ball p 2) ≤ (A : ℝ≥0∞) • neckPackingMeasure k N.centers N.radius := by
  apply N.measure_restrict_ball_le_packing_of_zero_and_atoms ν A hsupport ?_ hatom
  apply (N.zeroCenters_le_hausdorff_of_compactTest_tendsto hν C hC hzero).trans
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.smul_apply, Measure.restrict_apply hS, normalizedHausdorffMeasure]
  change (C : ℝ≥0∞) * μH[(k : ℝ)] (S ∩ zeroRadiusCenters N.centers N.radius) ≤
    (A : ℝ≥0∞) * ((hausdorffVolumeNormalization k : ℝ≥0∞) *
      μH[(k : ℝ)] (S ∩ zeroRadiusCenters N.centers N.radius))
  rw [← mul_assoc]
  gcongr
  exact_mod_cast hCA

end CheegerJiangNaber.NeckGeometry
