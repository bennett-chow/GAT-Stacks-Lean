/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Volume.UpperVolume
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.VolumeDichotomy.ClosedMovingBallCurvatureTransfer

/-! # Physical moving-ball coarse volume on the original closed history

Bamler I, arXiv:2008.07093v3, Theorem 8.1 (`Thm_upper_volume_bound`),
also MSM293, Chapter-06.tex, `thm: Bamler 2020A Theorem 8.1`.
The half-radius application leaves scalar-curvature waiting time inside the
original two-radius history. No Ricci lower bound is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Volume RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A dimension-only coefficient for genuine four-dimensional physical balls. -/
def closedPastMovingBallVolumeConstant : ℝ :=
  upperVolumeConstant 4 (-2) * Real.exp (4 * upperVolumeRadiusExponent 4) / 16

theorem closedPastMovingBallVolumeConstant_pos : 0 < closedPastMovingBallVolumeConstant := by
  have hc := one_lt_upperVolumeConstant (by norm_num : 0 < (4 : ℕ)) (-2)
  unfold closedPastMovingBallVolumeConstant
  positivity

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, E) M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The actual closed flow has a uniform physical-ball upper volume at every
time of the original past band, using only its original `[-2R²,0]` history. -/
theorem closedPastMovingBall_volume_le
    (hdim : Module.finrank ℝ E = 4)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {R : ℝ} (hR : 0 < R) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * R ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * R ^ 2) 0)
    (hflow : Ioo (-2 * R ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * R ^ 2) 0 ⊆ D.carrier)
    (p : M) {t : ℝ} (ht : t ∈ Icc (-R ^ 2) 0) :
    riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)
      (riemannianBallOf (S.base.metric t) p R) ≤
        ENNReal.ofReal (closedPastMovingBallVolumeConstant * R ^ 4) := by
  let : Nonempty M := ⟨p⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hr2 : r ^ 2 = R ^ 2 / 4 := by dsimp [r]; ring
  have hwait : -2 * R ^ 2 ≤ t - 2 * r ^ 2 := by rw [hr2]; nlinarith [ht.1, sq_nonneg R]
  have hpast : -2 * R ^ 2 ≤ t - r ^ 2 := by nlinarith [sq_nonneg r]
  have hscalar (y : M) : -(4 : ℝ) / (2 * r ^ 2) ≤
      metricScalarAt (S.base.metric (t-r ^ 2)) y := by
    have hh := scalar_lower_bound_from_earlier_slice S hS
      (show t - 2*r ^ 2 < t-r ^ 2 by nlinarith [sq_pos_of_pos hr])
      (fun u hu => hcarrier ⟨hwait.trans hu.1,hu.2.trans (by nlinarith [ht.2,sq_nonneg r])⟩)
      (fun u hu => hflow ⟨hwait.trans_lt hu.1,hu.2.trans_le
        (by nlinarith [ht.2,sq_nonneg r])⟩) y
    rw [hdim, show (t-r ^ 2)-(t-2*r ^ 2) = r ^ 2 by ring] at hh
    exact hh.le
  have hv := volume_ball_le_entropy_of_initial_scalar_lower S hS hK hg hflow hcarrier
    hr hpast ht.2 (by omega : 0 < Module.finrank ℝ E) p (by norm_num : (1 : ℝ) ≤ 2)
    (-(4 : ℝ) / (2 * r ^ 2)) hscalar
  have hN := pointedNashEntropy_nonpos S hS hK hg ht.2
    (fun u hu => hflow ⟨hu.1,hu.2.trans_le ht.2⟩)
    (fun u hu => hcarrier ⟨hu.1,hu.2.trans ht.2⟩)
    (show r ^ 2 ∈ Ioc (0 : ℝ) (t-(-2*R ^ 2)) from
      ⟨sq_pos_of_pos hr,by linarith [hpast]⟩) p
  have he := Real.exp_le_one_iff.mpr hN
  have hs : (-(4 : ℝ) / (2*r ^ 2))*r ^ 2 = -2 := by field_simp [hr.ne']; ring
  rw [hdim,hs,show 2*r = R by dsimp [r]; ring] at hv
  have hv' : (riemannianVolumeMeasure 𝓘(ℝ, E) M (S.base.metric t)).real
      (riemannianBallOf (S.base.metric t) p R) ≤ closedPastMovingBallVolumeConstant * R ^ 4 := by
    apply hv.trans
    have hc : 0 ≤ upperVolumeConstant 4 (-2) :=
      (zero_lt_one.trans (one_lt_upperVolumeConstant (by norm_num) (-2))).le
    calc
      _ ≤ upperVolumeConstant 4 (-2) * 1 *
          Real.exp (upperVolumeRadiusExponent 4 * 2 ^ 2) * r ^ 4 := by gcongr
      _ = _ := by
        rw [show upperVolumeRadiusExponent 4 * 2 ^ 2 = 4 * upperVolumeRadiusExponent 4 by ring]
        dsimp only [closedPastMovingBallVolumeConstant, r]
        ring
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (mul_nonneg closedPastMovingBallVolumeConstant_pos.le (pow_nonneg hR.le 4))).2 hv'

end RicciFlow.VolumeDichotomy
