/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.Center
import RicciFlow.Bamler.Entropy.NashEarlierPole
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-!
# Center-volume bounds on the original Ricci flow interval

Bamler I, arXiv:2008.07093v3, Theorem 6.2 (`Thm_lower_volume_H_center`)
and its nearby-center and earlier-pole consequences. The actual original
kernel, earlier metric and volume are retained. Actual Ricci geometry
produces the analytic solution and metric regularity on each admitted
window. Scalar control is required only at the center's time.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

/-- A small dimensional prefactor below the improved Gaussian coefficient. -/
def centerVolumePrefactor (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * min 1 ((4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2))

theorem centerVolumePrefactor_pos (n : ℕ) : 0 < centerVolumePrefactor n := by
  unfold centerVolumePrefactor
  positivity

theorem centerVolumePrefactor_lt_one (n : ℕ) : centerVolumePrefactor n < 1 := by
  have h := mul_le_mul_of_nonneg_left
    (min_le_left (1 : ℝ) ((4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change (1 / 2 : ℝ) * min 1 ((4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2)) < 1
  linarith only [h]

/-- The exact doubled-square-root scalar-time dependence in Theorem 6.2. -/
def centerVolumeScalarCoefficient (n : ℕ) (u : ℝ) : ℝ :=
  centerVolumePrefactor n * Real.exp (-2 * Real.sqrt ((n : ℝ) - 2 * u))

theorem centerVolumeScalarCoefficient_pos (n : ℕ) (u : ℝ) :
    0 < centerVolumeScalarCoefficient n u :=
  mul_pos (centerVolumePrefactor_pos n) (Real.exp_pos _)

theorem centerVolumeScalarCoefficient_lt_one (n : ℕ) (u : ℝ) :
    centerVolumeScalarCoefficient n u < 1 := by
  have he : Real.exp (-2 * Real.sqrt ((n : ℝ) - 2 * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [Real.sqrt_nonneg ((n : ℝ) - 2 * u)])
  have hle := mul_le_mul_of_nonneg_left he (centerVolumePrefactor_pos n).le
  rw [mul_one] at hle
  exact hle.trans_lt (centerVolumePrefactor_lt_one n)

theorem continuous_centerVolumeScalarCoefficient (n : ℕ) :
    Continuous (centerVolumeScalarCoefficient n) := by
  unfold centerVolumeScalarCoefficient
  fun_prop

private theorem gaussian_scale {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (4 * Real.pi * Real.exp 1 * r ^ 2) ^ ((n : ℝ) / 2) =
      (4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) * r ^ n := by
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi * Real.exp 1) (sq_nonneg r),
    Real.rpow_div_two_eq_sqrt (n : ℝ) (sq_nonneg r), Real.sqrt_sq hr.le,
    Real.rpow_natCast]

private theorem source_coefficient_le (n : ℕ) (N Rmin : ℝ) {r : ℝ} (hr : 0 < r) :
    centerVolumeScalarCoefficient n (Rmin * r ^ 2) * Real.exp N * r ^ n ≤
      (1 / 2 : ℝ) * (4 * Real.pi * Real.exp 1 * r ^ 2) ^ ((n : ℝ) / 2) *
        Real.exp (N - Real.sqrt ((n : ℝ) - 2 * r ^ 2 * Rmin)) := by
  have hc : centerVolumePrefactor n ≤
      (1 / 2 : ℝ) * (4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have he : Real.exp N * Real.exp (-2 * Real.sqrt ((n : ℝ) - 2 * r ^ 2 * Rmin)) ≤
      Real.exp (N - Real.sqrt ((n : ℝ) - 2 * r ^ 2 * Rmin)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [Real.sqrt_nonneg ((n : ℝ) - 2 * r ^ 2 * Rmin)]
  rw [gaussian_scale hr]
  calc
    _ = (centerVolumePrefactor n * r ^ n) *
        (Real.exp N * Real.exp (-2 * Real.sqrt ((n : ℝ) - 2 * r ^ 2 * Rmin))) := by
      unfold centerVolumeScalarCoefficient
      rw [show 2 * (Rmin * r ^ 2) = 2 * r ^ 2 * Rmin by ring]
      ring
    _ ≤ ((1 / 2 : ℝ) * (4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) * r ^ n) *
        Real.exp (N - Real.sqrt ((n : ℝ) - 2 * r ^ 2 * Rmin)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le n)) he
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

end RicciFlow.Bamler.Volume

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

open RicciFlow.Bamler.Volume

/-- The improved arbitrary-mass center-volume estimate on the actual original
time set. All analytic closed-slab inputs are supplied by the Ricci geometry. -/
theorem IsHnCenter.volume_lower_bound_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {s t A : ℝ}
    (hst : s < t) (hwindow : Icc s t ⊆ J) (hn : 0 < Module.finrank ℝ E)
    {x z : M} (hz : IsHnCenter g K x t s z) (hA : 1 < A)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    (1 - A⁻¹) * (4 * Real.pi * Real.exp 1 * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (pointedNashEntropy g K s t x -
        Real.sqrt (((Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin) / (A - 1))) ≤
      (sliceVolume g s).real (riemannianBallOf (g s) z
        (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - s))))) := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ ht => ht)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact hz.volume_lower_bound S hS (hK s t hst hwindow) hg le_rfl hst le_rfl
    (fun _ ht => ht) (fun _ ht => ht) hn hA Rmin hR

/-- The exact printed radius and doubled-square-root scalar loss of
Theorem 6.2, with a positive dimensional prefactor strictly below one. -/
theorem IsHnCenter.volume_lower_bound_source_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {t r : ℝ}
    (hr : 0 < r) (hwindow : Icc (t - r ^ 2) t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) {x z : M}
    (hz : IsHnCenter g K x t (t - r ^ 2) z)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g (t - r ^ 2)) y) :
    centerVolumeScalarCoefficient (Module.finrank ℝ E) (Rmin * r ^ 2) *
      Real.exp (pointedNashEntropy g K (t - r ^ 2) t x) * r ^ Module.finrank ℝ E ≤
      (sliceVolume g (t - r ^ 2)).real
        (riemannianBallOf (g (t - r ^ 2)) z
          (Real.sqrt (2 * Hn (Module.finrank ℝ E)) * r)) := by
  have hst : t - r ^ 2 < t := sub_lt_self t (sq_pos_of_pos hr)
  have h := hz.volume_lower_bound_on hflow hK hst hwindow hn
    (show (1 : ℝ) < 2 by norm_num) Rmin hR
  rw [sub_sub_cancel] at h
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at h
  have hradius : Real.sqrt (2 * (Hn (Module.finrank ℝ E) * r ^ 2)) =
      Real.sqrt (2 * Hn (Module.finrank ℝ E)) * r := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Hn_pos (Module.finrank ℝ E)).le),
      Real.sqrt_sq hr.le]
  rw [hradius] at h
  exact (source_coefficient_le (Module.finrank ℝ E)
    (pointedNashEntropy g K (t - r ^ 2) t x) Rmin hr).trans h

/-- A center displaced by at most `D*r` has the source lower volume bound
after enlarging the radius by `D*r`, with no loss in the coefficient. -/
theorem IsHnCenter.volume_lower_bound_nearby_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {t r D : ℝ}
    (hr : 0 < r) (hwindow : Icc (t - r ^ 2) t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) {x z : M}
    (hz : IsHnCenter g K x t (t - r ^ 2) z) (y : M)
    (hd : (riemannianEDistOf (g (t - r ^ 2)) z y).toReal ≤ D * r)
    (Rmin : ℝ) (hR : ∀ w, Rmin ≤ metricScalarAt (g (t - r ^ 2)) w) :
    centerVolumeScalarCoefficient (Module.finrank ℝ E) (Rmin * r ^ 2) *
      Real.exp (pointedNashEntropy g K (t - r ^ 2) t x) * r ^ Module.finrank ℝ E ≤
      (sliceVolume g (t - r ^ 2)).real
        (riemannianBallOf (g (t - r ^ 2)) y
          ((Real.sqrt (2 * Hn (Module.finrank ℝ E)) + D) * r)) := by
  let : PseudoMetricSpace M := (g (t - r ^ 2)).toPseudoMetricSpace
  have he (w : M) (R : ℝ) :
      riemannianBallOf (g (t - r ^ 2)) w R = Metric.ball w R := by
    ext v
    change edist w v < ENNReal.ofReal R ↔ dist v w < R
    rw [edist_lt_ofReal, dist_comm]
  have hd' : dist z y ≤ D * r := hd
  have hsub : riemannianBallOf (g (t - r ^ 2)) z
      (Real.sqrt (2 * Hn (Module.finrank ℝ E)) * r) ⊆
      riemannianBallOf (g (t - r ^ 2)) y
        ((Real.sqrt (2 * Hn (Module.finrank ℝ E)) + D) * r) := by
    rw [he, he]
    apply Metric.ball_subset_ball'
    nlinarith only [hd']
  exact (hz.volume_lower_bound_source_on hflow hK hr hwindow hn Rmin hR).trans
    (measureReal_mono hsub)

/-- The extra-past paragraph of Theorem 6.2 uses the original entropy at
the earlier pole `z`. No scalar bound at the additional past face is assumed. -/
theorem IsHnCenter.volume_lower_bound_earlier_pole_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {t r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hwindow : Icc (t - (1 + a) * r ^ 2) t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) {x z : M}
    (hz : IsHnCenter g K x t (t - r ^ 2) z)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g (t - r ^ 2)) y) :
    (centerVolumeScalarCoefficient (Module.finrank ℝ E) (Rmin * r ^ 2) *
      Real.exp (-earlierPoleEntropyOffset (Module.finrank ℝ E) a)) *
      Real.exp (pointedNashEntropy g K (t - (1 + a) * r ^ 2) (t - r ^ 2) z) *
        r ^ Module.finrank ℝ E ≤
      (sliceVolume g (t - r ^ 2)).real
        (riemannianBallOf (g (t - r ^ 2)) z
          (Real.sqrt (2 * Hn (Module.finrank ℝ E)) * r)) := by
  have hst : t - r ^ 2 < t := sub_lt_self t (sq_pos_of_pos hr)
  have hqt : t - (1 + a) * r ^ 2 < t :=
    sub_lt_self t (mul_pos (by linarith only [ha]) (sq_pos_of_pos hr))
  have hqs : t - (1 + a) * r ^ 2 ≤ t - r ^ 2 := by
    nlinarith only [mul_pos ha (sq_pos_of_pos hr)]
  have hsmall : Icc (t - r ^ 2) t ⊆ J :=
    fun q hq => hwindow ⟨hqs.trans hq.1, hq.2⟩
  let D := RealTimeInterval.closed (t - (1 + a) * r ^ 2) t hqt.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hqt (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g (t - (1 + a) * r ^ 2) t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hearlier := neg_pointedNashEntropy_le_earlier_pole S hS
    (hK _ _ hqt hwindow) hg (fun _ h => h) (fun _ h => h)
    (s := t - r ^ 2) (τ := a * r ^ 2) (ε := a)
    (by nlinarith : t - (1 + a) * r ^ 2 ≤ t - r ^ 2 - a * r ^ 2)
    hst le_rfl hn ha (by rw [sub_sub_cancel]) hz z
  have heq : t - r ^ 2 - a * r ^ 2 = t - (1 + a) * r ^ 2 := by ring
  have hentropy :
      pointedNashEntropy g K (t - (1 + a) * r ^ 2) (t - r ^ 2) z -
        earlierPoleEntropyOffset (Module.finrank ℝ E) a ≤
      pointedNashEntropy g K (t - r ^ 2) t x := by
    change -pointedNashEntropy g K (t - r ^ 2) t x ≤
      -pointedNashEntropy g K (t - r ^ 2 - a * r ^ 2) (t - r ^ 2) z +
        earlierPoleEntropySlope (Module.finrank ℝ E) a *
          (riemannianEDistOf (g (t - r ^ 2)) z z).toReal / Real.sqrt (t - (t - r ^ 2)) +
        earlierPoleEntropyOffset (Module.finrank ℝ E) a at hearlier
    simp only [heq, riemannianEDistOf_self, ENNReal.toReal_zero, mul_zero, zero_div,
      add_zero] at hearlier
    linarith only [hearlier]
  have hexp : Real.exp (-earlierPoleEntropyOffset (Module.finrank ℝ E) a) *
      Real.exp (pointedNashEntropy g K (t - (1 + a) * r ^ 2) (t - r ^ 2) z) ≤
      Real.exp (pointedNashEntropy g K (t - r ^ 2) t x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hentropy]
  have hmain := hz.volume_lower_bound_source_on hflow hK hr hsmall hn Rmin hR
  calc
    _ = centerVolumeScalarCoefficient (Module.finrank ℝ E) (Rmin * r ^ 2) *
        (Real.exp (-earlierPoleEntropyOffset (Module.finrank ℝ E) a) *
          Real.exp (pointedNashEntropy g K (t - (1 + a) * r ^ 2) (t - r ^ 2) z)) *
            r ^ Module.finrank ℝ E := by ring
    _ ≤ centerVolumeScalarCoefficient (Module.finrank ℝ E) (Rmin * r ^ 2) *
        Real.exp (pointedNashEntropy g K (t - r ^ 2) t x) * r ^ Module.finrank ℝ E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (centerVolumeScalarCoefficient_pos _ _).le)
        (pow_nonneg hr.le _)
    _ ≤ _ := hmain

end RicciFlow.Analysis.Heat.Evolving
