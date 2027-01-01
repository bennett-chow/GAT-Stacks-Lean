/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastMovingBallVolume

/-! # The actual bounded-curvature contribution on physical moving balls

The cutoff is the literal subset where the curvature norm is at most R⁻².
No curvature bound on the rest of the moving ball is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The low-curvature part of the full original physical ball. -/
def closedPastMovingBallLowCurvatureSet
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) (R : ℝ) : Set M :=
  riemannianBallOf g p R ∩ {x | riemannNorm g x ≤ R⁻¹ ^ 2}

/-- The pointwise coarse estimate needs only the ball's own volume bound.
Measurability of the curvature cutoff is not an extra premise. -/
theorem closedPastMovingBall_low_curvature_mass_of_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) {R ε C : ℝ}
    (hR : 0 < R) (hε : ε ≤ 2)
    (hvol : riemannianVolumeMeasure 𝓘(ℝ, E) M g (riemannianBallOf g p R) ≤
      ENNReal.ofReal (C * R ^ 4)) :
    comparisonSetCurvatureMass g (closedPastMovingBallLowCurvatureSet g p R) ε ≤
      ENNReal.ofReal (C * R ^ (2*ε)) := by
  let U := closedPastMovingBallLowCurvatureSet g p R
  let k := R ^ (-(4-2*ε))
  have hk : 0 ≤ k := Real.rpow_nonneg hR.le _
  have hweight (x : M) (hx : x ∈ U) :
      ENNReal.ofReal (riemannNorm g x ^ (2-ε)) ≤ ENNReal.ofReal k := by
    have hh := Real.rpow_le_rpow (Real.sqrt_nonneg _) hx.2 (sub_nonneg.mpr hε)
    have he : (R⁻¹ ^ 2) ^ (2-ε) = k := by
      rw [show R⁻¹ ^ 2 = R ^ (-2 : ℝ) by
        simp [inv_pow],← Real.rpow_mul hR.le]
      congr 1
      ring
    exact ENNReal.ofReal_le_ofReal (hh.trans_eq he)
  have hb : riemannianVolumeMeasure 𝓘(ℝ, E) M g U ≤
      ENNReal.ofReal (C * R ^ 4) :=
    (measure_mono (show U ⊆ riemannianBallOf g p R from inter_subset_left)).trans hvol
  have he : k * (C * R ^ 4) = C * R ^ (2*ε) := by
    calc
      _ = C * (R ^ (-(4-2*ε)) * R ^ (4 : ℝ)) := by
        simp only [Real.rpow_ofNat]
        dsimp [k]
        ring
      _ = C * R ^ ((-(4-2*ε)) + 4) := by rw [Real.rpow_add hR]
      _ = _ := by congr 2; ring
  calc
    _ ≤ ∫⁻ x in U, ENNReal.ofReal k ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g :=
      setLIntegral_mono measurable_const hweight
    _ = ENNReal.ofReal k * riemannianVolumeMeasure 𝓘(ℝ, E) M g U := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal k * ENNReal.ofReal (C * R ^ 4) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hk,he]

variable [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}

/-- The actual closed flow's low-curvature slice contribution has the
four-dimensional homogeneity R ^ (2ε), with the original two-radius history. -/
theorem closedPastMovingBall_low_curvature_mass_le
    (hdim : Module.finrank ℝ E = 4)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {R ε : ℝ} (hR : 0 < R) (hε : ε ≤ 2) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * R ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * R ^ 2) 0)
    (hflow : Ioo (-2 * R ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * R ^ 2) 0 ⊆ D.carrier)
    (p : M) {t : ℝ} (ht : t ∈ Icc (-R ^ 2) 0) :
    comparisonSetCurvatureMass (S.base.metric t)
      (closedPastMovingBallLowCurvatureSet (S.base.metric t) p R) ε ≤
        ENNReal.ofReal (closedPastMovingBallVolumeConstant * R ^ (2*ε)) :=
  closedPastMovingBall_low_curvature_mass_of_volume (S.base.metric t) p hR hε
    (closedPastMovingBall_volume_le hdim S hS hR hK hg hflow hcarrier p ht)

/-- Integrating the literal low-curvature subsets in their actual changing
Riemannian slice volumes gives the required coarse R ^ (2+2ε) contribution. -/
theorem closedPastMovingBall_low_curvature_spacetime_mass_le
    (hdim : Module.finrank ℝ E = 4)
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S)
    {R ε : ℝ} (hR : 0 < R) (hε : ε ≤ 2) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric (-2 * R ^ 2) 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric (-2 * R ^ 2) 0)
    (hflow : Ioo (-2 * R ^ 2) 0 ⊆ D.regular)
    (hcarrier : Icc (-2 * R ^ 2) 0 ⊆ D.carrier) (p : M) :
    (∫⁻ t in Icc (-R ^ 2) 0, comparisonSetCurvatureMass (S.base.metric t)
      (closedPastMovingBallLowCurvatureSet (S.base.metric t) p R) ε) ≤
        ENNReal.ofReal (closedPastMovingBallVolumeConstant * R ^ (2+2*ε)) := by
  calc
    _ ≤ ∫⁻ t in Icc (-R ^ 2) 0,
        ENNReal.ofReal (closedPastMovingBallVolumeConstant * R ^ (2*ε)) :=
      setLIntegral_mono measurable_const (fun t ht =>
        closedPastMovingBall_low_curvature_mass_le hdim S hS hR hε hK hg hflow hcarrier p ht)
    _ = _ := by
      rw [setLIntegral_const,Real.volume_Icc,zero_sub,neg_neg,
        ← ENNReal.ofReal_mul (mul_nonneg closedPastMovingBallVolumeConstant_pos.le
          (Real.rpow_nonneg hR.le _))]
      congr 1
      rw [mul_assoc,← Real.rpow_natCast R 2,← Real.rpow_add hR]
      congr 2
      ring

end RicciFlow.VolumeDichotomy
