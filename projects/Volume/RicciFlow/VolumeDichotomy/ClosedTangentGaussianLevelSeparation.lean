/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianLocalizedMass
import RicciFlow.Analysis.Heat.Evolving.TwoSetConcentration

/-! # Two-column decay from actual localized superlevel separation -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two actual earlier kernel columns decay in the physical separation of their
localized superlevel sets, with the explicit H-center tail. All entropy and
probability data use the same original kernel and source reference time. -/
theorem actual_kernel_pair_le_localized_level_separation
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w₁ w₂ z : M)
    (hz : IsHnCenter S.family.metric K x t r z) (R : ℝ) :
    let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
      (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
    let L := B ^ 2 * Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
      4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin))
    let A₁ := {y | K x t w₁ s / 2 ≤ K y r w₁ s} ∩
      riemannianBallOf (S.family.metric r) z R
    let A₂ := {y | K x t w₂ s / 2 ≤ K y r w₂ s} ∩
      riemannianBallOf (S.family.metric r) z R
    (K x t w₁ s * K x t w₂ s) ^ 2 ≤ 16 * L ^ 2 *
      (Real.exp (-(riemannianSetDist (S.family.metric r) A₁ A₂) ^ 2 /
        (8 * (t - r))) +
      3 * Real.exp (-(max (R - Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))) 0) ^ 2 /
        (4 * (t - r)))) := by
  dsimp only
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
  let L := B ^ 2 * Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
    4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin))
  let U := riemannianBallOf (S.family.metric r) z R
  let A₁ := {y | K x t w₁ s / 2 ≤ K y r w₁ s} ∩ U
  let A₂ := {y | K x t w₂ s / 2 ≤ K y r w₂ s} ∩ U
  let δ := Real.exp (-(max (R - Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))) 0) ^ 2 /
    (4 * (t - r)))
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have hδ₁ : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hSR (q : ℝ) (hq : q ∈ Ioo r t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric q) y v v ≤
        deriv (fun q' => (S.family.metric q').inner y v v) q := by
    have hd := metricDerivAt S hS
      ⟨q, hflow ⟨(has.trans hsr.le).trans_lt hq.1, hq.2.trans_le htb⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric q) y (vec2 v v)) q at hd
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hd.deriv.ge
  have hA₂ : MeasurableSet A₂ := by
    have hc : Continuous (fun y => K y r w₂ s) :=
      (hK.smooth.contMDiff_spatial has hsr (hrt.le.trans htb)).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hU : IsOpen U := by
      let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
      have he : U = Metric.ball z R := by
        ext y
        change edist z y < ENNReal.ofReal R ↔ dist y z < R
        rw [edist_lt_ofReal, dist_comm]
      rw [he]
      exact Metric.isOpen_ball
    exact (isClosed_le continuous_const hc).measurableSet.inter hU.measurableSet
  have hsep := conjugateKernel_two_set_concentration hK hg (has.trans hsr.le) hrt htb
    hSR x A₁ A₂ hA₂
  have h₁ := actual_kernel_column_localized_superlevel_mass S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR x w₁ z hz R
  have h₂ := actual_kernel_column_localized_superlevel_mass S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR x w₂ z hz R
  change (K x t w₁ s) ^ 2 ≤ 4 * L * (ν.real A₁ + δ) at h₁
  change (K x t w₂ s) ^ 2 ≤ 4 * L * (ν.real A₂ + δ) at h₂
  have hbracket : (ν.real A₁ + δ) * (ν.real A₂ + δ) ≤
      Real.exp (-(riemannianSetDist (S.family.metric r) A₁ A₂) ^ 2 /
        (8 * (t - r))) + 3 * δ := by
    have h₁' := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := ν) (s := A₁)) hδ
    have h₂' := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := ν) (s := A₂)) hδ
    have hδ' := mul_le_mul_of_nonneg_left hδ₁ hδ
    nlinarith only [hsep, h₁', h₂', hδ']
  calc
    _ = (K x t w₁ s) ^ 2 * (K x t w₂ s) ^ 2 := mul_pow _ _ _
    _ ≤ (4 * L * (ν.real A₁ + δ)) * (4 * L * (ν.real A₂ + δ)) :=
      mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
    _ = 16 * L ^ 2 * ((ν.real A₁ + δ) * (ν.real A₂ + δ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbracket (by positivity)

end RicciFlow.VolumeDichotomy
