/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.AllCenterNoncollapse
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedBallVolumeLower

/-!
# Volume growth from expanding original entropy scales

Actual terminal curvature and original-reference entropy on expanding
admitted windows give one dimensional entropy coefficient at every fixed
radius, eventually. The same canonical pointed limit inherits that
coefficient at every radius. No scalar, volume or injectivity estimate is
supplied separately. This is geometric support for Theorem 10.4 of
Bamler I, arXiv:2008.07093v3, not the converse regularity conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Bamler.Volume

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- Expanding original entropy windows and terminal curvature give the
same positive coefficient on every fixed basepoint ball, eventually.
The original kernel is restricted separately on each admitted window;
no order-connectedness of the entire original time set is needed. -/
theorem eventually_volume_ball_ge_of_expanding_entropy_scale
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M) (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ}
    (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    (hRm : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
      curvDerivNorm 0 (g i 0) y ≤ (R i)⁻¹ ^ 2) :
    ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ENNReal.ofReal (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-Y) * q ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I (X.obj i).M (g i 0)
        (riemannianBallOf (g i 0) (X.obj i).basepoint q) := by
  intro q hq
  let n := Module.finrank ℝ E
  have hlarge := hRinf.eventually (eventually_ge_atTop (max (2 * q) ((n : ℝ) * q)))
  filter_upwards [hwindow, hN, hRm, hlarge] with i hiwindow hiN hiRm hiR
  have h2q : 2 * q ≤ R i := (le_max_left _ _).trans hiR
  have hnq : (n : ℝ) * q ≤ R i := (le_max_right _ _).trans hiR
  have hgap : -(R i ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos (hR i))
  let D := RealTimeInterval.closed (-(R i ^ 2)) 0 hgap.le
  let S : SolutionOn (I := I) (M := (X.obj i).M) D := { base.metric := g i }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    (hflow i).mono hiwindow
  have hS : IsSolutionOn S := hrestricted.isSolutionOn_of_ordConnected
    ordConnected_Icc hgap (fun _ ht => ht)
  have hg : MetricFamilyLocallySmoothOn (g i) (-(R i ^ 2)) 0 :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn (hflow i).metric_local_extension hiwindow
  have hk : IsEvolvingHeatKernel (g i) (-(R i ^ 2)) 0 (K i) :=
    hK i _ _ hgap hiwindow
  have hsmall : q ≤ Real.sqrt (R i ^ 2) / 2 := by
    rw [Real.sqrt_sq (hR i).le]
    linarith only [h2q]
  have hratio : (n : ℝ) * q / R i ≤ 1 := (div_le_one (hR i)).mpr hnq
  have hratio0 : 0 ≤ (n : ℝ) * q / R i :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hq.le) (hR i).le
  have hcap : (n : ℝ) ^ 2 * ((R i)⁻¹ ^ 2) * q ^ 2 ≤ 1 := by
    calc
      _ = ((n : ℝ) * q / R i) ^ 2 := by ring
      _ ≤ 1 := by nlinarith only [hratio, hratio0]
  have hcurv : ∀ y ∈ riemannianBallOf (S.family.metric 0) (X.obj i).basepoint (0 + q),
      curvDerivNorm 0 (S.family.metric 0) y ≤ (R i)⁻¹ ^ 2 := by
    intro y hy
    apply hiRm y
    have hqr : q ≤ R i := by linarith only [h2q, hq]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by simpa only [zero_add] using hqr))
  have hv := volume_ball_ge_of_basepoint_entropy_and_curvature S hS hk hg
    (fun _ ht => ht) (fun _ ht => ht) (sq_pos_of_pos (hR i)) (le_refl 0) hq
    hsmall (sq_nonneg ((R i)⁻¹)) hcap (by simp only [zero_sub, le_refl]) le_rfl
    (NeZero.pos _) (X.obj i).basepoint (by simpa only [zero_sub] using! hiN) hcurv
    (X.obj i).basepoint (by
      change riemannianEDistOf (S.family.metric 0) (X.obj i).basepoint (X.obj i).basepoint ≤
        ENNReal.ofReal 0
      simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl]) q hq le_rfl
  let μ := riemannianVolumeMeasure I (X.obj i).M (g i 0)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g i 0)
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
  simpa only [allCenterNoncollapseConstant, mul_zero, zero_div, sub_zero,
    sliceVolume, Measure.real, S, μ, SolutionOn.family_metric] using! hv

/-- The same complete canonical pointed limit inherits all-radius
basepoint volume growth from actual expanding-scale source geometry.
No source volume inequality or limit volume estimate is a hypothesis. -/
theorem basepoint_volume_lower_of_expanding_entropy_scale
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}
    (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P)
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M) (J : ℕ → Set ℝ)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ}
    (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    (hRm : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
      curvDerivNorm 0 (g i 0) y ≤ (R i)⁻¹ ^ 2) :
    ∀ q : ℝ, 0 < q →
      ENNReal.ofReal (noncollapseVolumeConstant (Module.finrank ℝ E) *
        Real.exp (-Y) * q ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric P.basepoint q) := by
  have hkappa : 0 ≤ noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-Y) :=
    (mul_pos (noncollapseVolumeConstant_pos _) (Real.exp_pos _)).le
  have hs := eventually_volume_ball_ge_of_expanding_entropy_scale X g J hflow K hK
    hR hRinf hwindow hN hRm
  have hv := pointed_ball_volume_lower_of_eventually C hcanonical hcomplete
      (ENNReal.ofReal (noncollapseVolumeConstant (Module.finrank ℝ E) * Real.exp (-Y)))
      (fun q hq => by
        filter_upwards [hf.tendsto_atTop.eventually (hs q hq)] with i hi
        rw [← ENNReal.ofReal_mul hkappa]
        simpa only [hterminal] using hi)
  intro q hq
  simpa only [← ENNReal.ofReal_mul hkappa] using hv q hq

end RicciFlow.Bamler.Volume
