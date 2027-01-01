/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.Scale
import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.SharpDensity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SmallBallEuclideanRatio

/-! Uniform disappearance of positive logarithmic volume thresholds on a compact smooth region. -/
noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.Exponential Geometry.Curvature Tensor0SBundle Integral.Measure VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth volume density at any point makes the logarithmic comparison ratio tend to zero. -/
theorem tendsto_logVolumeRatio_zero (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun r : ℝ => logVolumeRatio g k p r) (𝓝[>] 0) (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 4) M
  let (x : M) : NormedAddCommGroup (TangentSpace (𝓡 4) x) :=
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let (x : M) : InnerProductSpace ℝ (TangentSpace (𝓡 4) x) :=
    .ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : RiemannianBundle (TangentSpace (𝓡 4) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace (𝓡 4) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 4) M
  let : IsRiemannianManifold (𝓡 4) M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hN : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have h := tendsto_ballVolume_div_modelVolume g hN p (-k)
  have hr := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  have haveLog := (hr.log (by norm_num)).neg
  rw [ENNReal.toReal_one,Real.log_one,neg_zero] at haveLog
  apply haveLog.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hM : 0 ≤ modelVolume (-k) (Module.finrank ℝ E) r := (modelVolume_pos (by simp) hr
    ⟨hr.le, fun h => (not_lt_of_ge (neg_nonpos.mpr hk) h).elim⟩).le
  simp only [Function.comp_apply, ENNReal.toReal_div, ENNReal.toReal_ofReal hM, logVolumeRatio]
  rfl

/-- The strict sublevel at a fixed positive radius is open in the center. -/
theorem isOpen_logVolumeRatio_lt (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (θ : ℝ) :
    IsOpen {x | logVolumeRatio g k x r < θ} := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let μ := riemannianVolumeMeasure (𝓡 4) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let L := modelVolume (-k) (Module.finrank ℝ E) r
  have hL : 0 < L := modelVolume_pos (by simp) hr ⟨hr.le,fun h => (not_lt_of_ge
    (neg_nonpos.mpr hk) h).elim⟩
  let f (x : M) := riemannianBallOf g x r
  have hf (x : M) : μ (f x) ≠ ⊤ := ((measure_mono (show f x ⊆ riemannianClosedBallOf g x r
    from fun _ h => (show _ < ENNReal.ofReal r from h).le)).trans_lt
    ((hg.closedEBall_isCompact x r).measure_lt_top)).ne
  let C := ENNReal.ofReal (Real.exp (-θ) * L)
  have iffC (x : M) : logVolumeRatio g k x r < θ ↔ C < μ (f x) := by
    change -Real.log (μ.real (f x) / L) < θ ↔ ENNReal.ofReal _ < _
    rw [neg_lt, Real.lt_log_iff_exp_lt (div_pos (riemannianBall_volume_real_pos g hg x hr) hL),
      lt_div_iff₀ hL, ENNReal.ofReal_lt_iff_lt_toReal
        (mul_nonneg (Real.exp_pos _).le hL.le) (hf x)]
    rfl
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hmass := (iffC x).mp hx
  have hcont := PDE.RicciFlow.Perelman.KappaSolutions.continuousAt_riemannianBallOf_volume
    g hg x hr
  have hnear : ∀ᶠ s in 𝓝 r, C < μ (riemannianBallOf g x s) :=
    hcont.tendsto.eventually_const_lt hmass
  have hleft : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
  obtain ⟨s,hs,hpos,hv⟩ := (hleft.and
    (((eventually_gt_nhds hr).and hnear).filter_mono nhdsWithin_le_nhds)).exists
  let U := riemannianBallOf g x (r-s)
  have hopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  apply Filter.mem_of_superset (hopen.mem_nhds (show x ∈ U by
    change riemannianEDistOf g x x < _; rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr
      (sub_pos.mpr hs)))
  intro y hy
  apply (iffC y).mpr (hv.trans_le (measure_mono ?_))
  intro z hz
  change riemannianEDistOf g y z < ENNReal.ofReal r
  have hyx : riemannianEDistOf g y x < ENNReal.ofReal (r-s) := riemannianEDistOf_comm g x y ▸ hy
  have hlt := (riemannianEDistOf_triangle g y x z).trans_lt (ENNReal.add_lt_add hyx hz)
  rwa [← ENNReal.ofReal_add (sub_pos.mpr hs).le hpos.le,sub_add_cancel] at hlt

/-- Dyadic volume thresholds bounded away from zero eventually disappear simultaneously
on any compact set of smooth centers. The last index may depend on the manifold and compact set. -/
theorem exists_last_dyadic_volume_index_on_compact (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) {k θ : ℝ} (hk : 0 ≤ k) (hθ : 0 < θ)
    (hR : RicciBoundedBelow g (-3 * k)) {K : Set M} (hK : IsCompact K) :
    ∃ B : ℕ, ∀ x ∈ K, ∀ j ≥ B, logVolumeRatio g k x (dyadicRadius j / 4) < θ := by
  classical
  let U (j : ℕ) := {x : M | logVolumeRatio g k x (dyadicRadius j / 4) < θ}
  have hopen j : IsOpen (U j) := isOpen_logVolumeRatio_lt g hg (by positivity [dyadicRadius_pos j])
    hk θ
  have hlim : Tendsto (fun j : ℕ => dyadicRadius j / 4) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun j => div_pos (dyadicRadius_pos j) (by norm_num)⟩
    simpa only [dyadicRadius,zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)).div_const 4
  have hcov : K ⊆ ⋃ j, U j := by
    intro x _
    obtain ⟨j,hj⟩ :=
      (((tendsto_logVolumeRatio_zero g hg x hk).comp hlim).eventually_lt_const hθ).exists
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U hopen hcov
  refine ⟨T.sup id, ?_⟩
  intro x hx j hj
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hT hx)
  have hl : RicciBoundedBelow g (((Module.finrank ℝ E-1 : ℕ) : ℝ)*(-k)) := by
    simpa [mul_neg] using hR
  have hmono := logVolumeRatio_monotoneOn g hg hk hl x
  apply (hmono (div_pos (dyadicRadius_pos _) (by norm_num))
    (div_pos (dyadicRadius_pos _) (by norm_num))
    (div_le_div_of_nonneg_right (dyadicRadius_antitone ((Finset.le_sup (f := id) hi).trans hj))
      (by norm_num))).trans_lt hx'

end DifferentialGeometry.FourManifold
