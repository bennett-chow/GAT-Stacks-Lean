/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentChartCoreBounds
import RicciFlow.VolumeDichotomy.TangentReferenceChartCrossVolume
import RicciFlow.VolumeDichotomy.TangentReferenceKernelMass

/-! A genuine regular chart, full future-kernel support and smooth good-slice
realizations produce reference balls of positive mass and volume. Neither a
mass bound, radius bound nor volume bound is an input. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.Metric.Family Bamler Bamler.MetricFlow
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
attribute [local instance] borelOf
private local instance {h : ℝ} (F : MetricFlow.{u} (Iio h)) (φ : F.RegularChart) :
    BorelSpace φ.Carrier := ⟨rfl⟩

/-- Uniform positive reference balls on actual realized source slices follow
from chart geometry and the original full-support future kernel. -/
theorem exists_eventually_reference_balls
    {h : ℝ} (F : MetricFlow.{u} (Iio h)) (T : Iio h) (p : F.Slice T)
    (φ : F.RegularChart) {c b d r : ℝ}
    (hcb : c < b) (hbd : b < d) (hdr : d < r) (hrT : r < (T : ℝ))
    (hchart : Icc c r ⊆ φ.times) (q : φ.Carrier)
    (hsupport : (F.kernel ⟨b, φ.times_subset (hchart ⟨hcb.le, (hbd.trans hdr).le⟩)⟩ T
      (hbd.trans (hdr.trans hrT)).le p).support = univ)
    (time : ℕ → Iio h) (htime : Tendsto (fun i => (time i : ℝ)) atTop (𝓝 b))
    (hbefore : ∀ i, time i ≤ T)
    (R : ∀ i, RiemannianSliceRealization (I := 𝓡 4) (F.Slice (time i)))
    (ι : ∀ i, φ.Carrier → (R i).model.M)
    (hι : ∀ᶠ i in atTop, IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 4) ∞ (ι i))
    (hinj : ∀ᶠ i in atTop, Function.Injective (ι i))
    (hmetric : ∀ᶠ i in atTop, ∀ x (v w : TangentSpace (𝓡 φ.dim) x),
      (R i).model.metric.inner (ι i x)
        (mfderiv (𝓡 φ.dim) (𝓡 4) (ι i) x v)
        (mfderiv (𝓡 φ.dim) (𝓡 4) (ι i) x w) = (φ.metric (time i)).inner x v w)
    (hidentify : ∀ᶠ i in atTop, ∃ hi : (time i : ℝ) ∈ φ.times,
      ∀ x, (R i).identify (ι i x) = φ.slice ⟨time i, hi⟩ x) :
    ∃ radius β v : ℝ, 0 < radius ∧ 0 < β ∧ 0 < v ∧
      (∀ᶠ i in atTop, β ≤ (F.kernel (time i) T (hbefore i) p).real
        (Metric.ball ((R i).identify (ι i q)) radius)) ∧
      (∀ᶠ i in atTop, ENNReal.ofReal v ≤
        riemannianVolumeMeasure (𝓡 4) (R i).model.M (R i).model.metric
          (riemannianBallOf (R i).model.metric (ι i q) radius)) := by
  have hlocal : LocallySmoothOn φ.metric (Icc c d) :=
    φ.isRicciFlowOn.locallySmooth c
      (hchart ⟨le_rfl,(hcb.trans (hbd.trans hdr)).le⟩) d
      (hchart ⟨(hcb.trans hbd).le,hdr.le⟩) (hcb.trans hbd).le
  obtain ⟨K,hK,hKq,radius,hradius,hcore⟩ :=
    exists_compact_chart_core_uniform_radius (J := 𝓡 4) φ.metric isCompact_Icc
      (metricTensor_continuous_of_locallySmoothOn φ.metric hlocal) b q
  have hmem : ∀ᶠ i in atTop, (time i : ℝ) ∈ Icc c d :=
    (htime.eventually (Ioo_mem_nhds hcb hbd)).mono (fun _ hi => Ioo_subset_Icc_self hi)
  have himage : ∀ᶠ i in atTop,
      ι i '' K ⊆ riemannianBallOf (R i).model.metric (ι i q) radius := by
    filter_upwards [hmem,hι,hinj,hmetric] with i hi hli hii hmi
    exact hcore (R i).model.M (time i) hi (R i).model.metric (ι i) hli hii hmi
  let X : PointedRiemannianSeq (𝓡 4) := ⟨fun i => (R i).model⟩
  obtain ⟨v,hv,hvol⟩ := eventually_reference_ball_volume_lower_of_cross_chart
    φ.metric hlocal isCompact_Icc ⟨hcb.le,hbd.le⟩ q hK hKq
    (fun i => (time i : ℝ)) htime hmem X (fun i => ι i q) ι hι hinj
    (hmetric.mono (fun _ hi x v w => (hi x v w).symm)) radius himage
  obtain ⟨β,hβ,hmass⟩ := exists_eventually_reference_kernel_core_mass
    F T p φ hcb hbd hdr hrT hchart q hK hKq hsupport time htime hbefore
  refine ⟨radius,β,v,hradius,hβ,hv,?_,hvol⟩
  filter_upwards [hmass,himage,hidentify] with i hi him hid
  obtain ⟨hcharti,hid⟩ := hid
  obtain ⟨hti,hmi⟩ := hi
  apply hmi.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  rintro y ⟨x,hx,rfl⟩
  rw [← hid x,Metric.mem_ball,← ENNReal.ofReal_lt_ofReal_iff hradius]
  rw [← edist_dist,(R i).edist_eq]
  rw [DifferentialGeometry.riemannianEDistOf_comm]
  exact him ⟨x,hx,rfl⟩

end RicciFlow.VolumeDichotomy
