/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWindowTransfer
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Bamler.Entropy.NashBasepoint

/-! # Earlier transition densities on a terminal-pointed compact Ricci flow

The strict-past support is the full closed manifold since its heat kernel is
positive. This identifies each recentered intrinsic heat potential pointwise and
transports its moments to the original smooth spatial coordinates.
-/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry ProbabilityTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.ClosedKernelSupport
attribute [local instance] borelOf borelSpace_borelOf
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
  (hJ : J.OrdConnected) (hleft : ∀ t ∈ J, ∃ s ∈ J, s < t)
  (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hK : IsEvolvingHeatKernelOn g J K)
  {b : ℝ} (hb : IsGreatest J b) (p : M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
local notation "χ" => MetricFlow.conjugateHeatKernelOfGreatest
  (metricFlowOfRicciFlowOn hJ hflow hK) hb p
local notation "Q" => ofConjugateHeatFlowSupport (χ)

include hleft in
/-- Pointwise identification of the intrinsic support-flow heat kernel with the
original closed kernel for any recentered terminal pole. -/
theorem intrinsic_heat_eq (x : (Q).flow.SpaceTime) (s : J) (hsx : s < x.time)
    (y : (Q).flow.Slice s) : (Q).flow.regularPartHeatKernel x ⟨s,y⟩ =
      K x.point.val x.time y.val s := by
  let φ := ricciFlowHeatKernelSupportRegularChart hJ hleft hflow hK hb p
  have hsb : (s : ℝ) < b := lt_of_lt_of_le (show (s : ℝ) < x.time from hsx) (hb.2 x.time.2)
  have ho : (s : ℝ) ∈ φ.openTimes :=
    ⟨⟨s.2, hsb⟩, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (isOpen_Iio.mem_nhds hsb))⟩
  let e : M ≃ᵐ (Q).flow.Slice s :=
    { toFun := φ.slice ⟨s, ho.1⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by
        apply ((χ).restrictSupport_measurableEmbedding s).measurable_comp_iff.mp
        exact measurable_id
      measurable_invFun := ((χ).restrictSupport_measurableEmbedding s).measurable }
  have hKs := hK s x.time hsx (hJ.out s.2 x.time.2)
  have hc := (hKs.smooth.contMDiff_spatial le_rfl hsx le_rfl).continuous
  apply Eq.symm
  apply eq_regularPartHeatKernel_of_comap_eq_withDensity hJ hleft φ x ho hsx
    (hc.comp (continuous_const.prodMk continuous_id))
    (fun y => (hKs.positive s x.time le_rfl hsx le_rfl x.point.val y).le) _ y.val
  refine (e.map_symm (μ := (Q).flow.kernel s x.time hsx.le x.point)).symm.trans ?_
  refine ((χ).restrictSupport_map_kernel s x.time hsx.le x.point).trans ?_
  exact (metricFlowOfRicciFlowOn_kernel hJ hflow hK hsx.le (x.point.val : M)).trans
    (conjugateKernelMeasure_of_lt g K hsx (x.point.val : M))

include hleft in
/-- The two Perelman potentials agree before the terminal time. -/
theorem intrinsic_potential_eq (x : (Q).flow.SpaceTime) (s : J) (hsx : s < x.time)
    (y : (Q).flow.Slice s) : intrinsicEarlierPotential (Q).flow n x s y =
      kernelPotential (M := M) g K s x.time (x.point.val : M) y.val := by
  change -Real.log ((Q).flow.regularPartHeatKernel x ⟨s,y⟩ /
    perelmanDensityPrefactor n ((x.time : ℝ)-s)) = _
  have hKs := hK s x.time hsx (hJ.out s.2 x.time.2)
  rw [intrinsic_heat_eq hJ hleft hflow hK hb p x s hsx y,
    Real.log_div (hKs.positive s x.time le_rfl hsx le_rfl x.point.val y.val).ne'
      (prefactor_pos n (sub_pos.mpr hsx)).ne',log_prefactor _ (sub_pos.mpr hsx)]
  simp only [kernelPotential,finrank_euclideanSpace_fin]
  ring

/-- The actual embedding of the supported earlier slice transports the recentered
row to the original closed conjugate-kernel law. -/
theorem preserves_closed_row (x : (Q).flow.SpaceTime) (s : J) (hsx : s < x.time) :
    MeasurePreserving (fun y : (Q).flow.Slice s => (y.val : M))
      ((Q).flow.kernel s x.time hsx.le x.point)
      (conjugateKernelMeasure (M := M) g K x.time (x.point.val : M) s) :=
  ⟨((χ).restrictSupport_measurableEmbedding s).measurable,
    ((χ).restrictSupport_map_kernel s x.time hsx.le x.point).trans
      (metricFlowOfRicciFlowOn_kernel hJ hflow hK hsx.le (x.point.val : M))⟩

include hleft in
/-- Genuine square integrability of each recentered intrinsic support potential. -/
theorem memLp_intrinsic_potential (x : (Q).flow.SpaceTime) (s : J) (hsx : s < x.time) :
    MemLp (intrinsicEarlierPotential (Q).flow n x s) 2
      ((Q).flow.kernel s x.time hsx.le x.point) := by
  have hKs := hK s x.time hsx (hJ.out s.2 x.time.2)
  have hc := (kernelPotential_contMDiff hKs le_rfl hsx le_rfl (x.point.val : M)).continuous
  let : IsProbabilityMeasure (conjugateKernelMeasure g K x.time (x.point.val : M) s) :=
    hKs.isProbabilityMeasure_conjugate le_rfl hsx.le le_rfl (x.point.val : M)
  exact (memLp_congr_ae (Eventually.of_forall (intrinsic_potential_eq hJ hleft hflow hK hb p
    x s hsx))).mpr ((hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      |>.comp_measurePreserving (preserves_closed_row hJ hflow hK hb p x s hsx))

include hleft in
/-- Exact equality of native pointed Nash entropy and the intrinsic regular-part
kernel integral, with no curvature bounds or restriction on the recentered pole. -/
theorem intrinsic_nash_eq (x : (Q).flow.SpaceTime) (s : J) (hsx : s < x.time) :
    intrinsicEarlierNash (Q).flow n x s hsx =
      pointedNashEntropy (M := M) g K s x.time (x.point.val : M) := by
  have hKs := hK s x.time hsx (hJ.out s.2 x.time.2)
  have hc := (kernelPotential_contMDiff hKs le_rfl hsx le_rfl (x.point.val : M)).continuous
  let w := kernelPotential g K s x.time (x.point.val : M)
  have hwp := intrinsic_potential_eq hJ hleft hflow hK hb p x s hsx
  have hm := preserves_closed_row hJ hflow hK hb p x s hsx
  refine Eq.trans ?_ (pointedNashEntropy_eq_integral_potential hKs le_rfl hsx le_rfl
    (x.point.val : M)).symm
  unfold intrinsicEarlierNash kernelNashIntegral
  change (∫ y, intrinsicEarlierPotential (Q).flow n x s y
    ∂(Q).flow.kernel s x.time hsx.le x.point) - _ = _
  simp_rw [hwp]
  have hmap := integral_map (μ := (Q).flow.kernel s x.time hsx.le x.point)
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  exact congrArg₂ (· - ·) ((hmap.symm).trans (congrArg (fun m => ∫ y, w y ∂m) hm.map_eq))
    (by simp)

include hleft in
/-- Centered variance is invariant under the full support-slice coordinates. -/
theorem intrinsic_variance_eq (x : (Q).flow.SpaceTime) (s : J) (hsx : s < x.time) :
    variance (intrinsicEarlierPotential (Q).flow n x s) ((Q).flow.kernel s x.time hsx.le x.point) =
      variance (kernelPotential (M := M) g K s x.time (x.point.val : M))
        (conjugateKernelMeasure (M := M) g K x.time (x.point.val : M) s) := by
  have hKs := hK s x.time hsx (hJ.out s.2 x.time.2)
  have hc := (kernelPotential_contMDiff hKs le_rfl hsx le_rfl (x.point.val : M)).continuous
  have hm := preserves_closed_row hJ hflow hK hb p x s hsx
  have hmap := variance_map (μ := (Q).flow.kernel s x.time hsx.le x.point)
    hc.measurable.aemeasurable hm.measurable.aemeasurable
  refine (congrArg (fun w => variance w ((Q).flow.kernel s x.time hsx.le x.point))
    (funext (intrinsic_potential_eq hJ hleft hflow hK hb p x s hsx))).trans ?_
  exact hmap.symm.trans (congrArg (variance (kernelPotential g K s x.time (x.point.val : M)))
    hm.map_eq)

end BryantBlueprint.ClosedKernelSupport
