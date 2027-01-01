/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CMZPointedSlice
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import Mathlib.Topology.UrysohnsLemma

/-! Compact kernel-test convergence on genuine pointed smooth charts supplies
positive kernel mass at the constructed CMZ source centers. The centers are
not arbitrary: they are the images of the target basepoint under those maps. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u} (𝓡 4)) : BorelSpace P.M := ⟨rfl⟩

/-- Extension by zero through an actual partial smooth convergence chart is
Borel measurable. No continuity across the chart boundary is required. -/
theorem pointedPullTest_measurable
    {X : PointedRiemannianSeq.{u} (𝓡 4)} {P : PointedRiemannianManifold.{u} (𝓡 4)}
    {φ : ℕ → ℕ} (Φ : PointedRiemannianConvergenceMaps X P φ) (n : ℕ)
    {f : P.M → ℝ} (hf : Continuous f) : Measurable (pointedPullTest Φ n f) := by
  classical
  exact (hf.continuousOn.comp (Φ.partialDiffeomorph n).contMDiffOn_invFun.continuousOn
    (Φ.partialDiffeomorph n).symm.mapsTo).measurable_piecewise continuousOn_const
      (Φ.partialDiffeomorph n).open_target.measurableSet

namespace CMZPointedSliceComparison
variable
    {F : Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))} {s : ℝ}
    {hs : ∀ o, s ∈ (F o).times}
    {R : ∀ n, RiemannianSliceRealization (I := 𝓡 4) ((F (some n)).flow.Slice ⟨s, hs (some n)⟩)}
    {R₀ : RiemannianSliceRealization (I := 𝓡 4) ((F none).flow.Slice ⟨s, hs none⟩)}
    (D : CMZPointedSliceComparison F hs R R₀)

/-- Positive mass of a fixed-radius actual native source ball follows from
CMZ's compact kernel-test convergence and full support of the target kernel.
All spatial integrability is proved from a bounded compact cutoff. -/
theorem exists_eventually_kernel_ball_mass :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      b ≤ (((F (some (D.subseq n))).conjugate.probability
        ⟨s, hs (some (D.subseq n))⟩ :
        Measure ((F (some (D.subseq n))).flow.Slice ⟨s, hs (some (D.subseq n))⟩))).real
          (Metric.ball ((R (D.subseq n)).identify (D.point (D.subseq n))) 3) := by
  classical
  let : LocallyCompactSpace R₀.model.M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) R₀.model.M
  let U := R₀.homeomorph ⁻¹' Metric.ball (R₀.identify R₀.model.basepoint) 1
  have hU : IsOpen U := Metric.isOpen_ball.preimage R₀.homeomorph.continuous
  have hpU : R₀.model.basepoint ∈ U := by simp [U]
  obtain ⟨f,hfone,hfc,hfs,hf⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (K := {R₀.model.basepoint}) isCompact_singleton hU (singleton_subset_iff.mpr hpU)
  have hfone' : f R₀.model.basepoint = 1 := hfone (mem_singleton _)
  let μ := ((F none).conjugate.probability ⟨s, hs none⟩ :
    Measure ((F none).flow.Slice ⟨s, hs none⟩))
  let q := fun y => f (R₀.identify.symm y)
  have hqcont : Continuous q := f.continuous.comp R₀.homeomorph.symm.continuous
  have hqint : Integrable q μ := (integrable_const (1 : ℝ)).mono'
    hqcont.measurable.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hf _).1]; exact (hf _).2)
  have hqpos : 0 < ∫ y, q y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun y => (hf _).1) hqint).mpr
    let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ μ).mpr
      ((F none).fullSupport ⟨s, hs none⟩)
    exact (isOpen_ne_fun hqcont continuous_const).measure_pos μ
      ⟨R₀.identify R₀.model.basepoint, by simp [q,hfone']⟩
  let α := ∫ y, q y ∂μ
  have htest := D.kernel_tests f f.continuous hfc
  have htestLower : ∀ᶠ n in atTop,
      α / 2 < ∫ y, pointedPullTest D.maps n f ((R (D.subseq n)).identify.symm y)
        ∂((F (some (D.subseq n))).conjugate.probability ⟨s, hs (some (D.subseq n))⟩ :
          Measure ((F (some (D.subseq n))).flow.Slice ⟨s, hs (some (D.subseq n))⟩)) :=
    htest.eventually (lt_mem_nhds (by change α / 2 < α; dsimp [α]; linarith))
  have href n : (D.metric.domain n).referenceMetric = (D.metric.domain n).limitMetric := by
    rw [D.canonical n]
    rfl
  have hcapture := D.maps.eventually_image_closed_ball_subset D.metric href R₀.metricComplete
    R₀.model.basepoint (A := 1) (L := 2) (by norm_num) (by norm_num)
  refine ⟨α / 2, half_pos hqpos, ?_⟩
  filter_upwards [htestLower,hcapture] with n hn hcap
  let ν := ((F (some (D.subseq n))).conjugate.probability ⟨s, hs (some (D.subseq n))⟩ :
    Measure ((F (some (D.subseq n))).flow.Slice ⟨s, hs (some (D.subseq n))⟩))
  let ψ := fun y => pointedPullTest D.maps n f ((R (D.subseq n)).identify.symm y)
  let B := Metric.ball ((R (D.subseq n)).identify (D.point (D.subseq n))) 3
  have hψm : Measurable ψ := (pointedPullTest_measurable D.maps n f.continuous).comp
    (R (D.subseq n)).measurableEquiv.symm.measurable
  have hψb (y) : ψ y ∈ Icc (0 : ℝ) 1 := by
    dsimp [ψ,pointedPullTest]
    split_ifs
    · exact hf _
    · exact ⟨le_refl _, zero_le_one⟩
  have hψi : Integrable ψ ν := (integrable_const (1 : ℝ)).mono'
    hψm.aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψb y).1]
      exact (hψb y).2)
  have hψB (y) : ψ y ≤ B.indicator (fun _ => (1 : ℝ)) y := by
    by_cases hy : y ∈ B
    · simpa only [indicator_of_mem hy] using (hψb y).2
    · rw [indicator_of_notMem hy]
      have hz : ψ y = 0 := by
        by_contra hz
        let a := (R (D.subseq n)).identify.symm y
        have hψeq : ψ y = if a ∈ D.maps.target n then
            f ((D.maps.partialDiffeomorph n).symm a) else 0 := rfl
        have ha : a ∈ D.maps.target n := by
          by_contra ha
          exact hz (by rw [hψeq, ite_eq_right ha])
        let u := (D.maps.partialDiffeomorph n).symm a
        have hfu : f u ≠ 0 := by simpa only [hψeq, ite_eq_left ha, u] using hz
        have huU : u ∈ U := hfs (subset_tsupport f hfu)
        have hu : u ∈ riemannianClosedBallOf R₀.model.metric R₀.model.basepoint 1 := by
          change riemannianEDistOf R₀.model.metric R₀.model.basepoint u ≤ ENNReal.ofReal 1
          rw [← R₀.edist_eq, edist_dist]
          have hd : dist (R₀.identify R₀.model.basepoint) (R₀.identify u) < 1 := by
            simpa only [U, mem_preimage, Metric.mem_ball,
              RiemannianSliceRealization.homeomorph_apply, dist_comm] using huU
          exact ENNReal.ofReal_le_ofReal hd.le
        have him := hcap.2 (mem_image_of_mem (D.maps.map n) hu)
        change riemannianEDistOf (R (D.subseq n)).model.metric
          (D.maps.partialDiffeomorph n R₀.model.basepoint)
          (D.maps.partialDiffeomorph n u) ≤ ENNReal.ofReal (2*1) at him
        rw [D.maps.basepoint_map n] at him
        have hright := (D.maps.partialDiffeomorph n).right_inv ha
        change (D.maps.partialDiffeomorph n).toPartialEquiv
          ((D.maps.partialDiffeomorph n).symm.toPartialEquiv a) = a at hright
        change riemannianEDistOf (R (D.subseq n)).model.metric (D.point (D.subseq n))
          (D.maps.partialDiffeomorph n u) ≤ ENNReal.ofReal (2*1) at him
        have hima : riemannianEDistOf (R (D.subseq n)).model.metric
            (D.point (D.subseq n)) a ≤ ENNReal.ofReal (2*1) := by
          simpa only [u, hright] using him
        have hnativ : edist ((R (D.subseq n)).identify (D.point (D.subseq n))) y ≤
            ENNReal.ofReal (2*1) := by
          calc
            _ = edist ((R (D.subseq n)).identify (D.point (D.subseq n)))
                ((R (D.subseq n)).identify a) := by simp only [a, Equiv.apply_symm_apply]
            _ = _ := (R (D.subseq n)).edist_eq _ _
            _ ≤ _ := hima
        have : y ∈ B := by
          change dist y ((R (D.subseq n)).identify (D.point (D.subseq n))) < 3
          rw [dist_comm]
          have hd := (ENNReal.toReal_le_toReal (edist_ne_top _ _)
            ENNReal.ofReal_ne_top).mpr hnativ
          simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2*1),
            ← dist_edist] at hd
          linarith
        exact hy this
      exact hz.le
  have hle := integral_mono hψi
    ((integrable_const (1 : ℝ)).indicator Metric.isOpen_ball.measurableSet)
    hψB
  rw [integral_indicator_const (1 : ℝ) Metric.isOpen_ball.measurableSet,
    smul_eq_mul, mul_one] at hle
  exact hn.le.trans hle

end CMZPointedSliceComparison
end RicciFlow.VolumeDichotomy
