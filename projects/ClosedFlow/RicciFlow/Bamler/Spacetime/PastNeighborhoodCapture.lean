/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.OpenParabolic
import DifferentialGeometry.Geometry.Metric.Family.DistanceContinuity
/-! # Capture by nearby centers' past parabolic neighborhoods
At an interior time, a point lies in every sufficiently nearby same-time or
future center's ordinary parabolic neighborhood with fixed positive spatial
radius and past duration. The neighborhood of centers is independent of their
positive future durations. Distances and survival use the actual atlas spacetime.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal Topology Manifold ContDiff
universe u
namespace RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
/-- Fixed positive spatial and past margins capture an interior-time point from all
nearby centers at the same or a later time, for every positive future duration. -/
theorem eventually_mem_openParabolicNbhd_of_time_le
    (𝓢 : RicciFlowSpacetime I 𝓜) {x : 𝓜} (hx : 𝓢.time x ∈ interior I)
    {D Tm : ℝ} (hD : 0 < D) (hm : 0 < Tm) :
    ∀ᶠ y in 𝓝 x, 𝓢.time x ≤ 𝓢.time y →
      ∀ Tp : ℝ, 0 < Tp → x ∈ 𝓢.openParabolicNbhd y D Tm Tp := by
  obtain ⟨φ, hφ, ⟨p, t⟩, hpt⟩ := 𝓢.exists_mem_range x
  have hxt : 𝓢.time x = t := φ.time_eq_of_apply_eq hpt
  have hI : I ∈ 𝓝 (t : ℝ) := by
    rw [← hxt]
    exact mem_interior_iff_mem_nhds.mp hx
  have htimes : φ.times ∈ 𝓝 (t : ℝ) := by
    have h := φ.times_mem_nhdsWithin t t.2
    rw [nhdsWithin_eq_nhds.mpr hI] at h
    exact h
  obtain ⟨a, b, hab, hwin, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds htimes
  have hab' : a ≤ b := hab.1.trans hab.2
  have hsmooth := (φ.isRicciFlowOn.locallySmooth a (hsub (left_mem_Icc.mpr hab'))
    b (hsub (right_mem_Icc.mpr hab')) hab').metricFamilySmoothOn hab'
  have hquad := metricTimeBundleQuad_cont_of_metricFamilySmoothOn φ.metric hsmooth
    (Subset.refl (Icc a b))
  have hc := continuousAt_riemannianEDistOf_center φ.metric hwin hquad p
  have hpairs : Continuous (fun q : φ.Carrier × φ.times => ((q.2 : ℝ), q.1)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have hd : ∀ᶠ q : φ.Carrier × φ.times in 𝓝 (p, t),
      riemannianEDistOf (φ.metric q.2) p q.1 < ENNReal.ofReal D := by
    have hh : Tendsto (fun q : φ.Carrier × φ.times => ((q.2 : ℝ), q.1))
        (𝓝 (p, t)) (𝓝 ((t : ℝ), p)) := hpairs.continuousAt.tendsto
    have h0 : riemannianEDistOf (φ.metric t) p p < ENNReal.ofReal D := by
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hD
    exact (hc.tendsto.comp hh).eventually (Iio_mem_nhds h0)
  have htime : ∀ᶠ q : φ.Carrier × φ.times in 𝓝 (p, t), (q.2 : ℝ) < t + Tm :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      (Iio_mem_nhds (by dsimp; linarith))
  rw [← hpt, ← φ.isOpenEmbedding.map_nhds_eq]
  change ∀ᶠ q : φ.Carrier × φ.times in 𝓝 (p, t), _
  filter_upwards [hd, htime] with q hdq htq
  intro hle Tp hp
  have hle' : (t : ℝ) ≤ q.2 := by simpa only [φ.time_apply] using hle
  have hdist : 𝓢.sliceEDist (q.2 : ℝ) (φ q) (φ (p, q.2)) < ENNReal.ofReal D := by
    have hh := (𝓢.sliceEDist_le hφ q.1 p q.2 rfl).trans_lt
      (by simpa only [riemannianEDistOf_comm] using hdq)
    exact hh
  have hball : φ (p, q.2) ∈ 𝓢.sliceBall (φ q) D :=
    ⟨by simp only [φ.time_apply], by simpa only [φ.time_apply] using hdist⟩
  refine ⟨𝓢.mem_parabolicNbhd.mpr ⟨φ (p, q.2), hball, t, ?_,
    survivesTo_chart_of_mem_times hφ p q.2.2 t.2⟩, ?_⟩
  · simp only [φ.time_apply, mem_Icc]
    constructor <;> linarith
  · simp only [mem_ofPred_eq, φ.time_apply, mem_Ioo]
    constructor <;> linarith
end RicciFlow.Geometry.RicciFlowSpacetime
