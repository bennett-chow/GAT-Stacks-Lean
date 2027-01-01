/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashEntropyComparison

/-! # One actual earlier age at a regular native pole -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Actual compact Gaussian cores and the same-row potential floor give an
actual earlier-age mean. The L1/floor inputs concern that literal kernel row;
they are independently supplied by the original full-mass atlas. -/
theorem RegularNativeKernelBlowupLimit.exists_small_age_potential_mean
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    [Nontrivial φ.Coord] (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    (C : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let pole := φ.toSpaceTime (p,t)
    (∀ (s : ℝ) (hs : s ∈ φ.openTimes) (hsp : s < (pole.time : ℝ)),
      (t : ℝ) - s < δ →
      let μ := F.kernel ⟨s,φ.times_subset hs.1⟩ pole.time hsp.le pole.point
      let f : F.Slice ⟨s,φ.times_subset hs.1⟩ → ℝ := fun y =>
        -Real.log (F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩) -
          (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - s))
      Integrable f μ ∧ ∀ᵐ y ∂μ, -C ≤ f y) →
    ∃ (s : ℝ) (hs : s ∈ φ.openTimes) (hsp : s < (pole.time : ℝ)),
      (t : ℝ) - s < δ ∧
      let μ := F.kernel ⟨s,φ.times_subset hs.1⟩ pole.time hsp.le pole.point
      (φ.dim : ℝ) / 2 - ε ≤ ∫ y,
        (-Real.log (F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩) -
          (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - s))) ∂μ := by
  intro pole hrow
  obtain ⟨R,hR,hcore⟩ :=
    B.exists_shifted_compact_entropy_core hI hIl hH hai hc hd hct htd hr hlim C hε
  simp only [regularNativeCoordinate_finrank] at hcore
  have hκ : Tendsto (fun n => (r (B.subsequence n) : ℝ)) atTop (𝓝 0) :=
    hlim.comp B.strictMono.tendsto_atTop
  have hsq : Tendsto (fun n => (r (B.subsequence n) : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hκ.pow 2
  have hclock : Tendsto (fun n => (t : ℝ) - (r (B.subsequence n) : ℝ) ^ 2)
      atTop (𝓝 (t : ℝ)) := by simpa only [sub_zero] using tendsto_const_nhds.sub hsq
  have htime := hclock.eventually (Ioo_mem_nhds hct htd)
  have hage := hsq.eventually (Iio_mem_nhds hδ)
  have hadmit := eventually_regularNativeCoordinate_closedBall_admitted φ p
    (fun n => (r (B.subsequence n) : ℝ)) hκ R
  obtain ⟨n,hcn,htn,han,hadn⟩ := (hcore.and (htime.and (hage.and hadmit))).exists
  let s := (t : ℝ) - (r (B.subsequence n) : ℝ) ^ 2
  have hrn : 0 < (r (B.subsequence n) : ℝ) := by exact_mod_cast hr (B.subsequence n)
  have hsTimes : s ∈ φ.times := φ.ordConnected_times.out hc hd ⟨htn.1.le,htn.2.le⟩
  have hneigh : φ.times ∈ 𝓝 s := by
    apply mem_of_superset (Ioo_mem_nhds htn.1 htn.2)
    intro z hz
    exact φ.ordConnected_times.out hc hd ⟨hz.1.le,hz.2.le⟩
  have hs : s ∈ φ.openTimes := ⟨hsTimes,mem_nhdsWithin_of_mem_nhds hneigh⟩
  have hsp : s < (pole.time : ℝ) := by
    change (t : ℝ) - (r (B.subsequence n) : ℝ) ^ 2 < (t : ℝ)
    nlinarith [sq_pos_of_pos hrn]
  have hgap : (t : ℝ) - s = (r (B.subsequence n) : ℝ) ^ 2 := by dsimp only [s]; ring
  have hsmall : (t : ℝ) - s < δ := by rw [hgap]; exact han
  have himage : (fun x => regularNativeCoordinateCenter φ p +
      (r (B.subsequence n) : ℝ) • x) '' Metric.closedBall (0 : φ.Coord) R ⊆
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) p).target := by
    rintro y ⟨x,hx,rfl⟩
    apply hadn
    rw [Metric.mem_closedBall,dist_eq_norm]
    simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hrn]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx) hrn.le
  have hdata := hrow s hs hsp hsmall
  rw [hgap] at hdata
  have hcomp := regularNativeKernelBlowup_compact_entropy_le_expectation hI hIl φ p t
    (r (B.subsequence n)) (hr (B.subsequence n)) hs
    (Metric.closedBall 0 R) (isCompact_closedBall _ _) himage C hdata.1 hdata.2
  refine ⟨s,hs,hsp,hsmall,?_⟩
  rw [hgap]
  linarith

end RicciFlow.VolumeDichotomy.Closing
