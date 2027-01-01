/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeAge
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalRows
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashOriginalDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual original regular-pole small-age potential means -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow DifferentialGeometry
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}

/-- Every occupied original native regular chart has an actual earlier
slice with the required normalized potential mean, at arbitrarily small
positive age. No Gaussian, integrability, covariance or tail premise is added. -/
theorem original_regular_pole_exists_small_age_potential_mean
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (φ : (P.originalOpenPairs none).flow.RegularChart) (p : φ.Carrier)
    (t : φ.times) (ht : (t : ℝ) ∈ φ.openTimes) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let F := (P.originalOpenPairs none).flow
    let pole := φ.toSpaceTime (p,t)
    ∃ (s : ℝ) (hs : s ∈ φ.openTimes) (hsp : s < (pole.time : ℝ)),
      (t : ℝ) - s < δ ∧
      let μ := F.kernel ⟨s,φ.times_subset hs.1⟩ pole.time hsp.le pole.point;
      -ε / 2 ≤ (∫ y, (-Real.log (F.regularPartHeatKernel pole
        ⟨⟨s,φ.times_subset hs.1⟩,y⟩) - (Module.finrank ℝ E : ℝ) / 2 *
          Real.log (4 * Real.pi * ((t : ℝ) - s))) ∂μ) - (Module.finrank ℝ E : ℝ) / 2 := by
  intro F pole
  have hpt : (pole.time : ℝ) = (t : ℝ) := rfl
  let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
  let S := P.original_strict_past_setting full conc
  let tF : (P.originalOpenPairs none).times := ⟨t,φ.times_subset t.2⟩
  have hdimφ := original_native_regular_chart_dim_four P hdim full hpole hH h17 hthree φ p tF ht
  have : Nontrivial φ.Coord := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [regularNativeCoordinate_finrank,hdimφ]
    norm_num)
  obtain ⟨C,hC,rows⟩ := original_small_age_potential_rows P hdim full hpole hH h17 hthree pole
  let r : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hr : ∀ n, 0 < r n := by intro n; dsimp only [r]; positivity
  have hrNN : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero,Function.comp_def] using
      (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp hrNN
  obtain ⟨B⟩ := original_exists_regularNativeKernelBlowup_limit
    P hdim full hpole hH h17 hthree φ p t ht r hr hlim
  have hI : (P.originalOpenPairs none).times.OrdConnected := by
    rw [P.originalOpenPairs_times full none]
    exact ordConnected_Iio
  have hIl : ∀ s ∈ (P.originalOpenPairs none).times,
      ∃ v ∈ (P.originalOpenPairs none).times, v < s := by
    intro s hs
    have hs' : s < h := (congrArg (fun A : Set ℝ => s ∈ A)
      (P.originalOpenPairs_times full none)).mp hs
    refine ⟨s - 1,?_,by linarith⟩
    apply (congrArg (fun A : Set ℝ => s - 1 ∈ A) (P.originalOpenPairs_times full none)).mpr
    change s - 1 < h
    linarith
  have hbefore : (t : ℝ) < h := (congrArg (fun A : Set ℝ => (t : ℝ) ∈ A)
    (P.originalOpenPairs_times full none)).mp (φ.times_subset t.2)
  have htI : (P.originalOpenPairs none).times ∈ 𝓝 (t : ℝ) :=
    (congrArg (fun A : Set ℝ => A ∈ 𝓝 (t : ℝ)) (P.originalOpenPairs_times full none)).mpr
      (Iio_mem_nhds hbefore)
  have hφ : φ.times ∈ 𝓝 (t : ℝ) := by
    have hp := ht.2
    rwa [nhdsWithin_eq_nhds.mpr htI] at hp
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hφ
  obtain ⟨c,hac,hct⟩ := exists_between hab.1
  obtain ⟨d,htd,hdb⟩ := exists_between hab.2
  have hc : c ∈ φ.times := hsub ⟨hac,hct.trans hab.2⟩
  have hd : d ∈ φ.times := hsub ⟨hab.1.trans htd,hdb⟩
  let δ₀ := min δ (min (1 / 8) (1 / (8 * Real.pi)))
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hRow : ∀ (s : ℝ) (hs : s ∈ φ.openTimes) (hsp : s < (pole.time : ℝ)),
      (t : ℝ) - s < δ₀ →
      let μ := F.kernel ⟨s,φ.times_subset hs.1⟩ pole.time hsp.le pole.point
      let pot (y : F.Slice ⟨s,φ.times_subset hs.1⟩) :=
        -Real.log (F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩) -
          (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * ((t : ℝ) - s))
      Integrable pot μ ∧ ∀ᵐ y ∂μ, -C ≤ pot y := by
    intro s hs hsp hsmall
    have hgap : (t : ℝ) - s < 1 / 4 := by
      have hle : δ₀ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hb : (t : ℝ) - s < 1 / (8 * Real.pi) :=
      hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : 8 * Real.pi * ((t : ℝ) - s) < 1 :=
      by simpa only [mul_comm] using
        (lt_div_iff₀ (by positivity : 0 < 8 * Real.pi)).mp hb
    have hsmall' : 4 * Real.pi * ((t : ℝ) - s) ≤ 1 := by linarith
    have hrw := rows ⟨s,φ.times_subset hs.1⟩ hsp hgap hsmall'
    simpa only [hpt,hdim,hdimφ,Nat.cast_ofNat] using hrw
  obtain ⟨s,hs,hsp,hsmall,hmean⟩ :=
    B.exists_small_age_potential_mean hI hIl (S.hConcentrated none)
      (S.isAlmostAlwaysIntrinsic none) hc hd hct htd hr hlim C hδ₀ (half_pos hε) hRow
  refine ⟨s,hs,hsp,hsmall.trans_le (min_le_left _ _),?_⟩
  simp only [hdim,hdimφ,Nat.cast_ofNat] at hmean ⊢
  linarith

end RicciFlow.VolumeDichotomy.Closing
