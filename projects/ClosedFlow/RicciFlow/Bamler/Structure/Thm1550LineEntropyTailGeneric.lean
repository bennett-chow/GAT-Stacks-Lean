/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550LineSliceMassVolumeProof
import RicciFlow.Bamler.Structure.Thm1560SurvivorTransportProof
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.MeasureTheory.WassersteinOne.PrimalVariance
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
import RicciFlow.MeasureTheory.MetricVariance.Moments

/-! # Theorem 15.50 (v): generic tools for the entropy superlevel tail

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430. Three generic facts on a metric flow `F`, used in
`Thm1550LineEntropyTailProof.lean`:

* `elc1550ET_isOpen_wassersteinLt`: for a base time `b` and a probability measure `μ` on `𝒳_b`,
  the set of points `y` with `b < 𝔱(y)` and `d_{W₁}(μ, ν_{y;b}) < A` is open in the natural
  topology (parabolic balls of small radius move `ν_{·;b}` by less than their radius);
* `elc1550ET_kernel_le_mul_sliceVolume`: for `S ⊆ ℛ` open in the slice `ℛ_u` with
  `K(x₀; ·) ≤ Kmax` on `S`, `ν_{x₀;u}(S) ≤ Kmax |S|_{g_u}` (`dν = K dg` chart-wise; the proof is
  that of `thm1550LineSliceMassVolume` with the bound used only on `S`);
* `elc1550ET_far_le`: on an `H`-concentrated flow, the points `x ∈ 𝒳_s` whose kernels at an
  earlier base time `b` are at `W₁`-distance `≥ ρ` from `ν_{z;b}` have `ν_{z;s}`-mass
  `≤ H (t - s) / ρ²` (monotonicity of `W₁` under the backward flow, `W₁ ≤ Var^{1/2}`, and
  Chebyshev against `∫ Var(δ_x, ν) dν(x) = Var(ν, ν) ≤ H (t - s)`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence MeasureTheory.ProbabilityMeasure
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

variable {I : Set ℝ}

/-- **Openness of a strict `W₁` condition at a fixed earlier base time** (natural topology). -/
theorem elc1550ET_isOpen_wassersteinLt (F : MetricFlow.{u} I) (b : I)
    (μ : ProbabilityMeasure (F.Slice b)) (A : ℝ≥0∞) :
    IsOpen {y : F.SpaceTime | ∃ hy : b < y.time,
      wassersteinOnePrimal μ (F.kernelProbability b y.time hy.le y.point) < A} := by
  rw [isOpen_natural_iff]
  rintro y ⟨hy, hc⟩
  obtain ⟨e, he, hbud⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hc
  have hgap : (0 : ℝ) < ((y.time : ℝ) - b) / 2 := by
    have : (b : ℝ) < y.time := hy
    linarith
  let r : ℝ≥0 := min e ⟨Real.sqrt (((y.time : ℝ) - b) / 2), Real.sqrt_nonneg _⟩
  have hr : 0 < r := lt_min (by exact_mod_cast he) (by
    change 0 < Real.sqrt (((y.time : ℝ) - b) / 2)
    exact Real.sqrt_pos.2 hgap)
  refine ⟨r, hr, fun r' hr' hle hb y' hy' => ?_⟩
  obtain ⟨hy'1, -, hy'c⟩ := hy'
  have hr2 : (r' : ℝ) ^ 2 ≤ ((y.time : ℝ) - b) / 2 := by
    have h1 : (r' : ℝ) ≤ Real.sqrt (((y.time : ℝ) - b) / 2) := by
      have := hle.trans (min_le_right _ _)
      exact_mod_cast this
    calc (r' : ℝ) ^ 2 ≤ Real.sqrt (((y.time : ℝ) - b) / 2) ^ 2 :=
          pow_le_pow_left₀ r'.coe_nonneg h1 2
      _ = _ := Real.sq_sqrt hgap.le
  let b' : I := ⟨(y.time : ℝ) - (r' ^ 2 : ℝ≥0), hb⟩
  have hbb' : b ≤ b' := by
    change (b : ℝ) ≤ (y.time : ℝ) - (r' ^ 2 : ℝ≥0)
    simp only [NNReal.coe_pow]
    linarith
  have hb'y : b' ≤ y.time := sub_le_self _ (r' ^ 2).coe_nonneg
  have hlt : b < y'.time := by
    refine lt_of_lt_of_le ?_ hy'1
    change (b : ℝ) < (y.time : ℝ) - (r' ^ 2 : ℝ≥0)
    simp only [NNReal.coe_pow]
    have : 0 < ((y.time : ℝ) - b) / 2 := hgap
    linarith
  refine ⟨hlt, ?_⟩
  have hm := F.wassersteinOnePrimal_kernel_mono_of_terminal_times b b' y.time y'.time hbb' hb'y
    hy'1 y.point y'.point
  have hyy : wassersteinOnePrimal (F.kernelProbability b y.time hy.le y.point)
      (F.kernelProbability b y'.time hlt.le y'.point) < (e : ℝ≥0∞) :=
    (hm.trans_lt hy'c).trans_le (ENNReal.coe_le_coe.2 (hle.trans (min_le_left _ _)))
  exact (wassersteinOnePrimal_triangle μ _ _).trans_lt
    ((add_le_add le_rfl hyy.le).trans_lt hbud)

/-- **Kernel mass against slice volume on an open set of a regular slice.** If `S ⊆ ℛ` is open
in `ℛ_u` and `K(x₀; ·) ≤ Kmax` on `S`, then `ν_{x₀;u}(S) ≤ Kmax |S|_{g_u}`. -/
theorem elc1550ET_kernel_le_mul_sliceVolume {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (x₀ : F.SpaceTime) {uu : ℝ} (hu : uu ∈ I) (hsx : uu < x₀.time) (S : Set F.regularPart)
    (hSo : IsOpen (((↑) : (thm1560Spacetime F hI hIn hcompat).slice uu → F.regularPart) ⁻¹' S))
    {Kmax : ℝ} (hK : ∀ w ∈ S, F.regularPartHeatKernel x₀ (w : F.SpaceTime) ≤ Kmax) :
    F.kernel ⟨uu, hu⟩ x₀.time hsx.le x₀.point
        {y | ∃ hy : (⟨⟨uu, hu⟩, y⟩ : F.SpaceTime) ∈ F.regularPart,
          (⟨_, hy⟩ : F.regularPart) ∈ S} ≤
      ENNReal.ofReal Kmax * (thm1560Spacetime F hI hIn hcompat).sliceVolume uu S := by
  classical
  set 𝓢 := thm1560Spacetime F hI hIn hcompat with h𝓢
  have hacc : IsLeftAccumulationTime I uu := isLeftAccumulationTime_of_leftOpen hI hIl hu
  set Q : Set (F.Slice ⟨uu, hu⟩) := {y | ∃ hy : (⟨⟨uu, hu⟩, y⟩ : F.SpaceTime) ∈ F.regularPart,
    (⟨_, hy⟩ : F.regularPart) ∈ S} with hQdef
  set ν := F.kernel ⟨uu, hu⟩ x₀.time hsx.le x₀.point with hν
  have hch : ∀ y : Q, ∃ (c : F.RegularChart) (h₂ : uu ∈ c.openTimes),
      (y : F.Slice ⟨uu, hu⟩) ∈ range (c.slice ⟨uu, h₂.1⟩) := by
    intro y
    obtain ⟨hy, -⟩ := y.2
    obtain ⟨c, hct, ⟨⟨p, q⟩, hpq⟩⟩ := hy
    have hq : (q : ℝ) = uu := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hpq
    have hqm : uu ∈ c.times := hq ▸ q.2
    refine ⟨c, ⟨hqm, hct⟩, p, ?_⟩
    have h := (c.eq_slice_of_toSpaceTime_eq (p := (p, q)) (t := ⟨uu, hqm⟩) (y := y.1) hpq).2
    exact h
  choose c h₂ hrange using hch
  have hbound : ∀ (y : Q) (Dset : Set (c y).Carrier), MeasurableSet[borel (c y).Carrier] Dset →
      (∀ p ∈ Dset, (c y).toRegularPartChart (p, ⟨uu, h₂ y⟩) ∈ S) →
      ν ((c y).slice ⟨uu, (h₂ y).1⟩ '' Dset) ≤ ENNReal.ofReal Kmax *
        riemannianVolumeMeasure (𝓡 (c y).dim) (c y).Carrier ((c y).metric uu) Dset := by
    intro y Dset hD hDS
    have hemb := (c y).measurableEmbedding_slice_of_leftAccumulation ⟨uu, (h₂ y).1⟩ hacc
    have e1 := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl (c y) x₀ (h₂ y) hsx
    rw [hν, ← hemb.comap_apply]
    erw [e1]
    rw [withDensity_apply _ hD]
    calc ∫⁻ p in Dset, ENNReal.ofReal (F.regularPartHeatKernel x₀
          ((c y).toSpaceTime (p, ⟨uu, (h₂ y).1⟩)))
          ∂riemannianVolumeMeasure (𝓡 (c y).dim) (c y).Carrier ((c y).metric uu)
        ≤ ∫⁻ _ in Dset, ENNReal.ofReal Kmax
          ∂riemannianVolumeMeasure (𝓡 (c y).dim) (c y).Carrier ((c y).metric uu) :=
          setLIntegral_mono' hD fun p hp => ENNReal.ofReal_le_ofReal (hK _ (hDS p hp))
      _ = _ := setLIntegral_const _ _
  let O : Q → Set (F.Slice ⟨uu, hu⟩) := fun y => range ((c y).slice ⟨uu, (h₂ y).1⟩)
  have hO : ∀ y, IsOpen (O y) := fun y =>
    ((c y).isOpenEmbedding_slice_of_leftAccumulation ⟨uu, (h₂ y).1⟩ hacc).isOpen_range
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · change ν Q ≤ _
    rw [hQe, measure_empty]
    exact zero_le
  have hcovT : ∀ y ∈ Q, ∃ i ∈ T, (y : F.Slice ⟨uu, hu⟩) ∈ O i := by
    intro y hy
    have h : y ∈ ⋃ i ∈ T, O i := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hrange ⟨y, hy⟩⟩
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 h
    exact ⟨i, hiT, hi⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hQne
    obtain ⟨i, hiT, -⟩ := hcovT y hy
    exact ⟨i, hiT⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  let A : ∀ n, Set (c (f n)).Carrier := fun n =>
    {p | (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) ∈ S}
  have hemb := fun n =>
    (c (f n)).measurableEmbedding_slice_of_leftAccumulation ⟨uu, (h₂ (f n)).1⟩ hacc
  have hA : ∀ n, MeasurableSet[borel (c (f n)).Carrier] (A n) := by
    intro n
    let _ : MeasurableSpace (c (f n)).Carrier := borel _
    have _ : BorelSpace (c (f n)).Carrier := ⟨rfl⟩
    have hopenS : IsOpen {p : (c (f n)).Carrier |
        (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) ∈ S} :=
      hSo.preimage (𝓢.isOpenEmbedding_chartSliceMap (φ := (c (f n)).toRegularPartChart)
        (h₂ (f n))).continuous
    exact hopenS.measurableSet
  let Iₙ : ℕ → Set (F.Slice ⟨uu, hu⟩) := fun n =>
    (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ '' A n
  have hIm : ∀ n, MeasurableSet (Iₙ n) := fun n => (hemb n).measurableSet_image.2 (hA n)
  have hQsub : Q ⊆ ⋃ n, Iₙ n := by
    intro y hy
    obtain ⟨i, hiT, p, hp⟩ := hcovT y hy
    rw [hf] at hiT
    obtain ⟨n, rfl⟩ := hiT
    obtain ⟨hy', hyS⟩ := hy
    refine mem_iUnion.2 ⟨n, p, ?_, hp⟩
    have hw : (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) = ⟨_, hy'⟩ := by
      apply Subtype.ext
      change (⟨⟨uu, _⟩, (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ p⟩ : F.SpaceTime) = _
      rw [hp]
    change (c (f n)).toRegularPartChart (p, ⟨uu, h₂ (f n)⟩) ∈ S
    rw [hw]
    exact hyS
  let J := disjointed Iₙ
  have hJm : ∀ n, MeasurableSet (J n) := MeasurableSet.disjointed hIm
  have hJdisj : Pairwise (Function.onFun Disjoint J) := disjoint_disjointed Iₙ
  let D : ∀ n, Set (c (f n)).Carrier := fun n => (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ ⁻¹' J n
  have hDA : ∀ n, D n ⊆ A n := by
    intro n p hp
    obtain ⟨p', hp', he⟩ := disjointed_subset Iₙ n hp
    rwa [← (c (f n)).injective_slice ⟨uu, (h₂ (f n)).1⟩ he]
  have hDm : ∀ n, MeasurableSet[borel (c (f n)).Carrier] (D n) := fun n => by
    let _ : MeasurableSpace (c (f n)).Carrier := borel _
    exact (hemb n).measurable (hJm n)
  have hJD : ∀ n, J n = (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ '' D n := fun n =>
    (image_preimage_eq_of_subset ((disjointed_subset Iₙ n).trans (image_subset_range _ _))).symm
  have hJν : ∀ n, ν (J n) ≤ ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c (f n)).dim)
      (c (f n)).Carrier ((c (f n)).metric uu) (D n) := fun n => by
    rw [hJD n]
    exact hbound (f n) (D n) (hDm n) fun p hp => hDA n hp
  have hvol := tsum_chart_volume_le_sliceVolume_of_isOpen 𝓢 hSo
    (fun n => (c (f n)).toRegularPartChart) (fun n => ⟨c (f n), rfl⟩) (fun n => h₂ (f n)) D hDm
    (fun n => by
      rintro x ⟨p, hp, ht', rfl⟩
      exact hDA n hp)
    (fun n m hnm => by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨p, hp, ht', rfl⟩ ⟨p', hp', ht'', hx⟩
      have h3 : (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ p =
          (c (f m)).slice ⟨uu, (h₂ (f m)).1⟩ p' :=
        (thm1560_point_eq_of_mk_eq (i := ⟨uu, hu⟩) (congrArg Subtype.val hx)).symm
      have hp'' : (c (f n)).slice ⟨uu, (h₂ (f n)).1⟩ p ∈ J m := by
        rw [h3]
        exact hp'
      exact disjoint_left.1 (hJdisj hnm) hp hp'')
  change ν Q ≤ _
  calc ν Q ≤ ν (⋃ n, Iₙ n) := measure_mono hQsub
    _ = ν (⋃ n, J n) := by rw [iUnion_disjointed]
    _ = ∑' n, ν (J n) := measure_iUnion hJdisj hJm
    _ ≤ ∑' n, ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c (f n)).dim)
          (c (f n)).Carrier ((c (f n)).metric uu) (D n) := ENNReal.tsum_le_tsum hJν
    _ = ENNReal.ofReal Kmax * ∑' n, riemannianVolumeMeasure (𝓡 (c (f n)).dim)
          (c (f n)).Carrier ((c (f n)).metric uu) (D n) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal Kmax * 𝓢.sliceVolume uu S := by
        gcongr
        exact hvol

/-- **The far part: Chebyshev for the backward `W₁` distance.** On an `H`-concentrated flow,
`ν_{z;s}({x : d_{W₁}(ν_{z;b}, ν_{x;b}) ≥ ρ}) ≤ H (t - s) / ρ²` for `b ≤ s ≤ t` and `ρ > 0`. -/
theorem elc1550ET_far_le (F : MetricFlow.{u} I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (b s t : I) (hbs : b ≤ s) (hst : s ≤ t) (z : F.Slice t) {ρ : ℝ≥0} (hρ : 0 < ρ) :
    F.kernel s t hst z {x | ¬ wassersteinOnePrimal (F.kernelProbability b t (hbs.trans hst) z)
        (F.kernelProbability b s hbs x) < (ρ : ℝ≥0∞)} ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s) / (ρ : ℝ) ^ 2) := by
  set ν := F.kernel s t hst z with hν
  let g : F.Slice s → ℝ≥0∞ := fun x => MeasureTheory.metricVariance (Measure.dirac x) ν
  have hgm : Measurable g := measurable_metricVariance_dirac_left ν
  have hsub : {x | ¬ wassersteinOnePrimal (F.kernelProbability b t (hbs.trans hst) z)
      (F.kernelProbability b s hbs x) < (ρ : ℝ≥0∞)} ⊆ {x | ((ρ : ℝ≥0∞)) ^ 2 ≤ g x} := by
    intro x hx
    have hx' : (ρ : ℝ≥0∞) ≤ _ := not_lt.1 hx
    have hm := F.wassersteinOnePrimal_kernel_mono_of_terminal_times b s t s hbs hst le_rfl z x
    have hk : (F.kernelProbability s s le_rfl x : Measure (F.Slice s)) = Measure.dirac x := by
      change F.kernel s s le_rfl x = Measure.dirac x
      rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]
    have hv := wassersteinOnePrimal_le_metricVariance_rpow_half
      (F.kernelProbability s t hst z) (F.kernelProbability s s le_rfl x)
    rw [hk, MeasureTheory.metricVariance_comm] at hv
    have h1 : (ρ : ℝ≥0∞) ≤ g x ^ (1 / (2 : ℝ)) := (hx'.trans hm).trans hv
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul] at h2
    norm_num at h2
    exact_mod_cast h2
  have hvar : ∫⁻ x, g x ∂ν = MeasureTheory.metricVariance ν ν := by
    simp only [g, metricVariance_dirac_left]
    rfl
  have hcon : MeasureTheory.metricVariance ν ν ≤ ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) := by
    have h := hH s t hst z z
    simpa using h
  have hρ2 : ((ρ : ℝ≥0∞)) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hρ.ne')
  have hρ2' : ((ρ : ℝ≥0∞)) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hρr : (0 : ℝ) < (ρ : ℝ) ^ 2 := by positivity
  calc ν _ ≤ ν {x | ((ρ : ℝ≥0∞)) ^ 2 ≤ g x} := measure_mono hsub
    _ ≤ (∫⁻ x, g x ∂ν) / ((ρ : ℝ≥0∞)) ^ 2 := meas_ge_le_lintegral_div hgm.aemeasurable hρ2 hρ2'
    _ ≤ ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) / ENNReal.ofReal ((ρ : ℝ) ^ 2) := by
        rw [hvar]
        gcongr
        rw [ENNReal.ofReal_pow ρ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ = ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s) / (ρ : ℝ) ^ 2) :=
        (ENNReal.ofReal_div_of_pos hρr).symm

end RicciFlow.Bamler.Structure
