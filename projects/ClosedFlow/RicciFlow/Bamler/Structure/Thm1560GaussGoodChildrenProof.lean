/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitGaussianGoodProof
import RicciFlow.Bamler.Structure.Thm1560WorldlinePStarProof
import RicciFlow.Bamler.MetricFlow.TimeContinuityResidualPast
import RicciFlow.Bamler.MetricFlow.TimeContinuityAmbientIntegral
import RicciFlow.Bamler.MetricFlow.ConjugateWitness
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness
import RicciFlow.MeasureTheory.WassersteinOne.PairComparison

/-! # The children of the good-time limit Gaussian bound

* `thm1560ChartKernelConcentration`: `Thm1560ChartKernelConcentrationStatement` (Bamler II,
  `synthflow31-arxiv-2.tex`, `Lem_HK_regular_weak`(a), l.5193–5246), from the dimension-free
  Proposition 9.16(a), `RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_
  isHConcentrated`, on a compact chart slab `[t, b]`.
* `pastContinuousKernelTransportLower`: in an `H`-concentrated flow, past continuous at `t₀`,
  `d_{W₁}(ν_{z;t₀}, δ_x) ≤ d_{W₁}(ν_{z;s}, ν_{x;s}) + ε` for `s < t₀` near `t₀` (Bamler II,
  `Thm_future_cont_equiv`(e), past version, l.2247–2277).
* `thm1560KernelTransportGood`: `Thm1560KernelTransportGoodStatement`, with `ψ = id` and `N` the
  countable set of discontinuity times (`Cor_met_flow_cont_ae`, l.2302), by the time-window
  argument of `Thm1560KernelTransportLiminfProof.lean` applied at one pair. Neither
  `Thm1560KernelTransportLiminfStatement` nor `Thm1560LimitKernelPastLimitStatement` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow ProbabilityTheory
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Kernels concentrate along a chart line, in one flow.** For a regular chart `φ` of an
`H`-concentrated, almost always intrinsic flow over a left-open interval, a chart point `p`,
a chart time `t` and chart times `sⱼ ≥ t` with `sⱼ → t`:
`d_{W₁}(δ_{φ_t(p)}, ν_{φ_{sⱼ}(p); t}) → 0` (Bamler II, Proposition 9.16(a), on a slab `[t, b]`). -/
theorem tendsto_wassersteinOnePrimal_dirac_kernel_chart {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic) (c : F.RegularChart)
    (m : c.Carrier) (t : c.times) (s : ℕ → c.times) (hts : ∀ j, (t : ℝ) ≤ s j)
    (hst : Tendsto (fun j => (s j : ℝ)) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun j => wassersteinOnePrimal
      (Measure.dirac (c.slice t m)).toProbabilityMeasure
      (F.kernelProbability ⟨t, c.times_subset t.2⟩ ⟨s j, c.times_subset (s j).2⟩
        (hts j) (c.slice (s j) m))) atTop (𝓝 0) := by
  -- the value at an equal time vanishes
  have hzero : ∀ (u : c.times) (h : (t : ℝ) ≤ u), u = t →
      wassersteinOnePrimal (Measure.dirac (c.slice t m)).toProbabilityMeasure
        (F.kernelProbability ⟨t, c.times_subset t.2⟩ ⟨u, c.times_subset u.2⟩ h
          (c.slice u m)) = 0 := by
    rintro u h rfl
    rw [show F.kernelProbability ⟨u, c.times_subset u.2⟩ ⟨u, c.times_subset u.2⟩ h
        (c.slice u m) = (Measure.dirac (c.slice u m)).toProbabilityMeasure from
      F.kernelProbability_self _ _]
    exact wassersteinOnePrimal_self _
  by_cases hb : ∃ b ∈ c.times, (t : ℝ) < b
  swap
  · push Not at hb
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    exact (hzero (s j) (hts j) (Subtype.ext (le_antisymm (hb _ (s j).2) (hts j)))).symm
  obtain ⟨b, hbc, htb⟩ := hb
  obtain ⟨R₀, hR₀, hK₀, -⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (c.metric b) m (univ_mem : (univ : Set c.Carrier) ∈ 𝓝 m)
  obtain ⟨C₀, hC₀, hcurv⟩ := c.exists_curvDerivNorm_le_of_isCompact t.2 hbc htb hK₀
  set Λ := slabDistortion c.dim C₀ t b with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_slabDistortion hC₀ htb.le
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 (by linarith)
  set r : ℝ := min (R₀ / Real.sqrt Λ) (1 / Real.sqrt (C₀ + 1)) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r * Real.sqrt Λ ≤ R₀ := (le_div_iff₀ hsΛ).1 (min_le_left _ _)
  have hrC : C₀ ≤ (r ^ 2)⁻¹ := by
    have hr2 : r ^ 2 ≤ 1 / (C₀ + 1) := by
      have h := pow_le_pow_left₀ hr.le (min_le_right _ _ : r ≤ 1 / Real.sqrt (C₀ + 1)) 2
      rwa [div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ C₀ + 1 by linarith)] at h
    have h := (le_one_div (pow_pos hr 2) (show (0 : ℝ) < C₀ + 1 by linarith)).1 hr2
    rw [one_div] at h
    linarith
  obtain ⟨Ca, hCa, hW⟩ :=
    RegularChart.exists_wassersteinOnePrimal_dirac_kernel_le_mul_sqrt_of_isHConcentrated.{u}
      H ((b - t) / r ^ 2)
  have hev : ∀ᶠ j in atTop, (s j : ℝ) ≤ b := hst.eventually (eventually_le_nhds htb)
  have hup : Tendsto (fun j => ENNReal.ofReal (Ca * Real.sqrt ((s j : ℝ) - t))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun j => (s j : ℝ) - t) atTop (𝓝 0) := by
      simpa using hst.sub_const (t : ℝ)
    simpa using (h1.sqrt).const_mul Ca
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with j hj
  have hj' : (s j : ℝ) ∈ Icc (t : ℝ) b := ⟨hts j, hj⟩
  obtain ⟨hc, hk⟩ := c.kernelSpeed_hyps_of_curvDerivNorm_le t.2 hbc htb hK₀ hcurv hrR hrC hj'
  have hT : (s j : ℝ) - t ≤ (b - t) / r ^ 2 * r ^ 2 := by
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  exact hW F hI hIl hH hai c m ⟨t, c.times_subset t.2⟩ ⟨s j, c.times_subset (s j).2⟩ t.2
    (s j).2 (hts j) hr hT hc hk

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Thm1560ChartKernelConcentrationStatement`** (Bamler II, `Lem_HK_regular_weak`(a),
l.5193–5246). The limit is `H_n`-concentrated (`CompactnessBounds`) and intrinsic
(`thm1560_isIntrinsic`) over the left-open `(-∞, 0]`; apply
`tendsto_wassersteinOnePrimal_dirac_kernel_chart`. -/
theorem thm1560ChartKernelConcentration : Thm1560ChartKernelConcentrationStatement.{u} E := by
  intro _ Y Z _ φ R C hZ c m t s hts hst
  have hH := (hZ.2.2.2.1 ∅ (empty_subset _)).concentrated
  have hai : R.flow.IsAlmostAlwaysIntrinsic := (thm1560_isIntrinsic hZ).isAlmostAlwaysIntrinsic
  have hI : R.times.OrdConnected := by
    rw [hZ.2.1]
    exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hZ.2.1]
    intro t ht
    exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩
  exact tendsto_wassersteinOnePrimal_dirac_kernel_chart hI hIl hH hai c m t s hts hst

/-! ## The good-time kernel transport -/

/-- **Child (Bamler II, Theorem 4.9(e), past version): left limit of the two-point kernel
transport at a past continuity time.** In an `H`-concentrated metric flow, past continuous at
`t₀`, for `z` with `t₀ ≤ 𝔱z`, `x ∈ 𝒳_{t₀}` and `ε > 0`, there is `s₀ < t₀` with
`d_{W₁}(ν_{z;t₀}, δ_x) ≤ d_{W₁}(ν_{z;s}, ν_{x;s}) + ε` for every `s ∈ (s₀, t₀)`.

*Why true.* Bamler II (`synthflow31-arxiv-2.tex`), `Thm_future_cont_equiv`(e), l.2247–2262,
past version (l.2275–2277: apply the theorem to `𝒳_{≤ t₀}`; the support assumption may be
dropped), formalized as `isPastContinuousAt_iff_hasSimultaneousAmbientAt`. It gives one
neighbourhood and, for `s < t₀` near `t₀`, isometric embeddings `φ⁰_s`, `φ_s` of `𝒳_{t₀}`, `𝒳_s`
into one space `Z_s` such that for **every** finite-variance conjugate heat flow `μ` through
`t₀`, `d_{W₁}^{Z_s}((φ⁰_s)_* μ_{t₀}, (φ_s)_* μ_s) → 0` as `s ↗ t₀`. Apply it to the two flows
`ν_z` and `ν_x` on `𝒳_{≤ t₀}` (finite variance by `H`-concentration). The triangle inequality
in `Z_s` (`wassersteinOnePrimal_le_add_map_costs`) gives
`d_{W₁}(ν_{z;t₀}, δ_x) ≤ d_{W₁}(ν_{z;s}, ν_{x;s}) + o(1)`. Only past continuity at `t₀` is used;
this fails at a discontinuity time (`Ex_neckpinch_continuity`, l.2309). -/
def PastContinuousKernelTransportLowerStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (H : ℝ≥0), F.IsHConcentrated H →
  ∀ (t₀ : I), F.IsPastContinuousAt t₀ →
  ∀ (z : F.SpaceTime) (hz : t₀ ≤ z.time) (x : F.Slice t₀) (ε : ℝ≥0∞), 0 < ε →
    ∃ s₀ : ℝ, s₀ < (t₀ : ℝ) ∧ ∀ (s : I) (hs : s ≤ t₀), s₀ < (s : ℝ) → (s : ℝ) < t₀ →
      wassersteinOnePrimal (F.kernelProbability t₀ z.time hz z.point)
          (Measure.dirac x).toProbabilityMeasure ≤
        wassersteinOnePrimal (F.kernelProbability s z.time (hs.trans hz) z.point)
          (F.kernelProbability s t₀ hs x) + ε

/-- **The kernel transport `liminf` at one regular pair, from the left limit at that pair.** The
argument of `thm1560KernelTransportLiminf_of_pastLimit` (Bamler III, l.4650–4660), used at one
pair `z`, `x` only: a time-window volume count finds a time `s` near `𝔱x` at which both row
point convergences hold, and the triangle inequality in the ambient finishes. -/
theorem thm1560_kernelTransport_le_liminf_of_pastLimit [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (z x : R.flow.regularPart)
    (hxz : (x : R.flow.SpaceTime).time ≤ (z : R.flow.SpaceTime).time)
    (hxlt : ((x : R.flow.SpaceTime).time : ℝ) < ((z : R.flow.SpaceTime).time : ℝ))
    (hP : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, s₀ < ((x : R.flow.SpaceTime).time : ℝ) ∧
        ∀ (s : R.times) (hsx : s ≤ (x : R.flow.SpaceTime).time), s₀ < (s : ℝ) →
          (s : ℝ) < ((x : R.flow.SpaceTime).time : ℝ) →
          wassersteinOnePrimal
              (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
              (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
            wassersteinOnePrimal
              (R.flow.kernelProbability s _ (hsx.trans hxz) (z : R.flow.SpaceTime).point)
              (R.flow.kernelProbability s _ hsx (x : R.flow.SpaceTime).point) + ε)
    (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time)
    (ha : LimitRowPointConverges C (z : R.flow.SpaceTime) a)
    (hb : LimitRowPointConverges C (x : R.flow.SpaceTime) b) :
    wassersteinOnePrimal
        (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
        (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
      liminf (fun k => wassersteinOnePrimal
        ((Z (φ k)).slabPair.flow.kernelProbability _ _ (hab k) (a k).point)
        (Measure.dirac (b k).point).toProbabilityMeasure) atTop := by
  set T : ℝ := ((x : R.flow.SpaceTime).time : ℝ) with hT
  set f : ℕ → ℝ≥0∞ := fun k => wassersteinOnePrimal
    ((Z (φ k)).slabPair.flow.kernelProbability _ _ (hab k) (a k).point)
    (Measure.dirac (b k).point).toProbabilityMeasure with hf
  have key : ∀ e : ℝ≥0∞, 0 < e → liminf f atTop ≠ ⊤ →
      wassersteinOnePrimal
          (R.flow.kernelProbability _ _ hxz (z : R.flow.SpaceTime).point)
          (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
        liminf f atTop + ((e + e) + (e + e)) := by
    intro e he hL
    obtain ⟨s₀, hs₀, hP'⟩ := hP e he
    set c : ℝ := (2 * s₀ + T) / 3 with hc
    set d : ℝ := (s₀ + 2 * T) / 3 with hd
    have hcd : c < d := by rw [hc, hd]; linarith
    have hs₀c : s₀ < c := by rw [hc]; linarith
    have hdT : d < T := by rw [hd]; linarith
    have hRt : R.times = Iic 0 := hZ.2.1
    have hT0 : T ≤ 0 := by
      have h : T ∈ R.times := (x : R.flow.SpaceTime).time.2
      rw [hRt] at h
      exact h
    have hmR : ∀ t : ℝ, t ≤ 0 → t ∈ R.times := fun t ht => by rw [hRt]; exact ht
    have hwz : Icc c d ⊆ R.times ∩ Iio ((z : R.flow.SpaceTime).time : ℝ) :=
      fun t ht => ⟨hmR t (by linarith [ht.2]), mem_Iio.2 (by linarith [ht.2])⟩
    have hwx : Icc c d ⊆ R.times ∩ Iio T :=
      fun t ht => ⟨hmR t (by linarith [ht.2]), mem_Iio.2 (by linarith [ht.2])⟩
    obtain ⟨-, -, Ea, -, hevA, hvolA, hWA⟩ :=
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 ha).2 c d hwz
    obtain ⟨-, -, Eb, -, hevB, hvolB, hWB⟩ :=
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hb).2 c d hwx
    have hfreq : ∃ᶠ k in atTop, f k < liminf f atTop + e :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL he.ne')
    have hvol : ∀ᶠ k in atTop, volume (Ea k) + volume (Eb k) < ENNReal.ofReal (d - c) := by
      have h := hvolA.add hvolB
      rw [add_zero] at h
      exact h.eventually_lt_const (ENNReal.ofReal_pos.2 (by linarith))
    obtain ⟨k, hfk, ⟨-, hA2, -⟩, ⟨-, hB2, hB3⟩, hAk, hBk, hvk⟩ :=
      (hfreq.and_eventually (hevA.and (hevB.and ((hWA e he).and ((hWB e he).and hvol))))).exists
    obtain ⟨s, hsI, hsA, hsB⟩ : ∃ s ∈ Icc c d, s ∉ Ea k ∧ s ∉ Eb k := by
      by_contra! hno
      have hsub : Icc c d ⊆ Ea k ∪ Eb k := fun t ht =>
        (em (t ∈ Ea k)).elim Or.inl fun h => Or.inr (hno t ht h)
      have h := (measure_mono (μ := volume) hsub).trans (measure_union_le (Ea k) (Eb k))
      rw [Real.volume_Icc] at h
      exact lt_irrefl _ (h.trans_lt hvk)
    have hsT : s < T := hsI.2.trans_lt hdT
    have hs0 : s ≤ 0 := by linarith [hsI.2]
    have hmB : s ∈ ((R.times ∩ Iio T) ∩ (Iic (0 : ℝ) ∩ Icc c d)) \ Eb k :=
      ⟨⟨⟨hmR s hs0, hsT⟩, hs0, hsI⟩, hsB⟩
    have hmA : s ∈ ((R.times ∩ Iio ((z : R.flow.SpaceTime).time : ℝ)) ∩
        (Iic (0 : ℝ) ∩ Icc c d)) \ Ea k :=
      ⟨⟨⟨hmR s hs0, hsT.trans hxlt⟩, hs0, hsI⟩, hsA⟩
    have hrowB := (Set.ext_iff.1 hB2 s).2 hmB
    have hrowA := (Set.ext_iff.1 hA2 s).2 hmA
    have hcB := hB3 hmB
    have eA := hAk s hrowA.1.1 hmA.1.1 hcB hsA
    have eB := hBk s hrowB.1.1 hmB.1.1 hcB hsB
    have hs0R : s ∈ R.times := hmR s hs0
    have hsx : (⟨s, hs0R⟩ : R.times) ≤ (x : R.flow.SpaceTime).time := hsT.le
    have hsb : (⟨s, hrowB.1.1.1⟩ : (Z (φ k)).slabPair.times) ≤ (b k).time := hrowB.1.1.2.le
    have hi := (C.restrictTime (inter_subset_left : Iic (0 : ℝ) ∩ Icc c d ⊆ Iic (0 : ℝ))
      ).isometry_embedding none ⟨s, hcB.2⟩
    have hj := (C.restrictTime (inter_subset_left : Iic (0 : ℝ) ∩ Icc c d ⊆ Iic (0 : ℝ))
      ).isometry_embedding (some k) ⟨s, hcB.1⟩
    have hlip := wassersteinOnePrimal_kernel_le_dirac (Z (φ k)).slabPair.flow
      ⟨s, hrowB.1.1.1⟩ (b k).time (a k).time hsb (hab k) (a k).point (b k).point
    have tri := wassersteinOnePrimal_le_add_map_costs
      (R.flow.kernelProbability ⟨s, hs0R⟩ _ (hsx.trans hxz) (z : R.flow.SpaceTime).point)
      (R.flow.kernelProbability ⟨s, hs0R⟩ _ hsx (x : R.flow.SpaceTime).point)
      ((Z (φ k)).slabPair.flow.kernelProbability ⟨s, hrowB.1.1.1⟩ _ (hsb.trans (hab k))
        (a k).point)
      ((Z (φ k)).slabPair.flow.kernelProbability ⟨s, hrowB.1.1.1⟩ _ hsb (b k).point) hi hj
    have eA' := (wassersteinOnePrimal_comm _ _).trans_le eA
    have eB' := (wassersteinOnePrimal_comm _ _).trans_le eB
    have hPs := hP' ⟨s, hs0R⟩ hsx (hs₀c.trans_le hsI.1) hsT
    calc _ ≤ _ := hPs
      _ ≤ (f k + (e + e)) + e := by
          gcongr
          exact tri.trans (add_le_add hlip (add_le_add eA' eB'))
      _ ≤ (liminf f atTop + e + (e + e)) + e :=
          add_le_add (add_le_add hfk.le le_rfl) le_rfl
      _ = liminf f atTop + ((e + e) + (e + e)) := by ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hL => ?_
  have he : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 / 2 :=
    ENNReal.half_pos (ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne')).ne'
  have h := key _ he hL.ne
  rwa [ENNReal.add_halves, ENNReal.add_halves] at h

/-- **`Thm1560KernelTransportGoodStatement` over the past-continuity child.** Take `ψ = id` and
`N` the times at which `R.flow` is not time continuous: countable, hence null (Bamler II,
`Cor_met_flow_cont_ae`, l.2302, as `MetricFlowPair.countable_not_isTimeContinuousAt`; `R` is
`H_n`-concentrated). At `𝔱x ∉ N` the flow is past continuous, so the child gives the left limit
at the pair `z`, `x`, and `thm1560_kernelTransport_le_liminf_of_pastLimit` concludes. -/
theorem thm1560KernelTransportGood_of_pastContinuity
    (hP : PastContinuousKernelTransportLowerStatement.{u}) :
    Thm1560KernelTransportGoodStatement.{u} E := by
  intro _ Y Z _ φ R C hZ z a ha
  have hH := (hZ.2.2.2.1 ∅ (empty_subset _)).concentrated
  refine ⟨Subtype.val '' {t : R.times | ¬ R.flow.IsTimeContinuousAt t}, id,
    ((R.countable_not_isTimeContinuousAt hH).image _).measure_zero _, strictMono_id, ?_⟩
  intro x hxz hxlt hxN b hab hb
  have hc : R.flow.IsTimeContinuousAt (x : R.flow.SpaceTime).time := by
    by_contra h
    exact hxN ⟨_, h, rfl⟩
  have hpast := MetricFlow.IsTimeContinuousAt.past R.flow _ hc
  exact thm1560_kernelTransport_le_liminf_of_pastLimit hZ z x hxz hxlt
    (fun ε hε => hP R.flow _ hH _ hpast (z : R.flow.SpaceTime) hxz
      (x : R.flow.SpaceTime).point ε hε) a b hab ha hb

/-- **`PastContinuousKernelTransportLowerStatement`** (Bamler II, `Thm_future_cont_equiv`(e),
past version). `isPastContinuousAt_iff_hasSimultaneousAmbientAt` gives one ambient family on
`𝒳_{≤ t₀}`; test it on the point-source flows `ν_z` and `ν_x` (finite variance by
`H`-concentration) and use `wassersteinOnePrimal_le_add_map_costs`. -/
theorem pastContinuousKernelTransportLower : PastContinuousKernelTransportLowerStatement.{u} := by
  intro I F H hF t₀ hc z hz x ε hε
  have hamb := (F.isPastContinuousAt_iff_hasSimultaneousAmbientAt hF t₀).1 hc
  obtain ⟨N, hNI, -, ⟨δ, hδ, hnear⟩, e, hall⟩ :=
    MetricFlow.HasSimultaneousAmbientAt.exists_integrable_couplings_tendsto _ _ hamb
  -- the point-source flow of `z` on `𝒳_{≤ t₀}`
  let μz : (F.restrict (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)).ConjugateHeatFlow :=
    { probability := fun s =>
        F.kernelProbability ⟨s, s.property.1⟩ z.time (le_trans s.property.2 hz) z.point
      reproduction := fun s r hsr => by
        change F.kernel ⟨s, s.property.1⟩ z.time _ z.point =
          F.kernel ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ hsr ∘ₘ
            F.kernel ⟨r, r.property.1⟩ z.time _ z.point
        exact congrArg (fun κ => κ z.point)
          (F.kernel_comp ⟨s, s.property.1⟩ ⟨r, r.property.1⟩ z.time hsr
            (le_trans r.property.2 hz)).symm }
  let μx := F.conjugateHeatKernel t₀ x
  have hP0 : (t₀ : ℝ) ∈ I ∩ Iic (t₀ : ℝ) := ⟨t₀.property, mem_Iic.2 le_rfl⟩
  have hz3 := (hall (I ∩ Iic (t₀ : ℝ)) subset_rfl hP0 (μz.restrict _ subset_rfl)
    (fun s => ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (edist_ne_top _ _), ENNReal.ofReal_ne_top⟩)
      (hF ⟨s, s.property.1⟩ z.time (le_trans s.property.2 hz) z.point z.point))).2.2
  have hx3 := (hall (I ∩ Iic (t₀ : ℝ)) subset_rfl hP0 (μx.restrict _ subset_rfl)
    (fun s => F.conjugateHeatKernel_variance_ne_top hF t₀ x s)).2.2
  have hsum := hz3.add hx3
  rw [add_zero] at hsum
  have hev := Filter.eventually_comap.1 (hsum.eventually (eventually_lt_nhds hε))
  obtain ⟨ρ, hρ, hρev⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨(t₀ : ℝ) - min ρ δ, by linarith [lt_min hρ hδ], fun s hs hs₀ hst => ?_⟩
  have hsP : (s : ℝ) ∈ I ∩ Iic (t₀ : ℝ) := ⟨s.property, hs⟩
  have hmin1 : min ρ δ ≤ ρ := min_le_left _ _
  have hmin2 : min ρ δ ≤ δ := min_le_right _ _
  have hsN : (s : ℝ) ∈ N := hnear ⟨hsP, by
    constructor
    · change (t₀ : ℝ) - δ < s
      linarith
    · change (s : ℝ) < t₀ + δ
      linarith⟩
  let a : ↥(((I ∩ Iic (t₀ : ℝ)) ∩ N) \ {(t₀ : ℝ)}) :=
    ⟨s, ⟨hsP, hsN⟩, fun h => (ne_of_lt hst) h⟩
  have hdist : dist (s : ℝ) t₀ < ρ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hp := hρev hdist a rfl
  have hself := F.kernelProbability_self t₀ x
  have tri := wassersteinOnePrimal_le_add_map_costs
    (F.kernelProbability t₀ z.time hz z.point) (F.kernelProbability t₀ t₀ le_rfl x)
    (F.kernelProbability s z.time (hs.trans hz) z.point) (F.kernelProbability s t₀ hs x)
    (e ⟨a, a.property.1.2, a.property.2⟩).isometry_left
    (e ⟨a, a.property.1.2, a.property.2⟩).isometry_right
  rw [← hself]
  exact tri.trans (add_le_add le_rfl hp.le)

/-- **`Thm1560KernelTransportGoodStatement`**, unconditionally: the good-time transport from the
past-continuity left limit `pastContinuousKernelTransportLower`. -/
theorem thm1560KernelTransportGood : Thm1560KernelTransportGoodStatement.{u} E :=
  thm1560KernelTransportGood_of_pastContinuity pastContinuousKernelTransportLower

end RicciFlow.Bamler.Structure
