/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PotentialSublevelPStarProof
import RicciFlow.Bamler.Structure.Thm1560LimitGaussianClosed
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # The limit Gaussian bound at any base point of `P*` (Lemma 15.9(a)), over one child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_limit_HK_bound`(a), TeX l.4639–4667,
with `ε = 2`: the base `x'_∞ ∈ P*(x_∞; A, -T)` carries no regularity condition. This file closes
`Thm1569LimitGaussianUpperPStarAnyBaseStatement` and, through
`thm1569PotentialSublevelPStar_of_gaussian`, `Thm1569PotentialSublevelPStarStatement` over one
child:

* `Thm1569KernelApproxFinalTimeStatement` (**child**): the kernel approximation at a base `z`
  at the final time `𝔱z = 0` (the singleton slice of `x₀`): row points `aₖ → z` within the
  correspondence, and for every `x ∈ ℛ` row points `bₖ → x` with `Kₖ(aₖ; bₖ) → K(z; x)`.

`Thm1569KernelApproxAnyBaseStatement` (the any-base sibling of
`Thm1560RegularKernelApproxStatement`) follows from it: for `𝔱z < 0` the proved
`kernel_tendsto_of_limitRowPointConverges` (with `limitRowRegularStar`, `limitRowStageKernel`)
does not use the regularity of the base; the regular-base proof used it only to get `𝔱z < 0`
(`thm1560RegularBeforePole`).

The regular-base proof (`Thm1560LimitGaussianGoodProof.lean`, `Thm1560GaussGoodChildrenProof.lean`,
`Thm1560RowNashFloorProof.lean`) uses the regularity of the base `z` only in the kernel
approximation; the good-time extension, the good-time transport `liminf` and the uniform Nash
floor read `z` only as a point of space-time. They are restated here for `z : 𝒳`
(`gaussianUpper_extend_of_good_anyBase`, `thm1569_kernelTransport_le_liminf_anyBase`,
`thm1569RowNashFloorPStarAnyBase`) with the same proofs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Extension of a good-time Gaussian bound to all regular points, at any base `z`** (proof
of `Lem_limit_HK_bound`(a), l.4659–4666). As `gaussianUpper_extend_of_good`, with `z` any point
of space-time: the continuity of `K(z; ·)` on `ℛ` (`thm1560_continuousAt_kernel_regular`) holds
for every base. -/
theorem gaussianUpper_extend_of_good_anyBase {I : Set ℝ} {F : MetricFlow.{u} I} (hI0 : I = Iic 0)
    (hconc : ∀ (c : F.RegularChart) (m : c.Carrier) (t : c.times) (s : ℕ → c.times)
      (hts : ∀ j, (t : ℝ) ≤ s j), Tendsto (fun j => (s j : ℝ)) atTop (𝓝 (t : ℝ)) →
      Tendsto (fun j => wassersteinOnePrimal (Measure.dirac (c.slice t m)).toProbabilityMeasure
        (F.kernelProbability ⟨t, c.times_subset t.2⟩ ⟨s j, c.times_subset (s j).2⟩ (hts j)
          (c.slice (s j) m))) atTop (𝓝 0))
    {n C₁ t₁ : ℝ} (hC₁ : 0 ≤ C₁) {N : Set ℝ} (hN : volume N = 0) (z : F.SpaceTime)
    (hgood : ∀ (x : F.regularPart) (hxz : (x : F.SpaceTime).time ≤ z.time),
      t₁ ≤ ((x : F.SpaceTime).time : ℝ) →
      ((x : F.SpaceTime).time : ℝ) < (z.time : ℝ) →
      ((x : F.SpaceTime).time : ℝ) ∉ N → ∀ d : ℝ, 0 ≤ d →
      ENNReal.ofReal d ≤ wassersteinOnePrimal
          (F.kernelProbability _ _ hxz z.point)
          (Measure.dirac (x : F.SpaceTime).point).toProbabilityMeasure →
      F.regularPartHeatKernel z x ≤
        C₁ * ((z.time : ℝ) - ((x : F.SpaceTime).time : ℝ)) ^ (-n / 2) *
          Real.exp (-(d ^ 2 / (10 * ((z.time : ℝ) -
            ((x : F.SpaceTime).time : ℝ))))))
    (x : F.regularPart) (hxz : (x : F.SpaceTime).time ≤ z.time)
    (hx1 : t₁ ≤ ((x : F.SpaceTime).time : ℝ))
    (hx2 : ((x : F.SpaceTime).time : ℝ) < (z.time : ℝ)) {d : ℝ} (hd : 0 ≤ d)
    (hdL : ENNReal.ofReal d ≤ wassersteinOnePrimal
      (F.kernelProbability _ _ hxz z.point)
      (Measure.dirac (x : F.SpaceTime).point).toProbabilityMeasure) :
    F.regularPartHeatKernel z x ≤
      C₁ * ((z.time : ℝ) - ((x : F.SpaceTime).time : ℝ)) ^ (-n / 2) *
        Real.exp (-(d ^ 2 / (10 * ((z.time : ℝ) -
          ((x : F.SpaceTime).time : ℝ))))) := by
  subst hI0
  have hKc := thm1560_continuousAt_kernel_regular ordConnected_Iic
    (thm1560_exists_lt_of_Iic rfl) z x hx2
  obtain ⟨xs, c, hct, ⟨m, t⟩, rfl⟩ := x
  set tz : ℝ := (z.time : ℝ) with htz
  have ht0 : (t : ℝ) < 0 := hx2.trans_le z.time.2
  change c.times ∈ 𝓝[Iic 0] (t : ℝ) at hct
  have hnhds : c.times ∈ 𝓝 (t : ℝ) := by
    rwa [nhdsWithin_eq_nhds.2 (Iic_mem_nhds ht0)] at hct
  obtain ⟨l, r, ⟨hlt, htr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
  have hex : ∀ j : ℕ, ∃ s ∈ Ioo (t : ℝ) (min (min r tz) ((t : ℝ) + 1 / ((j : ℝ) + 1))),
      s ∉ N := fun j =>
    exists_mem_Ioo_notMem_of_volume_eq_zero hN
      (lt_min (lt_min htr hx2) (lt_add_of_pos_right _ (by positivity)))
  choose s hs hsN using hex
  have hsI : ∀ j, s j ∈ Ioo l r := fun j =>
    ⟨hlt.trans (hs j).1, (hs j).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hsz : ∀ j, s j < tz := fun j =>
    (hs j).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hst : Tendsto s atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun j => (hs j).1.le) (fun j => (hs j).2.le.trans (min_le_right _ _))
    simpa using (tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  let σ : ℕ → c.times := fun j => ⟨s j, hsub (hsI j)⟩
  have hreg : ∀ j, c.times ∈ 𝓝[Iic 0] ((σ j : c.times) : ℝ) := fun j =>
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds (hsI j)) hsub)
  let x' : ℕ → F.regularPart := fun j =>
    ⟨c.toSpaceTime (m, σ j), c.isRegularPoint (m, σ j) (hreg j)⟩
  have hσ : Tendsto σ atTop (𝓝 t) := tendsto_subtype_rng.2 hst
  have hconv : Tendsto (fun j => c.toSpaceTime (m, σ j)) atTop (𝓝 (c.toSpaceTime (m, t))) :=
    (c.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hσ)
  have hKt : Tendsto (fun j => F.regularPartHeatKernel z (x' j)) atTop
      (𝓝 (F.regularPartHeatKernel z (c.toSpaceTime (m, t)))) :=
    hKc.tendsto.comp hconv
  have hxz' : ∀ j, ((x' j : F.SpaceTime).time) ≤ z.time := fun j =>
    Subtype.coe_le_coe.1 (hsz j).le
  -- the transport bound at `x'_j`, with error `e j → 0`
  set W : ℕ → ℝ≥0∞ := fun j => wassersteinOnePrimal
    (F.kernelProbability _ _ (hxz' j) z.point)
    (Measure.dirac (x' j : F.SpaceTime).point).toProbabilityMeasure with hWdef
  have he := hconc c m t σ (fun j => (hs j).1.le) hst
  have hkey : ∀ j, wassersteinOnePrimal
      (F.kernelProbability _ _ hxz z.point)
      (Measure.dirac (c.slice t m)).toProbabilityMeasure ≤ W j +
        wassersteinOnePrimal (Measure.dirac (c.slice t m)).toProbabilityMeasure
          (F.kernelProbability _ _ (Subtype.coe_le_coe.1 (hs j).1.le)
            (x' j : F.SpaceTime).point) := by
    intro j
    have hmono := wassersteinOnePrimal_kernel_mono_of_terminal_times F
      (c.toSpaceTime (m, t)).time (x' j : F.SpaceTime).time z.time
      (x' j : F.SpaceTime).time (Subtype.coe_le_coe.1 (hs j).1.le) (hxz' j) le_rfl
      z.point (x' j : F.SpaceTime).point
    rw [kernelProbability_self] at hmono
    refine (wassersteinOnePrimal_triangle _ (F.kernelProbability _ _
      (Subtype.coe_le_coe.1 (hs j).1.le) (x' j : F.SpaceTime).point) _).trans ?_
    exact add_le_add hmono (le_of_eq (wassersteinOnePrimal_comm _ _))
  have hWl : wassersteinOnePrimal
      (F.kernelProbability _ _ hxz z.point)
      (Measure.dirac (c.slice t m)).toProbabilityMeasure ≤ liminf W atTop := by
    have h1 := le_liminf_of_le (f := atTop) (by isBoundedDefault) (Eventually.of_forall hkey)
    exact h1.trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he W)
  have hmain := limitKernelGaussianUpper (w := 10) (n := n) (C := C₁) (Y := 0)
    (k' := fun j => F.regularPartHeatKernel z (x' j)) (τ' := fun j => tz - s j)
    (N := fun _ => 0) (L' := W) (by norm_num) (sub_pos.2 hx2) hC₁ hKt
    (tendsto_const_nhds.sub hst) hWl
    (fun Y' hY' => Eventually.of_forall fun _ => by linarith) ?_ hd hdL
  · rwa [Real.exp_zero, mul_one] at hmain
  · refine Eventually.of_forall fun j d' hd' hdj => ?_
    simp only [neg_zero, Real.exp_zero, mul_one]
    exact hgood (x' j) (hxz' j) (hx1.trans (hs j).1.le) (hsz j) (hsN j) d' hd' hdj

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The kernel transport `liminf` at a pair `z`, `x ∈ ℛ`, from the left limit at that pair,
at any base `z`.** As `thm1560_kernelTransport_le_liminf_of_pastLimit`, with `z` any point of
space-time. -/
theorem thm1569_kernelTransport_le_liminf_anyBase [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (z : R.flow.SpaceTime)
    (x : R.flow.regularPart)
    (hxz : (x : R.flow.SpaceTime).time ≤ z.time)
    (hxlt : ((x : R.flow.SpaceTime).time : ℝ) < (z.time : ℝ))
    (hP : ∀ ε : ℝ≥0∞, 0 < ε → ∃ s₀ : ℝ, s₀ < ((x : R.flow.SpaceTime).time : ℝ) ∧
        ∀ (s : R.times) (hsx : s ≤ (x : R.flow.SpaceTime).time), s₀ < (s : ℝ) →
          (s : ℝ) < ((x : R.flow.SpaceTime).time : ℝ) →
          wassersteinOnePrimal
              (R.flow.kernelProbability _ _ hxz z.point)
              (Measure.dirac (x : R.flow.SpaceTime).point).toProbabilityMeasure ≤
            wassersteinOnePrimal
              (R.flow.kernelProbability s _ (hsx.trans hxz) z.point)
              (R.flow.kernelProbability s _ hsx (x : R.flow.SpaceTime).point) + ε)
    (a b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (hab : ∀ k, (b k).time ≤ (a k).time)
    (ha : LimitRowPointConverges C z a)
    (hb : LimitRowPointConverges C (x : R.flow.SpaceTime) b) :
    wassersteinOnePrimal
        (R.flow.kernelProbability _ _ hxz z.point)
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
          (R.flow.kernelProbability _ _ hxz z.point)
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
    have hwz : Icc c d ⊆ R.times ∩ Iio (z.time : ℝ) :=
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
    have hmA : s ∈ ((R.times ∩ Iio (z.time : ℝ)) ∩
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
      (R.flow.kernelProbability ⟨s, hs0R⟩ _ (hsx.trans hxz) z.point)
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

variable (E) in
/-- **Child: kernel approximation at any base point** (Bamler II, `Thm_ExistencConvSeq` and
Theorem 9.31 on `ℛ*`; the any-base sibling of `Thm1560RegularKernelApproxStatement`). For a
limit-row slab limit and **any** `z ∈ 𝒳` there are row points `aₖ → z` within the
correspondence, and for every `x ∈ ℛ` with `𝔱x < 𝔱z` row points `bₖ → x` within the
correspondence with `𝔱bₖ ≤ 𝔱aₖ` and `Kₖ(aₖ; bₖ) → K(z; x)`.

*Why true.* Bamler III l.4652: by Bamler II `Thm_ExistencConvSeq` (with `Lem_conv_P_star`) every
point `z` of the limit is the limit within the correspondence of row points `aₖ`, i.e. the
conjugate heat kernels `ν_{aₖ}` converge to `ν_z` within the correspondence. By Bamler II,
Theorem 9.31 (smooth convergence on `ℛ*`; here `ℛ ⊆ ℛ*`, `limitRowRegularStar`), there are
time-preserving maps `ψₖ` from exhausting open subsets of `ℛ` into the rows with `ψₖ(y) → y`
within the correspondence, and the densities of converging conjugate heat flows converge locally
smoothly: `Kₖ(aₖ; ψₖ(·)) → K(z; ·)` locally uniformly on `ℛ_{< 𝔱z}`; no regularity of the
base `z` is needed (Bamler III l.4655–4656, "Passing … to the limit and using
`Thm_ConvImpliesStrict`"). Take `bₖ = ψₖ(x)` for `k` large (then `𝔱bₖ = 𝔱x < 𝔱aₖ`), and
`bₖ = aₖ` for the finitely many earlier `k`. -/
def Thm1569KernelApproxAnyBaseStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ z : R.flow.SpaceTime, ∃ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
        LimitRowPointConverges C z a ∧
        ∀ x : R.flow.regularPart,
          ((x : R.flow.SpaceTime).time : ℝ) < (z.time : ℝ) →
          ∃ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (_ : ∀ k, (b k).time ≤ (a k).time),
            LimitRowPointConverges C (x : R.flow.SpaceTime) b ∧
            Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
              (𝓝 (R.flow.regularPartHeatKernel z x))

variable (E) in
/-- **The uniform Nash floor at any base point of `P*`** (`Prop_NN_variation_bound`; the
any-base sibling of `Thm1560RowNashFloorPStarStatement`). For `x₀` at time `0` and `A, Tm ≥ 0`
there is one `Y'` such that for every `z ∈ P*(x₀; A, -Tm)` and row points `aₖ → z` within the
correspondence, eventually `𝒩_{aₖ}(τ) ≥ -Y'` for `0 < τ ≤ Tm + 1`. -/
def Thm1569RowNashFloorPStarAnyBaseStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ Y' : ℝ,
        ∀ z : R.flow.SpaceTime, z ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase →
        ∀ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
          LimitRowPointConverges C z a →
          ∀ᶠ k in atTop, ∀ τ ∈ Ioc (0 : ℝ) ((Tm : ℝ) + 1),
            -Y' ≤ limitPointedNash (Z (φ k)).slabPair.flow (Module.finrank ℝ E) (a k) τ

/-- **`Thm1569RowNashFloorPStarAnyBaseStatement`**, by the proof of `thm1560RowNashFloorPStar`,
which reads `z` only as a point of space-time. -/
theorem thm1569RowNashFloorPStarAnyBase : Thm1569RowNashFloorPStarAnyBaseStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨hφ, hRt, -, -, ⟨h0, hsub⟩, -, -, hconv⟩ := hZ
  have hx₀t : x₀.time = ⟨0, h0⟩ := Subtype.ext hx₀
  have : Subsingleton (R.flow.Slice x₀.time) := by rw [hx₀t]; exact hsub
  refine ⟨rowNashFloorConst (Module.finrank ℝ E) Y (A + 1) (Tm + 1) ((Tm : ℝ) + 1), ?_⟩
  intro z hzP a ha
  obtain ⟨hy, -, hzW⟩ := hzP
  have hy' : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := hy
  have hTm0 : (0 : ℝ) ≤ Tm := Tm.coe_nonneg
  have hkey : ∀ s : ℝ, s ≤ 0 → s ∈ (limitRowFamily Z φ R none).times := fun s hs => by
    change s ∈ R.times
    rw [hRt]
    exact hs
  have hb : (x₀.time : ℝ) - Tm - 1 / 2 ∈ (limitRowFamily Z φ R none).times :=
    hkey _ (by linarith)
  have hwin : Icc ((x₀.time : ℝ) - Tm - 1) ((x₀.time : ℝ) - Tm - 1 / 2) ⊆
      (limitRowFamily Z φ R none).times := fun s hs => hkey s (by linarith [hs.2])
  have hbt : (x₀.time : ℝ) - Tm - 1 / 2 < (z.time : ℝ) := by linarith
  have hC : ∀ a' b' : ℝ, Icc a' b' ⊆ (limitRowFamily Z φ R none).times →
      volume (Icc a' b' \ Iic (0 : ℝ)) = 0 :=
    fun a' b' h => (hconv a' b' (h.trans (limitRowFamily Z φ R none).subset)).1
  -- the limit distance at `b`
  have hmono := conjugate_kernel_wassersteinOnePrimal_mono R.flow R.conjugate ⟨_, hb⟩
    ⟨_, hbase⟩ z.time
    (show (x₀.time : ℝ) - Tm - 1 / 2 ≤ (x₀.time : ℝ) - Tm by linarith) hy
    z.point
  have hconjeq : R.conjugate.probability ⟨_, hbase⟩ = R.flow.kernelProbability ⟨_, hbase⟩
      x₀.time (sub_le_self _ Tm.coe_nonneg) x₀.point :=
    Subtype.ext (R.conjugate.probability_eq_kernel_of_subsingleton x₀.time x₀.point _ _)
  have hLb := hmono.trans_lt (lt_of_eq_of_lt (congrArg (fun ν => wassersteinOnePrimal ν
    (R.flow.kernelProbability ⟨_, hbase⟩ z.time hy
      z.point)) hconjeq) hzW)
  have hev := eventually_wassersteinOnePrimal_conjugate_kernel_lt_of_limit_lt (C := C) hC
    (fun o => (limitRowFamily Z φ R o).conjugate) hconv.conjugateFlowConvergesWithinOnCompacts
    (limitRowFamilyPoint z a) ha
    (by linarith : (x₀.time : ℝ) - Tm - 1 < (x₀.time : ℝ) - Tm - 1 / 2) hb hwin hbt hLb
  have hT := ha.tendsto_time
  have hS := (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hφ.tendsto_atTop
  have hD : ((A + 1 : ℝ≥0) : ℝ≥0∞) = (A : ℝ≥0∞) + 1 := by
    rw [ENNReal.coe_add, ENNReal.coe_one]
  filter_upwards [hev, hT.eventually (lt_mem_nhds
      (show (x₀.time : ℝ) - Tm - 1 / 4 < (z.time : ℝ) by linarith)),
    hS.eventually (eventually_le_atBot (-2 * (Tm : ℝ) - 3))] with k hkA hkt hks
  change (Z (φ k)).shiftStart ≤ _ at hks
  intro τ hτ
  refine (Z (φ k)).slab_nashFloor (A + 1) (Tm + 1) (τb := (Tm : ℝ) + 1) (by positivity) (a k)
    (r := (x₀.time : ℝ) - Tm - 1) (by linarith) (by push_cast; linarith) (by linarith)
    (by linarith) (fun s hs hsr => ?_) τ hτ
  rw [hD]
  exact hkA s hsr.le hs

/-- **`Thm1569LimitGaussianUpperPStarAnyBaseStatement` over the any-base kernel approximation.**
With `C₁ = C₀ e^{Y'}` (`C₀` from the proved slab Gaussian `limitRowSlabGaussian`, `Y'` from
`thm1569RowNashFloorPStarAnyBase`): at times `𝔱x` where `R.flow` is time continuous (all but
countably many) the bound is `limitGaussianUpper_of_rowData`, with the transport `liminf` from
`thm1569_kernelTransport_le_liminf_anyBase` and `pastContinuousKernelTransportLower`;
`gaussianUpper_extend_of_good_anyBase` with `thm1560ChartKernelConcentration` extends it to every
`x ∈ ℛ` (l.4659–4666). -/
theorem thm1569LimitGaussianUpperPStarAnyBase_of_kernelApprox
    (hK : Thm1569KernelApproxAnyBaseStatement.{u} E) :
    Thm1569LimitGaussianUpperPStarAnyBaseStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x₀ hx₀ A Tm hbase
  obtain ⟨C₀, hC₀, hrowb⟩ := limitRowSlabGaussian.{u} (E := E)
  obtain ⟨Y', hY'⟩ := thm1569RowNashFloorPStarAnyBase.{u} (E := E) Y Z hlim φ R C hZ x₀ hx₀ A Tm
    hbase
  have hH := (hZ.2.2.2.1 ∅ (empty_subset _)).concentrated
  have hN : volume (Subtype.val '' {t : R.times | ¬ R.flow.IsTimeContinuousAt t}) = 0 :=
    ((R.countable_not_isTimeContinuousAt hH).image _).measure_zero _
  refine ⟨C₀ * Real.exp Y', fun z hzP x hxz hx1 hx2 d hd hdL => ?_⟩
  obtain ⟨a, ha, hx⟩ := hK Y Z hlim φ R C hZ z
  have hzt0 : (z.time : ℝ) ≤ 0 := (Set.ext_iff.1 hZ.2.1 _).1 z.time.2
  refine gaussianUpper_extend_of_good_anyBase hZ.2.1
    (thm1560ChartKernelConcentration Y Z hlim φ R C hZ) (mul_nonneg hC₀ (Real.exp_pos _).le) hN
    z ?_ x hxz hx1 hx2 hd hdL
  intro x hxz hx1 hx2 hxN d hd hdL
  obtain ⟨b, hab, hb, hKb⟩ := hx x hx2
  have hc : R.flow.IsTimeContinuousAt (x : R.flow.SpaceTime).time := by
    by_contra h
    exact hxN ⟨_, h, rfl⟩
  have hW := thm1569_kernelTransport_le_liminf_anyBase hZ z x hxz hx2
    (fun ε hε => pastContinuousKernelTransportLower R.flow _ hH _
      (MetricFlow.IsTimeContinuousAt.past R.flow _ hc) z hxz (x : R.flow.SpaceTime).point ε hε)
    a b hab ha hb
  exact limitGaussianUpper_of_rowData hC₀ hrowb hlim hZ.1 a b hab ha.tendsto_time
    hb.tendsto_time hKb hW (hY' z hzP a ha) (sub_pos.2 hx2) (by rw [hx₀] at hx1; linarith) hd
    hdL

variable (E) in
/-- **Child: kernel approximation at a final-time base** (Bamler II, `Thm_ExistencConvSeq` and
Theorem 9.31 on `ℛ*`). For a limit-row slab limit and `z` at time `0` (the pole `x₀`; the
slice is a singleton) there are row points `aₖ → z` within the correspondence, and for every
`x ∈ ℛ` with `𝔱x < 0` row points `bₖ → x` within the correspondence with `𝔱bₖ ≤ 𝔱aₖ` and
`Kₖ(aₖ; bₖ) → K(z; x)`.

*Why true.* Take `aₖ` from `exists_limitRowPointConverges` (eventually at time `0`) and `bₖ`
as in `thm1560RegularKernelApprox_of_children`. Convergence `aₖ → z` within the correspondence
is convergence `ν_{aₖ} → ν_z` of conjugate heat flows; restricted to the window `(𝔱x - 1, 0)`
of a far tail these are conjugate heat flows of the window setting converging within it, and
Bamler II Theorem 9.31 (field (f): densities of converging conjugate heat flows converge
locally uniformly on `ℛ*`, here `ℛ ⊆ ℛ*` by `limitRowRegularStar`) gives
`Kₖ(aₖ; ψₖ(·)) → K(z; ·)` near `x`. Only the base time `0`, outside the open window, keeps
`kernel_tendsto_of_limitRowPointConverges` (which asks `𝔱z < 0`) from applying verbatim. -/
def Thm1569KernelApproxFinalTimeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ z : R.flow.SpaceTime, (z.time : ℝ) = 0 →
        ∃ a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
        LimitRowPointConverges C z a ∧
        ∀ x : R.flow.regularPart,
          ((x : R.flow.SpaceTime).time : ℝ) < (z.time : ℝ) →
          ∃ (b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (_ : ∀ k, (b k).time ≤ (a k).time),
            LimitRowPointConverges C (x : R.flow.SpaceTime) b ∧
            Tendsto (fun k => (Z (φ k)).slabPair.flow.regularPartHeatKernel (a k) (b k)) atTop
              (𝓝 (R.flow.regularPartHeatKernel z x))

/-- **`Thm1569KernelApproxAnyBaseStatement` over the final-time child.** For `𝔱z < 0` this is
the proof of `thm1560RegularKernelApprox_of_children`, whose kernel convergence
`kernel_tendsto_of_limitRowPointConverges` (over `limitRowRegularStar`, `limitRowStageKernel`)
needs only `𝔱x < 𝔱z < 0` and `x ∈ ℛ`; for `𝔱z = 0` it is the child. -/
theorem thm1569KernelApproxAnyBase_of_finalTime
    (h0 : Thm1569KernelApproxFinalTimeStatement.{u} E) :
    Thm1569KernelApproxAnyBaseStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ z
  have hzle : (z.time : ℝ) ≤ 0 := (Set.ext_iff.1 hZ.2.1 _).1 z.time.2
  rcases hzle.lt_or_eq with hz0 | hz0
  swap
  · exact h0 Y Z hlim φ R C hZ z hz0
  obtain ⟨a, ha, hat⟩ := exists_limitRowPointConverges hZ z
  refine ⟨a, ha, fun x hxz => ?_⟩
  obtain ⟨b', hb', hbt⟩ := exists_limitRowPointConverges hZ (x : R.flow.SpaceTime)
  have hK := kernel_tendsto_of_limitRowPointConverges (limitRowRegularStar E)
    limitRowStageKernel hlim hZ x.2 hxz hz0 a b' ha hb' hat hbt
  have hev : ∀ᶠ k in atTop, (b' k).time ≤ (a k).time := by
    filter_upwards [hat, hbt] with k hk1 hk2
    change ((b' k).time : ℝ) ≤ (a k).time
    rw [hk1, hk2]
    exact hxz.le
  classical
  let b : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime := fun k =>
    if (b' k).time ≤ (a k).time then b' k else a k
  have hbe : ∀ᶠ k in atTop, b k = b' k := hev.mono fun k hk => ite_eq_left hk
  refine ⟨b, fun k => ?_, ?_, ?_⟩
  · by_cases h : (b' k).time ≤ (a k).time
    · simp only [b, ite_eq_left h]
      exact h
    · simp only [b, ite_eq_right h]
      exact le_rfl
  · exact Correspondence.PointConvergesWithin.congr_eventually
      (x := limitRowFamilyPoint (x : R.flow.SpaceTime) b')
      (y := limitRowFamilyPoint (x : R.flow.SpaceTime) b) hb' rfl
      (hbe.mono fun k hk => hk.symm)
  · exact hK.congr' (hbe.mono fun k hk => by simp only [hk])

/-- **`Thm1569LimitGaussianUpperPStarAnyBaseStatement` over the final-time child.** -/
theorem thm1569LimitGaussianUpperPStarAnyBase_of_children
    (h0 : Thm1569KernelApproxFinalTimeStatement.{u} E) :
    Thm1569LimitGaussianUpperPStarAnyBaseStatement.{u} E :=
  thm1569LimitGaussianUpperPStarAnyBase_of_kernelApprox (thm1569KernelApproxAnyBase_of_finalTime h0)

/-- **`Thm1569PotentialSublevelPStarStatement` over the final-time child**
(`thm1569PotentialSublevelPStar_of_gaussian`). -/
theorem thm1569PotentialSublevelPStar_of_children {n : ℕ}
    (h0 : Thm1569KernelApproxFinalTimeStatement.{u} E) :
    Thm1569PotentialSublevelPStarStatement.{u} E n :=
  thm1569PotentialSublevelPStar_of_gaussian (thm1569LimitGaussianUpperPStarAnyBase_of_children h0)

end RicciFlow.Bamler.Structure
