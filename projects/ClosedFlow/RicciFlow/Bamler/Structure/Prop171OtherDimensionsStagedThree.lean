/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineConePrime
import RicciFlow.Bamler.Structure.Prop173FrontierGenClosed
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGenClosed
import RicciFlow.Bamler.Structure.Prop173Corollaries
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsProof

/-! # The staged `hOther` at `Δ = 3`, reduced to its open children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_reg_codim_4` (Proposition 17.1,
line 5984, reduction proof lines 6011–6044) via `Prop_eps_reg_codim_4_weaker`
(Proposition 17.3, lines 6003–6009, proof lines 7150–7316).

`prop171OtherDimensionsStaged''_three_of_children` proves the frozen
`Prop171OtherDimensionsStagedStatement'' 3` (`ConeLimitEngineConePrime.lean`). For each
`n ≥ 2`, `n ≠ 4`, with `Eₙ = ℝⁿ`, the source route (lines 6029–6043) is:

1. Proposition 17.3 in dimension `n` (`prop173StatementGen_frontier_closed`), from the
   level-`2` premises of the target, the cone premise `(n - 2, 1, 2)`, the proved flat-limit
   step `codimTwoFlatLimitScalarGen` and the three open Gen children `hConeLimG`, `hLim`,
   `hStaged` (taken as per-`n` hypotheses);
2. the selfsimilarity hypothesis removed at `k = n - 2`
   (`unitSplitStaticRadiusBound_of_selfsimilarGen`, proved here; the argument of
   `unitTwoSplitStaticRadiusBound_of_selfsimilar` with `2` replaced by `k`, line ~6040);
3. unit scale to every scale (`splitStaticRadiusBoundAllScales_of_unit`, existing);
4. the working assumption at `Δ = 3` over `ℝⁿ` (`workingAssumptionThree_of_allScalesGen`,
   proved here; line 6034);
5. the canonical working assumption `CanonicalSplittingRegularity n 3`
   (`canonicalSplittingRegularity_of_workingAssumption`, proved here; the argument of
   `prop171CanonicalTransport` at a general `Δ`);
6. the `Δ = 3` cone contradiction (child `Prop171StaticConeStepThreeStatement`), then
   `prop171_of_unitGen` and `prop171CanonicalTransport`.

**Hypotheses of the headline.** Three per-`n` families of existing open frozen statements
(`CodimTwoConeSliceLimitStatementGen`, `CentredSplitStaticEntropyLimitStatementGen`,
`NSplitConeLinkChartsStagedStatementGen'` at `Δ = 3`) and one new child, the `Δ = 3`
contradiction step. No hypothesis is `hOther`, the target, Proposition 17.3 at `n = 4`,
Cor 17.2, a cone-chart bootstrap, or a Nash-transfer consumer.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Step 2: Proposition 17.3 without selfsimilarity, `k` split coordinates -/

section Deselfsimilar

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]


/-- Bands for shifted earlier poles keeping the original reference time `T - 1`
(a copy of the private band lemma of `Prop173Corollaries`). -/
private theorem exists_fixed_interior_band_for_shifted_polesK
    {T δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 4) :
    ∃ u v : ℝ, splittingStart T δ 1 < u ∧ v < splittingEnd T δ 1 ∧ v < T ∧
      ∀ᶠ τ in 𝓝[<] T,
        shiftedUnitRadius T τ ∈ Ioc (0 : ℝ) 1 ∧
        (3 / 4 : ℝ) ≤ shiftedUnitRadius T τ ^ 2 ∧
        Icc (splittingStart τ (2 * δ) (shiftedUnitRadius T τ))
            (splittingEnd τ (2 * δ) (shiftedUnitRadius T τ)) ⊆ Icc u v ∧
        splittingStart τ (2 * δ) (shiftedUnitRadius T τ) < T - 1 ∧
        τ - shiftedUnitRadius T τ ^ 2 = T - 1 := by
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hsmall]⟩
  have hδone : δ < 1 := by linarith only [hsmall]
  have hstartgap : splittingStart T δ 1 < splittingStart T (2 * δ) 1 := by
    have hh := (inv_lt_inv₀ hε.1 hδ).mpr (by linarith only [hδ] : δ < 2 * δ)
    simpa only [splittingStart, one_pow, mul_one] using sub_lt_sub_left hh T
  have hendgap : splittingEnd T (2 * δ) 1 < splittingEnd T δ 1 := by
    simpa only [splittingEnd, one_pow, mul_one] using
      sub_lt_sub_left (by linarith only [hδ] : δ < 2 * δ) T
  let u := (splittingStart T δ 1 + splittingStart T (2 * δ) 1) / 2
  let v := (splittingEnd T (2 * δ) 1 + splittingEnd T δ 1) / 2
  have hu : splittingStart T δ 1 < u ∧ u < splittingStart T (2 * δ) 1 := by
    dsimp only [u]; constructor <;> linarith only [hstartgap]
  have hv : splittingEnd T (2 * δ) 1 < v ∧ v < splittingEnd T δ 1 := by
    dsimp only [v]; constructor <;> linarith only [hendgap]
  have hvT : v < T := hv.2.trans (splitting_time_order (T := T) hδ hδone (by norm_num)).2
  have hrT : shiftedUnitRadius T T = 1 := by
    simp only [shiftedUnitRadius, sub_sub_cancel, Real.sqrt_one]
  have hstartref : splittingStart T (2 * δ) 1 < T - 1 := by
    have hh := (one_lt_inv₀ hε.1).mpr hε.2
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hh]
  have hscont : Continuous (fun τ => splittingStart τ (2 * δ) (shiftedUnitRadius T τ)) := by
    unfold splittingStart shiftedUnitRadius
    fun_prop
  have hecont : Continuous (fun τ => splittingEnd τ (2 * δ) (shiftedUnitRadius T τ)) := by
    unfold splittingEnd shiftedUnitRadius
    fun_prop
  have hsnear : ∀ᶠ τ in 𝓝 T, u < splittingStart τ (2 * δ) (shiftedUnitRadius T τ) :=
    hscont.continuousAt.eventually (eventually_gt_nhds (by simpa only [hrT] using hu.2))
  have henear : ∀ᶠ τ in 𝓝 T, splittingEnd τ (2 * δ) (shiftedUnitRadius T τ) < v :=
    hecont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hv.1))
  have hrefnear : ∀ᶠ τ in 𝓝 T, splittingStart τ (2 * δ) (shiftedUnitRadius T τ) < T - 1 :=
    hscont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hstartref))
  refine ⟨u, v, hu.1, hv.2, hvT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsnear, nhdsWithin_le_nhds henear,
    nhdsWithin_le_nhds hrefnear,
    nhdsWithin_le_nhds (eventually_gt_nhds
      (sub_lt_self T (by norm_num : (0 : ℝ) < 1 / 4))), self_mem_nhdsWithin]
    with τ hsτ heτ hrefτ hnearτ hτT
  change τ < T at hτT
  have harg : 0 < τ - (T - 1) := by linarith only [hnearτ]
  have hrpos : 0 < shiftedUnitRadius T τ := Real.sqrt_pos.mpr harg
  have hrsq : shiftedUnitRadius T τ ^ 2 = τ - (T - 1) := Real.sq_sqrt harg.le
  have hrone : shiftedUnitRadius T τ ≤ 1 := by
    nlinarith only [hrsq, hτT, hrpos, sq_nonneg (shiftedUnitRadius T τ - 1)]
  refine ⟨⟨hrpos, hrone⟩, ?_, Icc_subset_Icc hsτ.le heτ.le, hrefτ, ?_⟩
  · linarith only [hrsq, hnearτ]
  · linarith only [hrsq]

/-- **Regular-slab step, `k` split coordinates.** On rows whose full kernel slab is regular,
the unit selfsimilar bound with `k` coordinates at budget `B` yields a uniform radius bound
`κ` for `k`-split static rows at every tolerance `δ ≤ δ₁`: choose a selfsimilar scale `ρ ∈ [θ, 1]`,
restrict both tests to `ρ`, rescale `ρ` to one and apply Proposition 17.3. -/
private theorem regular_k_split_static_radius_lowerK [NeZero (Module.finrank ℝ E)] {k : ℕ}
    {B : ℝ}
    (h : UnitSplitStaticSelfsimilarRadiusBoundGen.{u} E k B) :
    ∃ κ δ₁ : ℝ, 0 < κ ∧ 0 < δ₁ ∧ δ₁ ≤ κ ∧
      ∀ δ ∈ Ioc 0 δ₁, ∀ W : ClosedUnitRicciSource.{u} E,
        W.kernelStart ≤ splittingStart W.time δ 1 →
        Icc W.kernelStart W.time ⊆ W.domain.regular →
        -B ≤ W.entropy → W.kSplit k δ → W.almostStatic δ →
          ENNReal.ofReal κ ≤ W.radius := by
  obtain ⟨η₀, hη₀, hbound⟩ := h
  let ε := min η₀ (1 / 2)
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hη₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let θ := (1 / 2 : ℝ) ^ selfsimilarBadScaleBound (Module.finrank ℝ E) B ε (1 / 2)
  have hθ : 0 < θ := pow_pos (by norm_num) _
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨ε * θ, ε * θ ^ 2, mul_pos hε.1 hθ, mul_pos hε.1 (pow_pos hθ 2), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by nlinarith only [hθ, hθ1]) hε.1.le
  intro δ hδ W ha hJ hN hsplit hstatic
  have hδ1 : δ < 1 := hstatic.epsilon_lt_one
  have hunit : W.kernelStart ≤ W.time - 1 := by
    refine ha.trans ?_
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ.1).mpr hδ1.le
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  have hab : W.kernelStart < W.time := hunit.trans_lt (sub_lt_self _ one_pos)
  have hT : W.time ∈ W.domain.carrier := W.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
  have hg := W.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  obtain ⟨ρ, hρ, hss⟩ := exists_selfsimilar_scale_in_uniform_interval W.data.S
    W.data.isSolution W.isKernel hg le_rfl (Ioo_subset_Icc_self.trans hJ)
    (hJ.trans W.domain.regular_subset) (by simpa only [one_pow] using hunit) hε one_pos
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) W.data.basepoint
    (by simpa only [ClosedUnitRicciSource.entropy, one_pow] using hN)
  rw [mul_one] at hρ
  have hρ0 : 0 < ρ := hθ.trans_le hρ.1
  have hρI : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ0, hρ.2⟩
  have hbudget : δ ≤ ε * ρ ^ 2 := hδ.2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ.le hρ.1 2) hε.1.le)
  have hband := splitting_band_subset_of_unit_radius_budget (T := W.time) hδ.1 hε.1 hρI hbudget
  have hstart : W.kernelStart ≤ splittingStart W.time ε ρ :=
    ha.trans ((hband ⟨le_rfl, (splitting_time_order (T := W.time) hε.1 hε.2 hρ0).1.le⟩).1)
  let c := ρ⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hρ0) 2
  have hsqrt : Real.sqrt c = ρ⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hρ0.le)
  have hscale : Real.sqrt c * ρ = 1 := by rw [hsqrt, inv_mul_cancel₀ hρ0.ne']
  let Z := W.parabolicAtPole c hc hT hab hg
  have hnewstart : Z.kernelStart ≤ splittingStart Z.time ε 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hstart W.time) hc.le
    have he := splittingStart_rescaled hc W.time W.time ε ρ
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hρsq : W.time - 1 ≤ W.time - ρ ^ 2 := by nlinarith only [hρ0, hρ.2]
  have hNold : -B ≤ pointedNashEntropy W.data.S.base.metric W.kernel
      (W.time - ρ ^ 2) W.time W.data.basepoint :=
    pointedNashEntropy_ge_of_reference_le W.data.S W.data.isSolution W.isKernel hg le_rfl
      (Ioo_subset_Icc_self.trans hJ) (hJ.trans W.domain.regular_subset) (NeZero.pos _)
      hunit hρsq (sub_lt_self _ (sq_pos_of_pos hρ0)) W.data.basepoint hN
  have hclock : c * (W.time - ρ ^ 2 - W.time) = -1 := by
    calc
      c * (W.time - ρ ^ 2 - W.time) = -((ρ⁻¹ * ρ) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hρ0.ne']; norm_num
  have hNZ : -B ≤ Z.entropy := by
    rw [W.parabolicAtPole_entropy_eq c hc hT hab hg (hunit.trans hρsq)
      (sub_lt_self _ (sq_pos_of_pos hρ0)) hclock]
    exact hNold
  have hsplitρ : IsStronglySplit W.data.S.base.metric W.kernel W.time ε ρ W.data.basepoint k :=
    IsStronglySplit.restrict_unit_radius hsplit hδ.1 hρI hbudget
  have hsplitZ : Z.kSplit k ε := by
    change IsStronglySplit (rescaledMetricFamily W.data.S.base.metric c hc W.time)
      (rescaledKernel (Module.finrank ℝ E) W.kernel c W.time) 0 ε 1 W.data.basepoint (k : ℤ)
    simpa only [sub_self, mul_zero, hscale] using hsplitρ.rescaled hc W.time hε hρ0
  have hstaticZ : Z.almostStatic ε :=
    W.parabolicAtPole_almostStatic c hc hT hab hg hρ.2 rfl
      (IsAlmostStatic.restrict_radius hstatic hρ0 hρ.2
        (by simpa only [one_pow, mul_one] using hbudget) hε.2)
  have hssZ : Z.almostSelfsimilar ε := by
    change IsAlmostSelfsimilar (parabolicSolution W.data.S W.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) W.kernel c W.time) 0 ε 1 W.data.basepoint
    simpa only [sub_self, mul_zero, hscale] using
      hss.rescaled W.isKernel hstart le_rfl hc W.time hT
  have hZ := hbound ε ⟨hε.1, min_le_left _ _⟩ Z hnewstart hNZ hsplitZ hstaticZ hssZ
  rw [(W.parabolicAtPoleComparison c hc hT hab hg).radius] at hZ
  change ENNReal.ofReal ε ≤ ENNReal.ofReal (Real.sqrt c) * W.radius at hZ
  rw [hsqrt] at hZ
  have hW : ENNReal.ofReal ρ * ENNReal.ofReal ε ≤ W.radius := by
    calc
      ENNReal.ofReal ρ * ENNReal.ofReal ε ≤
          ENNReal.ofReal ρ * (ENNReal.ofReal ρ⁻¹ * W.radius) :=
        mul_le_mul_right hZ (ENNReal.ofReal ρ)
      _ = W.radius := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hρ0.le, mul_inv_cancel₀ hρ0.ne',
          ENNReal.ofReal_one, one_mul]
  calc
    ENNReal.ofReal (ε * θ) ≤ ENNReal.ofReal (ρ * ε) :=
      ENNReal.ofReal_le_ofReal (by nlinarith only [hρ.1, hε.1])
    _ = ENNReal.ofReal ρ * ENNReal.ofReal ε := ENNReal.ofReal_mul hρ0.le
    _ ≤ W.radius := hW

/-- **Endpoint reduction, `k` split coordinates** (Bamler III, proof of `Prop_reg_codim_4`,
line ~6040). The unit selfsimilar bound with `k` coordinates at budget `A + 1` gives the
selfsimilarity-free bound at budget `A`; at `k = 2` this is
`unitTwoSplitStaticRadiusBound_of_selfsimilar`. The pole may be terminal, so it is moved
to earlier regular poles `τ` with the same reference time `T - 1`; the tests
transfer with tolerance `2δ`, the regular-slab step bounds the radius at `τ`, and
continuity of the curvature radius from the left returns the bound at `T`. -/
theorem unitSplitStaticRadiusBound_of_selfsimilarGen [NeZero (Module.finrank ℝ E)] {k : ℕ}
    {A : ℝ}
    (h : UnitSplitStaticSelfsimilarRadiusBoundGen.{u} E k (A + 1)) :
    UnitSplitStaticRadiusBound.{u} E (k : ℤ) A := by
  obtain ⟨κ, δ₁, hκ, hδ₁, hδκ, hreg⟩ := regular_k_split_static_radius_lowerK h
  refine ⟨min (1 / 8) (δ₁ / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro δ hδI C hstart0 hN hsplit hstatic
  have hδ : 0 < δ := hδI.1
  have hsmallδ : δ < 1 / 4 := (hδI.2.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hδhalf : δ ≤ δ₁ / 2 := hδI.2.trans (min_le_right _ _)
  have h2δ : 2 * δ ≤ δ₁ := by linarith only [hδhalf]
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδ, by linarith only [hsmallδ]⟩
  have hδ1 : δ < 1 := by linarith only [hsmallδ]
  have hunit : C.kernelStart ≤ C.time - 1 := by
    refine hstart0.trans ?_
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1.le
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ :=
    exists_fixed_interior_band_for_shifted_polesK (T := C.time) hδ hsmallδ
  have hdom : ∀ᶠ τ in 𝓝[≤] C.time, ∀ t ∈ Icc u v,
      conjugateKernelMeasure C.data.S.base.metric C.kernel τ C.data.basepoint t ≤
        ENNReal.ofReal (3 / 2 : ℝ) •
          conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t :=
    C.isKernel.eventually_conjugateKernelMeasure_le_smul_on_compact_band
      (T := C.time) (u := u) (v := v) (weightFactor := 3 / 2)
      (hstart0.trans hu.le) hvT le_rfl
      (by norm_num : (1 : ℝ) < 3 / 2) C.data.basepoint
  have hdomPast := Filter.Eventually.filter_mono
    (nhdsWithin_mono C.time Iio_subset_Iic_self) hdom
  have hOldOrder := splitting_time_order (T := C.time) hδ hδ1 (by norm_num : (0 : ℝ) < 1)
  have hOldStart : splittingStart C.time δ 1 < C.time := hOldOrder.1.trans hOldOrder.2
  have hTC : C.time ∈ C.domain.carrier := hstatic.time_domain ⟨hOldStart.le, le_rfl⟩
  have hopen : Ioo (splittingStart C.time δ 1) C.time ⊆ interior C.domain.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hstatic.time_domain)
  have hcarrierPast : ∀ᶠ τ in 𝓝[<] C.time, τ ∈ C.domain.carrier := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hOldStart), self_mem_nhdsWithin]
      with τ hτa hτT
    exact hstatic.time_domain ⟨hτa.le, hτT.le⟩
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[<] C.time) (𝓝[C.domain.carrier] C.time) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, hcarrierPast⟩
  have hRc : ContinuousOn (fun τ => curvatureRadius C.data.S C.data.basepoint τ)
      C.domain.carrier :=
    (continuousOn_curvatureRadius C.data.S C.data.isSolution C.interval C.regular).comp
      (f := fun τ : ℝ => (τ, C.data.basepoint))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩)
  have hRlim : Tendsto (fun τ => curvatureRadius C.data.S C.data.basepoint τ)
      (𝓝[<] C.time) (𝓝 C.radius) := Filter.Tendsto.comp (hRc C.time hTC) hId
  let cN := C.time - 1 / 2
  have hcN : cN < C.time := by dsimp only [cN]; linarith
  have hscN : C.time - 1 < cN := by dsimp only [cN]; linarith
  have hNlim : Tendsto (fun τ => pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - 1) τ C.data.basepoint) (𝓝[<] C.time) (𝓝 C.entropy) := by
    have hh := pointedNashEntropy_continuousOn_fixed_earlier_time C.isKernel
      hunit hscN C.data.basepoint C.time ⟨hcN.le, le_rfl⟩
    change Tendsto _ (𝓝[Icc cN C.time] C.time) (𝓝 C.entropy) at hh
    rw [nhdsWithin_Icc_eq_nhdsLE hcN] at hh
    exact hh.mono_left (nhdsWithin_mono C.time Iio_subset_Iic_self)
  have hNpoint : -(A + 1) < C.entropy := by linarith only [hN]
  have hNnear := hNlim.eventually (eventually_gt_nhds hNpoint)
  have hlower : ∀ᶠ τ in 𝓝[<] C.time,
      ENNReal.ofReal δ ≤ curvatureRadius C.data.S C.data.basepoint τ := by
    filter_upwards [hgeom, hdomPast, hNnear, self_mem_nhdsWithin]
      with τ hgeo hdomτ hNτ hτT
    rcases hgeo with ⟨hr, hrsq, hbandB, hstartref, hreference⟩
    let r := shiftedUnitRadius C.time τ
    let a := splittingStart τ (2 * δ) r
    have horder := splitting_time_order (T := τ) hε.1 hε.2 hr.1
    have hab : a < τ := horder.1.trans horder.2
    have haOld : splittingStart C.time δ 1 < a :=
      hu.trans_le ((hbandB ⟨le_rfl, horder.1.le⟩).1)
    have ha : C.kernelStart ≤ a := hstart0.trans haOld.le
    have hJ : Icc a τ ⊆ C.domain.regular := by
      intro t ht
      exact C.regular (hopen ⟨haOld.trans_le ht.1, ht.2.trans_lt hτT⟩)
    have hτC : τ ∈ C.domain.carrier := C.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
    have hRefτ : C.time - 1 < τ := by
      rw [← hreference]
      exact sub_lt_self _ (sq_pos_of_pos hr.1)
    let Z := C.atRegularPole a τ hab hJ
    have hband : Icc (splittingStart τ (2 * δ) r) (splittingEnd τ (2 * δ) r) ⊆
        Icc (splittingStart C.time δ 1) (splittingEnd C.time δ 1) :=
      hbandB.trans (Icc_subset_Icc hu.le hv.le)
    have hdomZ : ∀ t ∈ Icc (splittingStart τ (2 * δ) r) (splittingEnd τ (2 * δ) r),
        conjugateKernelMeasure C.data.S.base.metric Z.kernel τ C.data.basepoint t ≤
          ENNReal.ofReal (3 / 2 : ℝ) •
            conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t := by
      intro t ht
      rw [C.atRegularPole_conjugateKernelMeasure_eq a τ hab hJ ha hτT.le ht.1
        (ht.2.trans_lt horder.2) C.data.basepoint]
      exact hdomτ t (hbandB ht)
    have hbudget : (3 / 2 : ℝ) * δ ≤ (2 * δ) * r ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hrsq hε.1.le
      nlinarith only [hh]
    have hsplitZ : IsStronglySplit Z.data.S.base.metric Z.kernel Z.time (2 * δ) r
        Z.data.basepoint (k : ℤ) :=
      IsStronglySplit.transfer_pole_of_measure_domination (k := (k : ℤ)) hsplit Z.isKernel
        le_rfl le_rfl hε hr.1 (by norm_num) hband hdomZ hbudget
    have hstaticZ : IsAlmostStatic Z.data.S Z.kernel Z.time (2 * δ) r Z.data.basepoint :=
      IsAlmostStatic.transfer_pole_two_mul_of_measure_domination hstatic C.isKernel
        Z.isKernel hstart0 le_rfl le_rfl le_rfl (by linarith only [hsmallδ]) hr hτT.le
        hband hdomZ
    have hNpre : -(A + 1) ≤ pointedNashEntropy Z.data.S.base.metric Z.kernel
        (τ - r ^ 2) τ Z.data.basepoint := by
      change -(A + 1) ≤ pointedNashEntropy C.data.S.base.metric
        (C.atRegularPole a τ hab hJ).kernel (τ - r ^ 2) τ C.data.basepoint
      rw [hreference]
      rw [pointedNashEntropy_eq_of_kernel_row_eq C.data.S.base.metric
        (fun y => C.atRegularPole_kernel_eq a τ hab hJ ha hτT.le hstartref.le hRefτ le_rfl
          C.data.basepoint y)]
      exact hNτ.le
    let c := r⁻¹ ^ 2
    have hc : 0 < c := pow_pos (inv_pos.mpr hr.1) 2
    have hsqrt : Real.sqrt c = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.1.le)
    have hscale : Real.sqrt c * r = 1 := by rw [hsqrt, inv_mul_cancel₀ hr.1.ne']
    have hg := Z.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let W := Z.parabolicAtPole c hc hτC hab hg
    have hstartW : W.kernelStart = splittingStart W.time (2 * δ) 1 := by
      have hh := splittingStart_rescaled hc τ τ (2 * δ) r
      simpa only [sub_self, mul_zero, hscale, a, Z, W,
        ClosedUnitRicciSource.atRegularPole, ClosedUnitRicciSource.parabolicAtPole] using hh.symm
    have hclock : c * (τ - r ^ 2 - τ) = -1 := by
      calc
        c * (τ - r ^ 2 - τ) = -((r⁻¹ * r) ^ 2) := by dsimp only [c]; ring
        _ = -1 := by rw [inv_mul_cancel₀ (show r ≠ 0 from hr.1.ne')]; norm_num
    have hNunit : -(A + 1) ≤ W.entropy := by
      have he : W.entropy = pointedNashEntropy Z.data.S.base.metric Z.kernel
          (τ - r ^ 2) Z.time Z.data.basepoint :=
        Z.parabolicAtPole_entropy_eq c hc hτC hab hg
          (show Z.kernelStart ≤ τ - r ^ 2 by
            change a ≤ τ - r ^ 2
            rw [hreference]
            exact hstartref.le)
          (show τ - r ^ 2 < Z.time from sub_lt_self _ (sq_pos_of_pos hr.1))
          (show c * (τ - r ^ 2 - Z.time) = -1 from hclock)
      rw [he]
      exact hNpre
    have hsplitW : W.kSplit k (2 * δ) := by
      change IsStronglySplit (rescaledMetricFamily Z.data.S.base.metric c hc Z.time)
        (rescaledKernel (Module.finrank ℝ E) Z.kernel c Z.time) 0 (2 * δ) 1
        Z.data.basepoint (k : ℤ)
      simpa only [sub_self, mul_zero, hscale] using hsplitZ.rescaled hc Z.time hε hr.1
    have hstaticW : W.almostStatic (2 * δ) :=
      Z.parabolicAtPole_almostStatic c hc hτC hab hg hr.2 rfl hstaticZ
    have hW := hreg (2 * δ) ⟨hε.1, h2δ⟩ W hstartW.le
      (Z.parabolicAtPole_regular_slab c hc hτC hab hg hJ) hNunit hsplitW hstaticW
    rw [(Z.parabolicAtPoleComparison c hc hτC hab hg).radius] at hW
    change ENNReal.ofReal κ ≤ ENNReal.ofReal (Real.sqrt c) * Z.radius at hW
    rw [hsqrt] at hW
    have hr34 : (3 / 4 : ℝ) ≤ r := by nlinarith only [hrsq, hr.1, hr.2]
    have hZ : ENNReal.ofReal r * ENNReal.ofReal κ ≤ Z.radius := by
      calc
        ENNReal.ofReal r * ENNReal.ofReal κ ≤
            ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * Z.radius) :=
          mul_le_mul_right hW (ENNReal.ofReal r)
        _ = Z.radius := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne',
            ENNReal.ofReal_one, one_mul]
    calc
      ENNReal.ofReal δ ≤ ENNReal.ofReal (r * κ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith only [hr34, hκ, hδhalf, hδκ])
      _ = ENNReal.ofReal r * ENNReal.ofReal κ := ENNReal.ofReal_mul hr.1.le
      _ ≤ Z.radius := hZ
  exact ge_of_tendsto hRlim hlower

end Deselfsimilar

/-! ## Step 4: the working assumption at `Δ = 3` in dimension `n` -/

section WorkingAssumption

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Working assumption at `Δ = 3` in dimension `n ≥ 2`** (line 6034), from the every-scale
static bound with `n - 2` split coordinates (alternative (ii)) and `Prop_eps_reg_codim_2`
(alternative (i): `n` strong coordinates contain `n - 1`). At `n = 4` this is
`workingAssumptionThree_of_allScales_of_codimTwo`. -/
theorem workingAssumptionThree_of_allScalesGen {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n)
    (h17 : ∀ A : ℝ, SplitStaticRadiusBoundAllScales.{u} E ((n - 2 : ℕ) : ℤ) A)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E) :
    WorkingAssumptionStatement.{u} E 3 := by
  intro Y
  obtain ⟨η₀, hη₀, hstatic⟩ := h17 Y
  obtain ⟨ε₀, hε₀, hsplit⟩ := hCodim2 Y
  refine ⟨min η₀ ε₀, lt_min hη₀ hε₀, fun ε hε X r hr hstart hdom hN halt => ?_⟩
  have hεη : ε ∈ Ioc 0 η₀ := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hεε : ε ∈ Ioc 0 ε₀ := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  rcases halt with h | ⟨hst, h⟩
  · exact hsplit ε hεε X r hr hstart hdom hN (h.mono_dimension (by push_cast; omega))
  · exact hstatic ε hεη X r hr hstart hN (h.mono_dimension (by rw [hdim]; push_cast; omega)) hst

end WorkingAssumption

/-! ## Step 5: the working assumption in the canonical frame -/

/-- Shrinking the tolerance enlarges the window `[T - ε⁻¹ r², T]`. -/
private theorem splittingStart_antiW {T ε σ r : ℝ} (hε : 0 < ε) (hεσ : ε ≤ σ) :
    splittingStart T ε r ≤ splittingStart T σ r :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε hεσ) (sq_nonneg r)) T

/-- **The working assumption over `ℝⁿ` in the canonical frame** (`Aspt_working_ass`, Bamler
III, `RF-30-arxiv-2.tex` line ~4581). The argument of `prop171CanonicalTransport` with the
split dimensions `n + 3 - Δ` and `n + 1 - Δ`: a canonical datum with kernel slab the window
is a closed unit source, literal `(ε, r)`-staticity is scale-normalized
`((n + 3) ε, r)`-staticity, and splitting is monotone in the tolerance. -/
theorem canonicalSplittingRegularity_of_workingAssumption (n Δ : ℕ)
    (h : WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) Δ) :
    CanonicalSplittingRegularity.{u} n Δ := by
  intro Y
  obtain ⟨ε₀, hε₀, hh⟩ := h Y
  have hC3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hCpos : (0 : ℝ) < (n : ℝ) + 3 := by linarith only [hC3]
  have hm0 : 0 < min ε₀ (1 / 2) := lt_min hε₀ (by norm_num)
  have hm2 : min ε₀ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨min ε₀ (1 / 2) / ((n : ℝ) + 3), ⟨div_pos hm0 hCpos, ?_⟩, ?_⟩
  · rw [div_lt_one hCpos]; linarith only [hm2, hC3]
  intro M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN halt
  have hε0 : 0 < min ε₀ (1 / 2) / ((n : ℝ) + 3) := div_pos hm0 hCpos
  set ε := min ε₀ (1 / 2) / ((n : ℝ) + 3) with hε_def
  have hCε : ((n : ℝ) + 3) * ε ≤ min ε₀ (1 / 2) := by
    rw [hε_def, mul_div_cancel₀ _ hCpos.ne']
  have hεδ : ε ≤ ((n : ℝ) + 3) * ε := by nlinarith only [hε0, hC3]
  have hδ0 : 0 < ((n : ℝ) + 3) * ε := hε0.trans_le hεδ
  have hδε₀ : ((n : ℝ) + 3) * ε ≤ ε₀ := hCε.trans (min_le_left _ _)
  have hδ1 : ((n : ℝ) + 3) * ε < 1 := by linarith only [hCε, hm2]
  have hε1 : ε < 1 := hεδ.trans_lt hδ1
  have hεhalf : ε ≤ 1 / 2 := by linarith only [hεδ, hCε, hm2]
  obtain ⟨hae, heT⟩ := splitting_time_order (T := T) hε0 hε1 hr
  have hat : splittingStart T ε r < T := hae.trans heT
  have hKa := hK (splittingStart T ε r) T hat hwin
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hi hat hwin
  have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T ε r) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwin
  have hreg' : Ioo (splittingStart T ε r) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hwin)).trans hreg
  have : PreconnectedSpace M := hKa.preconnectedSpace hat
  have : ConnectedSpace M := { toPreconnectedSpace := this, toNonempty := ⟨p⟩ }
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D :=
    { M := M
      t2TangentBundle := FiberBundle.totalSpace_t2Space
      basepoint := p
      S := S
      isSolution := hS }
  let X : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin n)) :=
    { domain := D
      data := F
      compact := inferInstanceAs (CompactSpace M)
      connected := inferInstanceAs (ConnectedSpace M)
      interval := hi
      regular := hreg
      kernel := K
      kernelStart := splittingStart T ε r
      time := T
      isKernel := hKa }
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by
    rw [finrank_euclideanSpace_fin]
  have hfrZ : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℤ) = n := by
    rw [finrank_euclideanSpace_fin]
  have hstart := splittingStart_antiW (r := r) (T := T) hε0 hεδ
  have hb := hh (((n : ℝ) + 3) * ε) ⟨hδ0, hδε₀⟩ X r hr hstart
    ((Icc_subset_Icc hstart le_rfl).trans hwin) hN ?_
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεδ hr.le)).trans hb
  rw [hfrZ]
  rcases halt with hs | ⟨hst, hs⟩
  · exact Or.inl (hs.mono hε0 hεδ)
  · refine Or.inr ⟨?_, hs.mono hε0 hεδ⟩
    have ht := isScaleNormalizedAlmostStatic_of_isAlmostStatic S hS hKa hg hreg' hst hεhalf
      (by rw [hfr]; exact hδ1)
    rw [hfr] at ht
    exact ht

/-! ## The open child: the `Δ = 3` cone contradiction -/

/-- **Child (the `Δ = 3` cone contradiction of the Prop 17.1 reduction, dimensions `n ≥ 2`,
`n ≠ 4`).** Over `ℝⁿ`, assume `Prop_eps_reg_codim_2`, the working assumption at `Δ = 3`
(closed-unit and canonical), Theorems 15.28(b, a.e.), 15.50 (`k = n - 3`), 15.60 (A) and
15.69 at `Δ = 3`, and Theorem 15.80 on the diagonal `(n - 3, 2, 3)`. Then the unit-scale
static alternative holds: for every budget `A` there is `η₀ > 0` such that a closed unit
source over `ℝⁿ` that is strongly `(n - 3, η, 1)`-split and `(η, 1)`-static with
`𝒩(1) ≥ -A`, `η ≤ η₀`, has `r_Rm ≥ η`.

*Source.* `RF-30-arxiv-2.tex` lines 6014–6043: "By `Prop_eps_reg_codim_2` and since we
assumed `Prop_eps_reg_codim_4_weaker`, we may apply `Thm_SS_dimension_bound_limit` and
`Thm_limit_from_almost_cone` for `Δ = 3`". A counterexample sequence (orientation double
cover, `Prop_NN_almost_constant_selfsimilar`) has an `𝔽`-limit whose regular part is the
constant flow on `M'_∞ × ℝ^{n-3}`, `M'_∞` a three-dimensional Ricci-flat, hence flat, cone
over an oriented compact link `N²` with `sec ≡ 1` and `vol N = e^{W_∞} vol S² < vol S²`,
which is impossible. This is the `n ≠ 4` counterpart of `ConeChartsOfWorkingAssumptionThree`
composed with `prop171_of_oriented_cone_charts_production`.

*Why true.* The conclusion is the static half of Proposition 17.1 in dimension `n` at unit
scale, which the source proves for every `n` (`unitSplitStaticRadiusBound_of_prop171`
derives it from the closed-unit Proposition 17.1). For `n ≤ 3` there is no split coordinate
and the content is that static unit sources over `ℝ²`, `ℝ³` are regular at scale `η`.

*Why smaller than the target.* It takes the working assumption and canonical splitting
regularity at level `3` as premises; the target must produce them from level-`2` data
through Proposition 17.3 in dimension `n` (steps 1–5 above, proved or delegated to the other
hypotheses). -/
def Prop171StaticConeStepThreeStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
    EpsRegCodimTwoDomainStatement.{u} (EuclideanSpace ℝ (Fin n)) →
    WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) 3 →
    CanonicalSplittingRegularity.{u} n 3 →
    Thm1528NullSliceAEStatement.{u} (EuclideanSpace ℝ (Fin n)) n 3 →
    Thm1550Statement.{u} (EuclideanSpace ℝ (Fin n)) n 3 (n - 3) →
    Thm1560StaticStatement.{u} (EuclideanSpace ℝ (Fin n)) n 3 →
    Thm1569Statement.{u} (EuclideanSpace ℝ (Fin n)) n 3 →
    SplitConeLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n (n - 3) 2 3 →
    ∀ A : ℝ, UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n)) ((n : ℤ) - 3) A

/-! ## Headline -/

/-- **The staged `hOther` at `Δ = 3`** (`Prop171OtherDimensionsStagedStatement'' 3`), over
the open Gen children of Proposition 17.3 in each dimension `n ≥ 2`, `n ≠ 4` (`hConeLimG`,
owner C; `hLim`, owner A; `hStaged` at `Δ = 3`, owner A) and the `Δ = 3` cone contradiction
`Prop171StaticConeStepThreeStatement`. The flat-limit step is `codimTwoFlatLimitScalarGen`;
the level-`2` premises of Proposition 17.3 and both cone premises come from the target. -/
theorem prop171OtherDimensionsStaged''_three_of_children
    (hConeLimG : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hLim : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      CentredSplitStaticEntropyLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hStaged : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      NSplitConeLinkChartsStagedStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n 3)
    (hStep : Prop171StaticConeStepThreeStatement.{u}) :
    Prop171OtherDimensionsStagedStatement''.{u} 3 := by
  intro n hn h4 hCodim2 _ hCSR h1528 h1550 h1560 h1569 h1528' h1550' h1560' h1569' hCone1
    hCone2
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have h173 : Prop173StatementGen.{u} (EuclideanSpace ℝ (Fin n)) n :=
    prop173StatementGen_frontier_closed (codimTwoFlatLimitScalarGen hn) (hConeLimG n hn h4)
      (hLim n hn h4) (hStaged n hn h4) hCSR h1528 h1550 h1560 h1569 hCone1
  have hUnit2 : ∀ A : ℝ, UnitSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin n))
      ((n - 2 : ℕ) : ℤ) A := fun A =>
    unitSplitStaticRadiusBound_of_selfsimilarGen (h173 hdim (A + 1))
  have hW3 : WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) 3 :=
    workingAssumptionThree_of_allScalesGen hdim hn
      (splitStaticRadiusBoundAllScales_of_unit hUnit2) hCodim2
  have hCSR3 := canonicalSplittingRegularity_of_workingAssumption n 3 hW3
  have hUnit3 := hStep n hn h4 hCodim2 hW3 hCSR3 h1528' h1550' h1560' h1569' hCone2
  refine prop171CanonicalTransport n (prop171_of_unitGen hCodim2 ?_)
  rw [hdim]
  exact hUnit3

end RicciFlow.Bamler.Structure
