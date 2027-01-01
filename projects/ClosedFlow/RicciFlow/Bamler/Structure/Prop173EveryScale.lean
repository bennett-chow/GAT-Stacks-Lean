/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Corollaries
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.SplitStaticPoleTransfer
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole

/-! # The every-scale form of the two-split static radius bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, alternative (ii) of
`Aspt_working_ass` (line ~4581) at `Δ = 3`, `n = 4`: a point that is strongly
`(2, ε, r)`-split and `(ε, r)`-static with `𝒩(r²) ≥ -A` has `r_Rm ≥ ε r`, for
every `r > 0`. The literal source predicate `∫ R dν ≤ ε` is not scale
invariant, so the static test is the scale-normalized one
`IsScaleNormalizedAlmostStatic` (`r² ∫ R dν ≤ ε`), which agrees with the literal
one at `r = 1` and transports exactly under parabolic rescaling.

The deduction from the unit bound `UnitTwoSplitStaticRadiusBound` rescales the
radius `r` to one. Rescaling the supplied kernel needs local smoothness on its
whole slab, which can fail at a terminal pole, so the pole is first moved to
nearby earlier regular poles `τ` at radii `ρ` with `τ - ρ² = T - r²` (exactly the
endpoint step of `Prop173Corollaries`, now at scale `r`). Both tests transfer at
tolerance `2ε`, and continuity of the curvature radius returns the bound at `T`.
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

section Transfer

private theorem band_lintegral_le_of_measure_domination'
    {α : Type*} [MeasurableSpace α] (μ ν : ℝ → Measure α) (F : ℝ → α → ℝ≥0∞)
    {U V : Set ℝ} (hU : MeasurableSet U) (hUV : U ⊆ V)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμν : ∀ t ∈ U, μ t ≤ c • ν t) :
    (∫⁻ t in U, ∫⁻ x, F t x ∂μ t) ≤ c * ∫⁻ t in V, ∫⁻ x, F t x ∂ν t := by
  calc
    _ ≤ ∫⁻ t in U, c * ∫⁻ x, F t x ∂ν t := by
      apply setLIntegral_mono' hU
      intro t ht
      simpa only [lintegral_smul_measure, smul_eq_mul] using
        (lintegral_mono' (hμν t ht) (le_refl (F t)))
    _ = c * ∫⁻ t in U, ∫⁻ x, F t x ∂ν t := lintegral_const_mul' _ _ hc
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hUV) c

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strong splitting at an arbitrary old radius `R` transfers to a nearby pole
and radius `r` under a measure domination, with budget `w δ R² ≤ ε r²`. -/
theorem IsStronglySplit.transfer_pole_radius_of_measure_domination
    {g : ℝ → SmoothRiemannianMetric I M} {K L : KernelFunction M}
    {a b T T' δ ε R r weightFactor : ℝ} {p : M} {k : ℤ}
    (h : IsStronglySplit g K T δ R p k) (hL : IsEvolvingHeatKernel g a b L)
    (ha : a ≤ splittingStart T' ε r) (hTb : T' ≤ b)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) (hr : 0 < r) (hweightFactor : 0 ≤ weightFactor)
    (hband : Icc (splittingStart T' ε r) (splittingEnd T' ε r) ⊆
      Icc (splittingStart T δ R) (splittingEnd T δ R))
    (hdom : ∀ t ∈ Icc (splittingStart T' ε r) (splittingEnd T' ε r),
      conjugateKernelMeasure g L T' p t ≤ ENNReal.ofReal weightFactor • conjugateKernelMeasure g
          K T p t)
    (hbudget : weightFactor * δ * R ^ 2 ≤ ε * r ^ 2) : IsStronglySplit g L T' ε r p k := by
  obtain ⟨y, hy⟩ := h
  have hsmooth (i : Fin k.toNat) := (hy.smooth i).mono (prod_mono hband Subset.rfl)
  have hheat (i : Fin k.toNat) (t : ℝ)
      (ht : t ∈ Icc (splittingStart T' ε r) (splittingEnd T' ε r)) (x : M) :=
    (hy.heat i t (hband ht) x).mono hband
  have hgram (i j : Fin k.toNat) : splittingGramError g L T' ε r p y i j ≤ ENNReal.ofReal ε := by
    let F (t : ℝ) (x : M) := ENNReal.ofReal |(g t).inner x
      (Geometry.Operator.gradientFun (g t) (y i t) x)
      (Geometry.Operator.gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
    have hh := band_lintegral_le_of_measure_domination'
      (fun t => conjugateKernelMeasure g L T' p t) (fun t => conjugateKernelMeasure g K T p t)
      F measurableSet_Icc hband ENNReal.ofReal_ne_top hdom
    have hold := hy.gram i j
    change ENNReal.ofReal (R⁻¹ ^ 2) * (∫⁻ t in _, ∫⁻ x, F t x ∂_) ≤ _ at hold
    have hold' : (∫⁻ t in Icc (splittingStart T δ R) (splittingEnd T δ R),
        ∫⁻ x, F t x ∂conjugateKernelMeasure g K T p t) ≤ ENNReal.ofReal (R ^ 2 * δ) := by
      calc
        _ = ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal (R⁻¹ ^ 2) *
            ∫⁻ t in Icc (splittingStart T δ R) (splittingEnd T δ R),
              ∫⁻ x, F t x ∂conjugateKernelMeasure g K T p t) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
            show R ^ 2 * R⁻¹ ^ 2 = 1 by field_simp, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (R ^ 2) * ENNReal.ofReal δ := mul_le_mul_right hold _
        _ = ENNReal.ofReal (R ^ 2 * δ) := (ENNReal.ofReal_mul (sq_nonneg _)).symm
    have hreal : r⁻¹ ^ 2 * (weightFactor * (R ^ 2 * δ)) ≤ ε := by
      calc
        _ = r⁻¹ ^ 2 * (weightFactor * δ * R ^ 2) := by ring
        _ ≤ r⁻¹ ^ 2 * (ε * r ^ 2) := mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
        _ = ε := by field_simp [hr.ne']
    change ENNReal.ofReal (r⁻¹ ^ 2) * (∫⁻ t in _, ∫⁻ x, F t x ∂_) ≤ _
    apply (mul_le_mul_right (hh.trans (mul_le_mul_right hold' _)) _).trans
    rw [← ENNReal.ofReal_mul hweightFactor, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal
  obtain ⟨v, hv⟩ := exists_strongSplittingMap_sub_const hL ha hTb hε.1 hε.2 hr p y
    hsmooth hheat hgram
  exact ⟨_, hv⟩

omit [I.Boundaryless] in
/-- Scale-normalized staticity at an old radius `R` transfers with tolerance
`2δ` to a nearby earlier pole at any radius `r ≤ R`, under a three-halves
measure bound. The signed scalar mean is handled by adding the old lower bound. -/
theorem IsScaleNormalizedAlmostStatic.transfer_pole_two_mul_of_measure_domination
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {K L : KernelFunction M} {a b a' b' T T' δ R r : ℝ} {p : M}
    (h : IsScaleNormalizedAlmostStatic S K T δ R p)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hL : IsEvolvingHeatKernel S.base.metric a' b' L)
    (ha : a ≤ splittingStart T δ R) (hTb : T ≤ b)
    (ha' : a' ≤ splittingStart T' (2 * δ) r) (hTb' : T' ≤ b')
    (hδ : δ < 1 / 2) (hr : 0 < r) (hrR : r ≤ R) (hT'T : T' ≤ T)
    (hband : Icc (splittingStart T' (2 * δ) r) (splittingEnd T' (2 * δ) r) ⊆
      Icc (splittingStart T δ R) (splittingEnd T δ R))
    (hdom : ∀ t ∈ Icc (splittingStart T' (2 * δ) r) (splittingEnd T' (2 * δ) r),
      conjugateKernelMeasure S.base.metric L T' p t ≤
        ENNReal.ofReal (3 / 2 : ℝ) • conjugateKernelMeasure S.base.metric K T p t) :
    IsScaleNormalizedAlmostStatic S L T' (2 * δ) r p := by
  have hδpos : 0 < δ := h.epsilon_pos
  have hR : 0 < R := h.radius_pos
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδpos, by linarith only [hδ]⟩
  have hneworder := splitting_time_order (T := T') hε.1 hε.2 hr
  have hstart := (hband ⟨le_rfl, hneworder.1.le⟩).1
  have hrsq : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hinvsq : R⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hR.le)
    ((inv_le_inv₀ hR hr).mpr hrR) 2
  refine ⟨hε.1, hε.2, hr, (Icc_subset_Icc hstart hT'T).trans h.time_domain, ?_, ?_, ?_⟩
  · let F (t : ℝ) (x : M) := ENNReal.ofReal
      (Tensor0SBundle.normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
    have hh := band_lintegral_le_of_measure_domination'
      (fun t => conjugateKernelMeasure S.base.metric L T' p t)
      (fun t => conjugateKernelMeasure S.base.metric K T p t) F measurableSet_Icc hband
      ENNReal.ofReal_ne_top hdom
    have hold := h.ricci_energy
    change ENNReal.ofReal (R ^ 2) * (∫⁻ t in _, ∫⁻ x, F t x ∂_) ≤ _ at hold
    change ENNReal.ofReal (r ^ 2) * (∫⁻ t in _, ∫⁻ x, F t x ∂_) ≤ _
    calc
      _ ≤ ENNReal.ofReal (R ^ 2) * (ENNReal.ofReal (3 / 2 : ℝ) *
          ∫⁻ t in Icc (splittingStart T δ R) (splittingEnd T δ R),
            ∫⁻ x, F t x ∂conjugateKernelMeasure S.base.metric K T p t) := by
        gcongr
      _ = ENNReal.ofReal (3 / 2 : ℝ) * (ENNReal.ofReal (R ^ 2) *
          ∫⁻ t in Icc (splittingStart T δ R) (splittingEnd T δ R),
            ∫⁻ x, F t x ∂conjugateKernelMeasure S.base.metric K T p t) := by ring
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) * ENNReal.ofReal δ := mul_le_mul_right hold _
      _ = ENNReal.ofReal ((3 / 2 : ℝ) * δ) :=
        (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)).symm
      _ ≤ ENNReal.ofReal (2 * δ) := ENNReal.ofReal_le_ofReal (by linarith only [hδpos])
  · intro t ht
    have htold := hband ht
    have htT := htold.2.trans_lt (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one
      hR).2
    have htT' := ht.2.trans_lt hneworder.2
    let μ := conjugateKernelMeasure S.base.metric K T p t
    let ν := conjugateKernelMeasure S.base.metric L T' p t
    let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate (ha.trans htold.1) htT.le
        hTb p
    let : IsProbabilityMeasure ν := hL.isProbabilityMeasure_conjugate (ha'.trans ht.1) htT'.le
        hTb' p
    let Rs := metricScalarAt (S.base.metric t)
    let κ := δ * R⁻¹ ^ 2
    have hRκ : R ^ 2 * κ = δ := by dsimp only [κ]; field_simp
    have hcont : Continuous Rs := (metricScalar_smooth (S.base.metric t)).continuous
    have hμ : Integrable Rs μ := hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hν : Integrable Rs ν := hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnonneg (x : M) : 0 ≤ Rs x + κ := by
      have hh := h.scalar_lower t htold x
      dsimp only [Rs, κ]
      linarith only [hh]
    have hh := integral_mono_measure (hdom t ht) (Eventually.of_forall hnonneg)
      ((hμ.add (integrable_const κ)).smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2),
        smul_eq_mul] at hh
    have hμeq : (∫ x, (Rs x + κ) ∂μ) = (∫ x, Rs x ∂μ) + κ := by
      rw [integral_add hμ (integrable_const κ)]; simp
    have hνeq : (∫ x, (Rs x + κ) ∂ν) = (∫ x, Rs x ∂ν) + κ := by
      rw [integral_add hν (integrable_const κ)]; simp
    rw [hμeq, hνeq] at hh
    have hold := h.scalar_upper t htold
    change R ^ 2 * (∫ x, Rs x ∂μ) ≤ δ at hold
    have hmeanμ : (∫ x, Rs x ∂μ) ≤ κ :=
      le_of_mul_le_mul_left (hold.trans_eq hRκ.symm) (sq_pos_of_pos hR)
    have hmeanν : (∫ x, Rs x ∂ν) ≤ 2 * κ := by linarith only [hh, hmeanμ]
    change r ^ 2 * (∫ x, Rs x ∂ν) ≤ 2 * δ
    rcases le_total (∫ x, Rs x ∂ν) 0 with hneg | hpos
    · nlinarith only [hneg, sq_nonneg r, hδpos]
    · calc
        r ^ 2 * (∫ x, Rs x ∂ν) ≤ R ^ 2 * (∫ x, Rs x ∂ν) :=
          mul_le_mul_of_nonneg_right hrsq hpos
        _ ≤ R ^ 2 * (2 * κ) := mul_le_mul_of_nonneg_left hmeanν (sq_nonneg R)
        _ = 2 * δ := by rw [← hRκ]; ring
  · intro t ht x
    have hh := h.scalar_lower t (hband ht) x
    have hb := mul_le_mul_of_nonneg_left hinvsq hδpos.le
    nlinarith only [hb, hh, hδpos, sq_nonneg r⁻¹]

end Transfer

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Bamler v2 `Aspt_working_ass` (ii), four-dimensional every-scale form.**
One tolerance `η₀` works for every closed row with `𝒩(r²) ≥ -A` at every radius
`r > 0`: strong `(2, η, r)`-splitting and scale-normalized `(η, r)`-staticity at
tolerance `η ≤ η₀` force `r_Rm ≥ η r` at the pole. At `r = 1` the hypotheses are
those of `UnitTwoSplitStaticRadiusBound`. -/
def TwoSplitStaticRadiusBoundAllScales (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E, ∀ r : ℝ, 0 < r →
    X.kernelStart ≤ splittingStart X.time η r →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint →
    IsStronglySplit X.data.S.base.metric X.kernel X.time η r X.data.basepoint 2 →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η r X.data.basepoint →
      ENNReal.ofReal (η * r) ≤ X.radius

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The radius of an earlier pole keeping the reference time `T - r²`. -/
private def shiftedRadius (T r τ : ℝ) : ℝ := Real.sqrt (τ - (T - r ^ 2))

/-- Bands for shifted earlier poles keeping the reference time `T - r²`
(the scale-`r` form of the band lemma of `Prop173Corollaries`). -/
private theorem exists_band_for_shifted_poles_at_scale
    {T δ r : ℝ} (hδ : 0 < δ) (hsmall : δ < 1 / 4) (hr : 0 < r) :
    ∃ u v : ℝ, splittingStart T δ r < u ∧ v < splittingEnd T δ r ∧ v < T ∧
      ∀ᶠ τ in 𝓝[<] T,
        shiftedRadius T r τ ∈ Ioc (0 : ℝ) r ∧
        (3 / 4 : ℝ) * r ^ 2 ≤ shiftedRadius T r τ ^ 2 ∧
        Icc (splittingStart τ (2 * δ) (shiftedRadius T r τ))
            (splittingEnd τ (2 * δ) (shiftedRadius T r τ)) ⊆ Icc u v ∧
        splittingStart τ (2 * δ) (shiftedRadius T r τ) < T - r ^ 2 ∧
        τ - shiftedRadius T r τ ^ 2 = T - r ^ 2 := by
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith only [hsmall]⟩
  have hδone : δ < 1 := by linarith only [hsmall]
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hstartgap : splittingStart T δ r < splittingStart T (2 * δ) r := by
    have hh := (inv_lt_inv₀ hε.1 hδ).mpr (by linarith only [hδ] : δ < 2 * δ)
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right hh hr2) T
  have hendgap : splittingEnd T (2 * δ) r < splittingEnd T δ r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right (by linarith only [hδ] : δ < 2 * δ) hr2) T
  let u := (splittingStart T δ r + splittingStart T (2 * δ) r) / 2
  let v := (splittingEnd T (2 * δ) r + splittingEnd T δ r) / 2
  have hu : splittingStart T δ r < u ∧ u < splittingStart T (2 * δ) r := by
    dsimp only [u]; constructor <;> linarith only [hstartgap]
  have hv : splittingEnd T (2 * δ) r < v ∧ v < splittingEnd T δ r := by
    dsimp only [v]; constructor <;> linarith only [hendgap]
  have hvT : v < T := hv.2.trans (splitting_time_order (T := T) hδ hδone hr).2
  have hrT : shiftedRadius T r T = r := by
    simp only [shiftedRadius, sub_sub_cancel, Real.sqrt_sq hr.le]
  have hstartref : splittingStart T (2 * δ) r < T - r ^ 2 := by
    have hh := (one_lt_inv₀ hε.1).mpr hε.2
    simp only [splittingStart]
    nlinarith only [hh, hr2]
  have hscont : Continuous (fun τ => splittingStart τ (2 * δ) (shiftedRadius T r τ)) := by
    unfold splittingStart shiftedRadius
    fun_prop
  have hecont : Continuous (fun τ => splittingEnd τ (2 * δ) (shiftedRadius T r τ)) := by
    unfold splittingEnd shiftedRadius
    fun_prop
  have hsnear : ∀ᶠ τ in 𝓝 T, u < splittingStart τ (2 * δ) (shiftedRadius T r τ) :=
    hscont.continuousAt.eventually (eventually_gt_nhds (by simpa only [hrT] using hu.2))
  have henear : ∀ᶠ τ in 𝓝 T, splittingEnd τ (2 * δ) (shiftedRadius T r τ) < v :=
    hecont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hv.1))
  have hrefnear : ∀ᶠ τ in 𝓝 T, splittingStart τ (2 * δ) (shiftedRadius T r τ) < T - r ^ 2 :=
    hscont.continuousAt.eventually (eventually_lt_nhds (by simpa only [hrT] using hstartref))
  refine ⟨u, v, hu.1, hv.2, hvT, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hsnear, nhdsWithin_le_nhds henear,
    nhdsWithin_le_nhds hrefnear,
    nhdsWithin_le_nhds (eventually_gt_nhds
      (sub_lt_self T (by positivity : (0 : ℝ) < r ^ 2 / 4))), self_mem_nhdsWithin]
    with τ hsτ heτ hrefτ hnearτ hτT
  change τ < T at hτT
  have harg : 0 < τ - (T - r ^ 2) := by linarith only [hnearτ, hr2]
  have hrpos : 0 < shiftedRadius T r τ := Real.sqrt_pos.mpr harg
  have hrsq : shiftedRadius T r τ ^ 2 = τ - (T - r ^ 2) := Real.sq_sqrt harg.le
  have hrle : shiftedRadius T r τ ≤ r := by
    calc
      shiftedRadius T r τ ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt (by linarith only [hτT])
      _ = r := Real.sqrt_sq hr.le
  refine ⟨⟨hrpos, hrle⟩, ?_, Icc_subset_Icc hsτ.le heτ.le, hrefτ, ?_⟩
  · linarith only [hrsq, hnearτ]
  · linarith only [hrsq]

/-- **Smooth-slab rescaling step.** When the supplied kernel slab is locally
smooth, the unit bound applies after rescaling the radius `r` to one. -/
private theorem radius_lower_of_unit_at_scale [NeZero (Module.finrank ℝ E)] {B η₀ : ℝ}
    (hbound : ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
      X.kernelStart ≤ splittingStart X.time η 1 →
      -B ≤ X.entropy → X.twoSplit η → X.almostStatic η → ENNReal.ofReal η ≤ X.radius)
    {η r : ℝ} (hη : η ∈ Ioc 0 η₀) (hr : 0 < r) (X : ClosedUnitRicciSource.{u} E)
    (hT : X.time ∈ X.domain.carrier) (hab : X.kernelStart < X.time)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time)
    (ha : X.kernelStart ≤ splittingStart X.time η r)
    (hN : -B ≤ pointedNashEntropy X.data.S.base.metric X.kernel (X.time - r ^ 2) X.time
      X.data.basepoint)
    (hsplit : IsStronglySplit X.data.S.base.metric X.kernel X.time η r X.data.basepoint 2)
    (hst : IsScaleNormalizedAlmostStatic X.data.S X.kernel X.time η r X.data.basepoint) :
    ENNReal.ofReal (η * r) ≤ X.radius := by
  have hη1 : η ∈ Ioo (0 : ℝ) 1 := ⟨hη.1, hst.epsilon_lt_one⟩
  let c := r⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hr) 2
  have hsqrt : Real.sqrt c = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  have hscale : Real.sqrt c * r = 1 := by rw [hsqrt, inv_mul_cancel₀ hr.ne']
  let Z := X.parabolicAtPole c hc hT hab hg
  have hnewstart : Z.kernelStart ≤ splittingStart Z.time η 1 := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right ha X.time) hc.le
    have he := splittingStart_rescaled hc X.time X.time η r
    simpa only [sub_self, mul_zero, hscale, ClosedUnitRicciSource.parabolicAtPole,
      Z] using (hh.trans_eq he.symm)
  have hage : X.kernelStart ≤ X.time - r ^ 2 := by
    have hi := (one_le_inv₀ hη1.1).mpr hη1.2.le
    have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    dsimp only [splittingStart] at ha
    linarith only [ha, hh]
  have hclock : c * (X.time - r ^ 2 - X.time) = -1 := by
    calc
      c * (X.time - r ^ 2 - X.time) = -((r⁻¹ * r) ^ 2) := by dsimp only [c]; ring
      _ = -1 := by rw [inv_mul_cancel₀ hr.ne']; norm_num
  have hNZ : -B ≤ Z.entropy := by
    rw [X.parabolicAtPole_entropy_eq c hc hT hab hg hage
      (sub_lt_self _ (sq_pos_of_pos hr)) hclock]
    exact hN
  have hsplitZ : Z.twoSplit η := by
    change IsStronglySplit (rescaledMetricFamily X.data.S.base.metric c hc X.time)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint 2
    simpa only [sub_self, mul_zero, hscale] using hsplit.rescaled hc X.time hη1 hr
  have hstaticZ : Z.almostStatic η := by
    change IsAlmostStatic (parabolicSolution X.data.S X.time c hc hT)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c X.time) 0 η 1 X.data.basepoint
    apply (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mp
    simpa only [sub_self, mul_zero, hscale] using hst.rescaled hc X.time hT
  have hZ := hbound η hη Z hnewstart hNZ hsplitZ hstaticZ
  rw [(X.parabolicAtPoleComparison c hc hT hab hg).radius] at hZ
  change ENNReal.ofReal η ≤ ENNReal.ofReal (Real.sqrt c) * X.radius at hZ
  rw [hsqrt] at hZ
  calc
    ENNReal.ofReal (η * r) = ENNReal.ofReal r * ENNReal.ofReal η := by
      rw [mul_comm, ENNReal.ofReal_mul hr.le]
    _ ≤ ENNReal.ofReal r * (ENNReal.ofReal r⁻¹ * X.radius) := mul_le_mul_right hZ _
    _ = X.radius := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
        ENNReal.ofReal_one, one_mul]

/-- **The unit bound implies the every-scale bound.** The unit bound at budget
`A + 1` is applied at nearby earlier regular poles `τ` at radii `ρ` with
`τ - ρ² = T - r²`; the tests transfer at tolerance `2η`, and continuity of the
curvature radius from the left returns the bound at the original pole. -/
theorem twoSplitStaticRadiusBoundAllScales_of_unit [NeZero (Module.finrank ℝ E)]
    (h : ∀ A : ℝ, UnitTwoSplitStaticRadiusBound.{u} E A) (A : ℝ) :
    TwoSplitStaticRadiusBoundAllScales.{u} E A := by
  obtain ⟨η₀, hη₀, hbound⟩ := h (A + 1)
  refine ⟨min (1 / 8) (η₀ / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro δ hδI C r hr hstart0 hN hsplit hstatic
  have hδ : 0 < δ := hδI.1
  have hsmallδ : δ < 1 / 4 := (hδI.2.trans (min_le_left _ _)).trans_lt (by norm_num)
  have hδhalf : δ ≤ η₀ / 2 := hδI.2.trans (min_le_right _ _)
  have h2δ : 2 * δ ≤ η₀ := by linarith only [hδhalf]
  have hε : 2 * δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by norm_num) hδ, by linarith only [hsmallδ]⟩
  have hδ1 : δ < 1 := by linarith only [hsmallδ]
  have hunit : C.kernelStart ≤ C.time - r ^ 2 := by
    refine hstart0.trans ?_
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1.le
    have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    simp only [splittingStart]
    linarith only [hh]
  obtain ⟨u, v, hu, hv, hvT, hgeom⟩ :=
    exists_band_for_shifted_poles_at_scale (T := C.time) hδ hsmallδ hr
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
  have hOldOrder := splitting_time_order (T := C.time) hδ hδ1 hr
  have hOldStart : splittingStart C.time δ r < C.time := hOldOrder.1.trans hOldOrder.2
  have hTC : C.time ∈ C.domain.carrier := hstatic.time_domain ⟨hOldStart.le, le_rfl⟩
  have hopen : Ioo (splittingStart C.time δ r) C.time ⊆ interior C.domain.carrier :=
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
  let cN := C.time - r ^ 2 / 2
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hcN : cN < C.time := by dsimp only [cN]; linarith only [hr2]
  have hscN : C.time - r ^ 2 < cN := by dsimp only [cN]; linarith only [hr2]
  have hNlim : Tendsto (fun τ => pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - r ^ 2) τ C.data.basepoint) (𝓝[<] C.time)
      (𝓝 (pointedNashEntropy C.data.S.base.metric C.kernel (C.time - r ^ 2) C.time
        C.data.basepoint)) := by
    have hh := pointedNashEntropy_continuousOn_fixed_earlier_time C.isKernel
      hunit hscN C.data.basepoint C.time ⟨hcN.le, le_rfl⟩
    change Tendsto _ (𝓝[Icc cN C.time] C.time) _ at hh
    rw [nhdsWithin_Icc_eq_nhdsLE hcN] at hh
    exact hh.mono_left (nhdsWithin_mono C.time Iio_subset_Iic_self)
  have hNpoint : -(A + 1) < pointedNashEntropy C.data.S.base.metric C.kernel
      (C.time - r ^ 2) C.time C.data.basepoint := by linarith only [hN]
  have hNnear := hNlim.eventually (eventually_gt_nhds hNpoint)
  have hlower : ∀ᶠ τ in 𝓝[<] C.time,
      ENNReal.ofReal (δ * r) ≤ curvatureRadius C.data.S C.data.basepoint τ := by
    filter_upwards [hgeom, hdomPast, hNnear, self_mem_nhdsWithin]
      with τ hgeo hdomτ hNτ hτT
    rcases hgeo with ⟨hρ, hρsq, hbandB, hstartref, hreference⟩
    let ρ := shiftedRadius C.time r τ
    let a := splittingStart τ (2 * δ) ρ
    have horder := splitting_time_order (T := τ) hε.1 hε.2 hρ.1
    have hab : a < τ := horder.1.trans horder.2
    have haOld : splittingStart C.time δ r < a :=
      hu.trans_le ((hbandB ⟨le_rfl, horder.1.le⟩).1)
    have ha : C.kernelStart ≤ a := hstart0.trans haOld.le
    have hJ : Icc a τ ⊆ C.domain.regular := by
      intro t ht
      exact C.regular (hopen ⟨haOld.trans_le ht.1, ht.2.trans_lt hτT⟩)
    have hτC : τ ∈ C.domain.carrier := C.domain.regular_subset (hJ ⟨hab.le, le_rfl⟩)
    have hRefτ : C.time - r ^ 2 < τ := by
      rw [← hreference]
      exact sub_lt_self _ (sq_pos_of_pos hρ.1)
    let Z := C.atRegularPole a τ hab hJ
    have hband : Icc (splittingStart τ (2 * δ) ρ) (splittingEnd τ (2 * δ) ρ) ⊆
        Icc (splittingStart C.time δ r) (splittingEnd C.time δ r) :=
      hbandB.trans (Icc_subset_Icc hu.le hv.le)
    have hdomZ : ∀ t ∈ Icc (splittingStart τ (2 * δ) ρ) (splittingEnd τ (2 * δ) ρ),
        conjugateKernelMeasure C.data.S.base.metric Z.kernel τ C.data.basepoint t ≤
          ENNReal.ofReal (3 / 2 : ℝ) •
            conjugateKernelMeasure C.data.S.base.metric C.kernel C.time C.data.basepoint t := by
      intro t ht
      rw [C.atRegularPole_conjugateKernelMeasure_eq a τ hab hJ ha hτT.le ht.1
        (ht.2.trans_lt horder.2) C.data.basepoint]
      exact hdomτ t (hbandB ht)
    have hbudget : (3 / 2 : ℝ) * δ * r ^ 2 ≤ (2 * δ) * ρ ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left hρsq hε.1.le
      nlinarith only [hh]
    have hsplitZ : IsStronglySplit Z.data.S.base.metric Z.kernel Z.time (2 * δ) ρ
        Z.data.basepoint 2 :=
      IsStronglySplit.transfer_pole_radius_of_measure_domination (k := 2) hsplit Z.isKernel
        le_rfl le_rfl hε hr hρ.1 (by norm_num) hband hdomZ hbudget
    have hstaticZ : IsScaleNormalizedAlmostStatic Z.data.S Z.kernel Z.time (2 * δ) ρ
        Z.data.basepoint :=
      IsScaleNormalizedAlmostStatic.transfer_pole_two_mul_of_measure_domination hstatic
        C.isKernel Z.isKernel hstart0 le_rfl le_rfl le_rfl (by linarith only [hsmallδ])
        hρ.1 hρ.2 hτT.le hband hdomZ
    have hNZ : -(A + 1) ≤ pointedNashEntropy Z.data.S.base.metric Z.kernel
        (Z.time - ρ ^ 2) Z.time Z.data.basepoint := by
      change -(A + 1) ≤ pointedNashEntropy C.data.S.base.metric
        (C.atRegularPole a τ hab hJ).kernel (τ - ρ ^ 2) τ C.data.basepoint
      rw [hreference]
      rw [pointedNashEntropy_eq_of_kernel_row_eq C.data.S.base.metric
        (fun y => C.atRegularPole_kernel_eq a τ hab hJ ha hτT.le hstartref.le hRefτ le_rfl
          C.data.basepoint y)]
      exact hNτ.le
    have hg : MetricFamilyLocallySmoothOn Z.data.S.base.metric Z.kernelStart Z.time :=
      C.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
    have hW := radius_lower_of_unit_at_scale hbound ⟨hε.1, h2δ⟩ hρ.1 Z hτC hab hg le_rfl
      hNZ hsplitZ hstaticZ
    have hρr : r ≤ 2 * ρ := by nlinarith only [hρsq, hρ.1, hr]
    calc
      ENNReal.ofReal (δ * r) ≤ ENNReal.ofReal (2 * δ * ρ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_left hρr hδ.le])
      _ ≤ Z.radius := hW
  exact ge_of_tendsto hRlim hlower

/-- **Proposition 17.3 implies the every-scale bound** (Bamler III, alternative
(ii) of `Aspt_working_ass`, line ~4581), in dimension four, every entropy budget. -/
theorem twoSplitStaticRadiusBoundAllScales_of_prop173 (h : Prop173Statement.{u} E)
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) : TwoSplitStaticRadiusBoundAllScales.{u} E A := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact twoSplitStaticRadiusBoundAllScales_of_unit
    (fun B => unitTwoSplitStaticRadiusBound_of_prop173 h hdim B) A

end RicciFlow.Bamler.Structure
