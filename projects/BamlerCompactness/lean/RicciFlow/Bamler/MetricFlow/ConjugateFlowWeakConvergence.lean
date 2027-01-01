/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowMoments
import RicciFlow.MeasureTheory.WassersteinOne.Lipschitz
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
import Mathlib.Probability.ConditionalProbability
/-! # Weak convergence of conjugate heat flows at time-wise times
Journal Theorem 6.15(b), the weak-convergence assertion, qualified. If metric flow pairs converge
within a correspondence, uniformly over a set containing a time `t₀`, and conjugate heat flows on
past truncations converge within the same correspondence, then the embedded probabilities at
`t₀` converge weakly, tested by bounded Lipschitz functions, provided the limit interval
continues after `t₀`. No moment assumption is made. The printed statement fails without later
limit times (the instantaneous-collapse example with alternating final points).

The proof reweights optimal couplings at a later time-wise time `T` by a bounded density on the
limit coordinate only, the normalized restriction of the limit probability to a large ball. The
reweighted probabilities converge strictly, have dominated densities and finite first moment, so
Theorem 6.13 applies, and domination squeezes the integrals at `t₀`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
universe u v
noncomputable section
namespace MeasureTheory.ProbabilityMeasure

/-- A probability dominated by `(ofReal a)⁻¹` times another has integrals of `[0,1]`-valued
functions within `1 - a` after scaling by `a`. -/
theorem abs_integral_sub_mul_integral_le_of_le_smul {X : Type*} [MeasurableSpace X]
    (μ ρ : ProbabilityMeasure X) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hρ : (ρ : Measure X) ≤ (ENNReal.ofReal a)⁻¹ • (μ : Measure X)) {g : X → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    |∫ x, g x ∂(μ : Measure X) - a * ∫ x, g x ∂(ρ : Measure X)| ≤ 1 - a := by
  have hbound (h : X → ℝ) (hh : Measurable h) (h01 : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
      a * ∫ x, h x ∂(ρ : Measure X) ≤ ∫ x, h x ∂(μ : Measure X) := by
    have hμi : Integrable h (μ : Measure X) :=
      Integrable.of_bound hh.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(h01 x).1], (h01 x).2⟩)
    have h1 := integral_mono_measure hρ (ae_of_all _ fun x => (h01 x).1)
      (hμi.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha0).ne'))
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha0.le,
      smul_eq_mul] at h1
    calc a * ∫ x, h x ∂(ρ : Measure X) ≤ a * (a⁻¹ * ∫ x, h x ∂(μ : Measure X)) :=
          mul_le_mul_of_nonneg_left h1 ha0.le
      _ = ∫ x, h x ∂(μ : Measure X) := by field_simp
  have hint (ν : ProbabilityMeasure X) : Integrable g (ν : Measure X) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hg01 x).1], (hg01 x).2⟩)
  have h₁ := hbound g hg hg01
  have h₂ := hbound (fun x => 1 - g x) (measurable_const.sub hg)
    fun x => ⟨by linarith [(hg01 x).2], by linarith [(hg01 x).1]⟩
  rw [integral_sub (integrable_const 1) (hint ρ), integral_sub (integrable_const 1) (hint μ)]
    at h₂
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h₂
  rw [abs_le]
  constructor <;> nlinarith
/-- A Lipschitz test changes its integral by at most its constant times the primal transport
distance, in any Borel pseudometric space. -/
theorem abs_integral_sub_le_mul_wassersteinOnePrimal {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (α β : ProbabilityMeasure Z) (f : Z →ᵇ ℝ)
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    ENNReal.ofReal |∫ z, f z ∂(α : Measure Z) - ∫ z, f z ∂(β : Measure Z)| ≤
      K * wassersteinOnePrimal α β := by
  have hfm : Measurable f := f.continuous.measurable
  have hbd (z : Z) : |f z| ≤ ‖f‖ := by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm z
  by_cases hK : K = 0
  · subst hK
    obtain ⟨z₀⟩ := α.nonempty
    have hc (z : Z) : f z = f z₀ := dist_le_zero.mp (by simpa using hf.dist_le_mul z z₀)
    simp only [hc, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, abs_zero,
      ENNReal.ofReal_zero, zero_le]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
  rw [wassersteinOnePrimal, ENNReal.mul_iInf_of_ne hK0 ENNReal.coe_ne_top]
  refine le_iInf fun q => ?_
  rw [ENNReal.mul_iInf_of_ne hK0 ENNReal.coe_ne_top]
  refine le_iInf fun hq => ?_
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hb (g : Z × Z → ℝ) (hg : Measurable g) (hgb : ∀ p, |g p| ≤ 2 * ‖f‖) :
      Integrable g q :=
    Integrable.of_bound hg.aestronglyMeasurable (2 * ‖f‖) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hgb p)
  have hfst : ∫ z, f z ∂(α : Measure Z) = ∫ p, f p.1 ∂q := by
    rw [← hq.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable
      hfm.aestronglyMeasurable]
  have hsnd : ∫ z, f z ∂(β : Measure Z) = ∫ p, f p.2 ∂q := by
    rw [← hq.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable
      hfm.aestronglyMeasurable]
  have hi₁ := hb (fun p => f p.1) (hfm.comp measurable_fst) fun p =>
    (hbd p.1).trans (by linarith [norm_nonneg f])
  have hi₂ := hb (fun p => f p.2) (hfm.comp measurable_snd) fun p =>
    (hbd p.2).trans (by linarith [norm_nonneg f])
  have hia := hb (fun p => |f p.1 - f p.2|)
    (continuous_abs.measurable.comp ((hfm.comp measurable_fst).sub (hfm.comp measurable_snd)))
      fun p => by
      rw [abs_abs]
      exact (abs_sub _ _).trans (by linarith [hbd p.1, hbd p.2])
  rw [hfst, hsnd, ← integral_sub hi₁ hi₂]
  refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hia (ae_of_all _ fun _ => abs_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun p => ?_
  rw [← Real.dist_eq, ← edist_dist]
  exact hf.edist_le_mul p.1 p.2

/-- Integrals of a bounded continuous test against an image probability. -/
theorem integral_map_of_continuous {X Z : Type*} [MeasurableSpace X] [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (ρ : ProbabilityMeasure X) {φ : X → Z}
    (hφ : Measurable φ) (f : Z →ᵇ ℝ) :
    ∫ z, f z ∂(ρ.map φ : Measure Z) = ∫ x, f (φ x) ∂(ρ : Measure X) :=
  integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable

/-- A Lipschitz test composed with two measurable maps changes its integral by at most its
constant times the primal transport distance of the image probabilities. -/
theorem abs_integral_comp_sub_le_mul_wassersteinOnePrimal {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {φ : X → Z} {ψ : Y → Z}
    (hφ : Measurable φ) (hψ : Measurable ψ) (f : Z →ᵇ ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ENNReal.ofReal |∫ x, f (φ x) ∂(μ : Measure X) - ∫ y, f (ψ y) ∂(ν : Measure Y)| ≤
      K * wassersteinOnePrimal (μ.map φ) (ν.map ψ) := by
  rw [← integral_map_of_continuous μ hφ f, ← integral_map_of_continuous ν hψ f]
  exact abs_integral_sub_le_mul_wassersteinOnePrimal _ _ f hf
end MeasureTheory.ProbabilityMeasure

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Journal Theorem 6.15(b), weak convergence, qualified by later limit times: if the pairs
converge within the correspondence uniformly over a set containing `t₀`, and conjugate heat
flows on downward-closed past truncations converge within the same correspondence, the limit
truncation containing the actual times before `Tf > t₀` and the limit interval containing
`(t₀, Tf)`, then the embedded probabilities at `t₀` converge weakly: every `[0,1]`-valued
Lipschitz test has converging integrals. No moment assumption is made. -/
theorem ConvergesWithin.tendsto_integral_of_conjugateFlowConvergesWithin
    (h : ConvergesWithin P C J)
    {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : ConjugateFlowConvergesWithin C S hS μ J₀)
    {t₀ Tf : ℝ} (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (ht₀f : t₀ < Tf)
    (hIoo : Ioo t₀ Tf ⊆ I none) (hSpast : (P none).times ∩ Iio Tf ⊆ S none)
    (hA : t₀ ∈ A) (f : C.Space ⟨t₀, hA⟩ →ᵇ ℝ) {K : ℝ≥0} (hfL : LipschitzWith K f)
    (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          |∫ x, f (C.embedding (some n) ⟨t₀, hc.1⟩ x)
              ∂((μ (some n)).probability ⟨t₀, hn⟩).toMeasure -
            ∫ x, f (C.embedding none ⟨t₀, hc.2⟩ x)
              ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure| ≤ ε := by
  classical
  have hJA : J ⊆ C.times none := by
    obtain ⟨n, hn⟩ := h.2.1.exists
    exact fun t ht => (hn ht).2
  -- the limit truncation keeps positive volume after `t₀`
  have hpos : volume ((S none ∩ A) ∩ Ioo t₀ Tf) ≠ 0 := by
    have hsub : Ioo t₀ Tf \ ((I none \ (P none).times) ∪ (I none \ A)) ⊆
        (S none ∩ A) ∩ Ioo t₀ Tf := by
      intro t ⟨ht, hn⟩
      have hI := hIoo ht
      have hP : t ∈ (P none).times := by by_contra hc; exact hn (Or.inl ⟨hI, hc⟩)
      have hA' : t ∈ A := by by_contra hc; exact hn (Or.inr ⟨hI, hc⟩)
      exact ⟨⟨hSpast ⟨hP, ht.2⟩, hA'⟩, ht⟩
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
    rw [measure_sdiff_null (measure_union_null (P none).null_compl h.1), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₀f)
  have hmem : ∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none := by
    obtain ⟨-, -, E, -, hgood, hvol, -⟩ := hμ
    filter_upwards [hgood, hvol.eventually_lt_const (pos_iff_ne_zero.mpr hpos), h.2.1]
      with n hn hvn hJn
    obtain ⟨s, hsG, hsE⟩ := not_subset.mp fun hsub => (measure_mono hsub).not_gt hvn
    have hs' : s ∈ (S (some n) ∩ A) \ E n := by
      rw [hn.2.1]
      exact ⟨hsG.1, hsE⟩
    exact ⟨hdown _ t₀ (C.subset_domain _ (hJn ht₀J).1) s hs'.1.1 hsG.2.1.le, hJn ht₀J⟩
  refine ⟨hmem, fun ε hε => ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop hcon
  set α : ℝ := min ε 1 / 4 with hα_def
  have hα : 0 < α := by positivity
  have hα1 : α ≤ 1 / 4 := by
    rw [hα_def]
    linarith [min_le_right ε 1]
  have hαε : 3 * α < ε := by
    rw [hα_def]
    linarith [min_le_left ε 1]
  -- Theorem 6.15(a) and Lemma 6.3 along the bad subsequence, and a common time-wise time
  obtain ⟨κ₁, hκ₁, N₁, hN₁, htw₁⟩ := hμ.exists_subsequence_ae_strict hns
  obtain ⟨κ₂, hκ₂, E, -, -, -, hEnull, -, -, htw₂⟩ :=
    (h.comp_strictMono (hns.comp hκ₁)).exists_subsequence_timewise
  have hZ : volume ((I none \ (P none).times) ∪ (I none \ A) ∪ N₁ ∪ ⋂ N, E N) = 0 :=
    measure_union_null (measure_union_null (measure_union_null (P none).null_compl h.1) hN₁)
      hEnull
  obtain ⟨T, hTab, hTZ⟩ := exists_mem_Ioo_notMem_of_null ht₀f hZ
  have hTI : T ∈ I none := hIoo hTab
  have hTP : T ∈ (P none).times := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inl ⟨hTI, hn⟩)))
  have hTA : T ∈ A := by
    by_contra hn
    exact hTZ (Or.inl (Or.inl (Or.inr ⟨hTI, hn⟩)))
  have hTS : T ∈ S none := hSpast ⟨hTP, hTab.2⟩
  obtain ⟨hev₁, hW₁⟩ := htw₁ T ⟨⟨hTS, hTA⟩, fun hn => hTZ (Or.inl (Or.inr hn))⟩
  have hconvT := htw₂ T ⟨hTI, fun hn => hTZ (Or.inr hn)⟩
  have hκ₂t := hκ₂.tendsto_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hκ₂t.eventually hev₁).and hconvT.2.1)
  let g' : ℕ → ℕ := fun k => ns (κ₁ (κ₂ (k + N₀)))
  have hshift : Tendsto (fun k => κ₂ (k + N₀)) atTop atTop :=
    hκ₂t.comp (tendsto_add_atTop_nat N₀)
  let C' := C.reindex (Option.map g')
  have hT'' : ∀ o : Option ℕ, T ∈ C'.times o := by
    rintro (_ | k)
    · exact ((hN₀ N₀ le_rfl).2 (Or.inr rfl)).2
    · exact (hN₀ (k + N₀) le_add_self).1.2.1
  have hTS' : ∀ o : Option ℕ, T ∈ S (o.map g') := by
    rintro (_ | k)
    · exact hTS
    · exact (hN₀ (k + N₀) le_add_self).1.1
  -- the normalized restriction of the limit probability at `T` to a large ball
  let m : Measure (((P none).flow.restrict (hS none)).Slice ⟨T, hTS⟩) :=
    ((μ none).probability ⟨T, hTS⟩).toMeasure
  obtain ⟨x₀⟩ := ((μ none).probability ⟨T, hTS⟩).nonempty
  have hball : Tendsto (fun N : ℕ => m (closedBall x₀ N)) atTop (𝓝 1) := by
    have := tendsto_measure_iUnion_atTop (μ := m)
      (fun a b hab => closedBall_subset_closedBall (Nat.cast_le.mpr hab) : Monotone
        (fun N : ℕ => closedBall x₀ (N : ℝ)))
    rwa [iUnion_closedBall_nat, measure_univ] at this
  have h1α : ENNReal.ofReal (1 - α) < 1 :=
    (ENNReal.ofReal_lt_one).mpr (by linarith)
  obtain ⟨R, hR⟩ := (hball.eventually (lt_mem_nhds h1α)).exists
  set B := closedBall x₀ (R : ℝ) with hB_def
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  set a : ℝ := (m B).toReal with ha_def
  have hmB : m B = ENNReal.ofReal a := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have ha1 : a ≤ 1 := by
    rw [ha_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((prob_le_one).trans_eq ENNReal.ofReal_one.symm)
  have haα : 1 - α < a := by
    have := hR
    rw [hmB] at this
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp this
  have ha0 : 0 < a := by linarith
  have hmB0 : m B ≠ 0 := by
    rw [hmB]
    exact (ENNReal.ofReal_pos.mpr ha0).ne'
  have hcondP : IsProbabilityMeasure m[|B] := cond_isProbabilityMeasure hmB0
  let νL : ProbabilityMeasure (((P none).flow.restrict (hS none)).Slice ⟨T, hTS⟩) :=
    ⟨m[|B], hcondP⟩
  have hc : (ENNReal.ofReal a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha0).ne'
  have hleν : νL.toMeasure ≤ (ENNReal.ofReal a)⁻¹ • m := by
    refine Measure.le_iff.mpr fun s hs => ?_
    change (m B)⁻¹ * m.restrict B s ≤ (ENNReal.ofReal a)⁻¹ * m s
    rw [hmB]
    exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
  have hmomν : wassersteinOnePrimal νL (Measure.dirac x₀).toProbabilityMeasure ≠ ∞ := by
    rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
    change ∫⁻ y, edist x₀ y ∂(m[|B]) ≠ ∞
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (R : ℝ)))
      ((lintegral_mono_ae (g := fun _ => ENNReal.ofReal R)
        ((ae_cond_mem hBm).mono fun y hy => ?_)).trans_eq ?_)
    · rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy)
    · rw [lintegral_const, measure_univ, mul_one]
  -- reweighted optimal couplings at `T`
  have hcpl (k : ℕ) := exists_isCoupling_lintegral_edist_eq_of_isometry
    ((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩) ((μ none).probability ⟨T, hTS⟩)
    (C.isometry_embedding (some (g' k)) ⟨T, hT'' (some k)⟩)
    (C.isometry_embedding none ⟨T, hT'' none⟩)
  choose q hq hqc using hcpl
  have hrw (k : ℕ) := (hq k).exists_reweight_snd hleν
  choose q' hq'p hq's hq'c using hrw
  let ν' (k : ℕ) : ProbabilityMeasure
      (((P (some (g' k))).flow.restrict (hS (some (g' k)))).Slice ⟨T, hTS' (some k)⟩) :=
    ⟨(q' k).fst, ⟨by rw [Measure.fst_univ]; exact (hq'p k).measure_univ⟩⟩
  have hν'dom (k : ℕ) : (ν' k).toMeasure ≤ (ENNReal.ofReal a)⁻¹ •
      ((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩).toMeasure := by
    refine Measure.le_iff.mpr fun s hs => ?_
    have h1 := hq'c k ((Prod.fst ⁻¹' s).indicator 1)
      ((measurable_one.indicator (measurable_fst hs)))
    rw [lintegral_indicator_one (measurable_fst hs), lintegral_indicator_one
      (measurable_fst hs)] at h1
    change (q' k).fst s ≤ _
    rw [Measure.fst_apply hs, Measure.smul_apply, smul_eq_mul]
    refine h1.trans_eq ?_
    rw [← Measure.fst_apply hs, (hq k).fst_eq]
  let μ' : ∀ o : Option ℕ,
      ProbabilityMeasure ((P (o.map g')).flow.Slice ⟨T, C'.subset_domain o (hT'' o)⟩) :=
    fun o => match o with
      | none => νL
      | some k => ν' k
  have hμ' : C'.StrictlyConvergesWithin hT'' μ' := by
    have hW : Tendsto (fun k => wassersteinOnePrimal
        (((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩).map
          (C.embedding (some (g' k)) ⟨T, hT'' (some k)⟩))
        (((μ none).probability ⟨T, hTS⟩).map (C.embedding none ⟨T, hT'' none⟩)))
        atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro δ hδ
      filter_upwards [hshift.eventually (hW₁ δ hδ)] with k hk
      exact hk (hTS' (some k)) hTS ⟨hT'' (some k), hT'' none⟩
    have hW' := ENNReal.Tendsto.const_mul hW (Or.inr hc)
    rw [mul_zero] at hW'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW'
      (fun _ => zero_le) fun k => ?_
    have hik : Isometry fun x : ((P (some (g' k))).flow.restrict (hS (some (g' k)))).Slice
        ⟨T, hTS' (some k)⟩ => C.embedding (some (g' k)) ⟨T, hT'' (some k)⟩ x :=
      C.isometry_embedding (some (g' k)) ⟨T, hT'' (some k)⟩
    have hin : Isometry fun x : ((P none).flow.restrict (hS none)).Slice ⟨T, hTS⟩ =>
        C.embedding none ⟨T, hT'' none⟩ x :=
      C.isometry_embedding none ⟨T, hT'' none⟩
    refine (wassersteinOnePrimal_map_le_coupling_cost (ν' k) νL (q := q' k) ⟨rfl, hq's k⟩
      hik hin).trans ?_
    refine (hq'c k _ ?_).trans_eq (by rw [hqc k])
    exact ((hik.continuous.comp continuous_fst).edist
      (hin.continuous.comp continuous_snd)).measurable
  have hlim' : Tendsto (fun k => C'.fDistanceWithin (some k) none (P ((some k).map g')).conjugate
      (P none).conjugate (J ∪ {T})) atTop (𝓝 0) := by
    have := hconvT.2.2.comp (tendsto_add_atTop_nat N₀)
    simp only [MetricFlow.Correspondence.fDistanceWithin_reindex, Option.map_some,
      Option.map_none, Function.comp_def] at this
    exact this.congr fun k =>
      (MetricFlow.Correspondence.fDistanceWithin_reindex (Option.map g')).symm
  have h613 := C'.conjugateFlowConvergesWithin_terminalFlow
    (fun o : Option ℕ => (P (o.map g')).conjugate) hT'' (J := J ∪ {T}) (Or.inr rfl)
    ((P none).fullSupport _) hlim' μ' hμ' (x₀ := x₀) hmomν
  obtain ⟨-, hW₀⟩ := h613.eventually_wassersteinOnePrimal_le
    (⟨Or.inl ht₀J, mem_Iic.mpr hTab.1.le⟩ : t₀ ∈ (J ∪ {T}) ∩ Iic T)
  set δ : ℝ := α / (K + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  have hKδ : (K : ℝ) * δ ≤ α := by
    rw [hδ_def, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨k, hk⟩ := (hW₀ (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)).exists
  refine hbad (κ₁ (κ₂ (k + N₀))) fun hn hcn => ?_
  -- the generated flows at `t₀` and their domination
  have ht₀k : t₀ ∈ (P (some (g' k))).times ∩ Iic T :=
    ⟨C.subset_domain _ hcn.1, mem_Iic.mpr hTab.1.le⟩
  have ht₀n : t₀ ∈ (P none).times ∩ Iic T := ⟨C.subset_domain _ hcn.2, mem_Iic.mpr hTab.1.le⟩
  have hTk : T ∈ (P (some (g' k))).times ∩ Iic T :=
    ⟨C.subset_domain (some (g' k)) (hT'' (some k)), mem_Iic.mpr le_rfl⟩
  have hTn : T ∈ (P none).times ∩ Iic T := ⟨C.subset_domain none (hT'' none), mem_Iic.mpr le_rfl⟩
  have e₁ : (C'.terminalFlow hT'' μ' (some k)).probability ⟨T, hTk⟩ = ν' k :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTk
  have e₂ : (C'.terminalFlow hT'' μ' none).probability ⟨T, hTn⟩ = νL :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTn
  let muTk := conjugateFlowFrom (P (some (g' k))).flow ⟨T, hS _ (hTS' (some k))⟩
    ((μ (some (g' k))).probability ⟨T, hTS' (some k)⟩)
    (inter_subset_left : (P (some (g' k))).times ∩ Iic T ⊆ _) fun _ hs => hs.2
  let muTn := conjugateFlowFrom (P none).flow ⟨T, hS _ hTS⟩ ((μ none).probability ⟨T, hTS⟩)
    (inter_subset_left : (P none).times ∩ Iic T ⊆ _) fun _ hs => hs.2
  have e₃ : muTk.probability ⟨T, hTk⟩ = (μ (some (g' k))).probability ⟨T, hTS' (some k)⟩ :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTk
  have e₄ : muTn.probability ⟨T, hTn⟩ = (μ none).probability ⟨T, hTS⟩ :=
    conjugateFlowFrom_probability_terminal _ _ _ _ _ hTn
  have hdomk : ((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩).toMeasure ≤
      (ENNReal.ofReal a)⁻¹ • ((μ (some (g' k))).probability ⟨t₀, hn⟩).toMeasure := by
    have h₀ := ConjugateHeatFlow.le_smul_of_le _ (C'.terminalFlow hT'' μ' (some k)) muTk
      ⟨t₀, ht₀k⟩ ⟨T, hTk⟩ hTab.1.le (A := (ENNReal.ofReal a)⁻¹) (by
        rw [e₁, e₃]
        exact hν'dom k)
    have e₅ : muTk.probability ⟨t₀, ht₀k⟩ = (μ (some (g' k))).probability ⟨t₀, hn⟩ :=
      conjugateFlowFrom_probability_eq _ _ _ (hTS' (some k)) _ _ hn ht₀k
    rwa [e₅] at h₀
  have hdomn : ((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩).toMeasure ≤
      (ENNReal.ofReal a)⁻¹ • ((μ none).probability ⟨t₀, ht₀S⟩).toMeasure := by
    have h₀ := ConjugateHeatFlow.le_smul_of_le _ (C'.terminalFlow hT'' μ' none) muTn
      ⟨t₀, ht₀n⟩ ⟨T, hTn⟩ hTab.1.le (A := (ENNReal.ofReal a)⁻¹) (by
        rw [e₂, e₄]
        exact hleν)
    have e₅ : muTn.probability ⟨t₀, ht₀n⟩ = (μ none).probability ⟨t₀, ht₀S⟩ :=
      conjugateFlowFrom_probability_eq _ _ _ hTS _ _ ht₀S ht₀n
    rwa [e₅] at h₀
  -- the squeeze
  have hfm (o : Option ℕ) (ho : t₀ ∈ C.times o) :
      Measurable fun x => f (C.embedding o ⟨t₀, ho⟩ x) :=
    (f.continuous.comp (C.isometry_embedding o _).continuous).measurable
  have hsqk := abs_integral_sub_mul_integral_le_of_le_smul
    ((μ (some (g' k))).probability ⟨t₀, hn⟩)
    ((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩) ha0 ha1 hdomk
    (hfm _ hcn.1) fun x => hf01 _
  have hsqn := abs_integral_sub_mul_integral_le_of_le_smul ((μ none).probability ⟨t₀, ht₀S⟩)
    ((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩) ha0 ha1 hdomn (hfm _ hcn.2)
    fun x => hf01 _
  have hWk := hk ht₀k ht₀n ⟨hcn.1, hcn.2⟩
  have hφk : Measurable fun x : ((P (some (g' k))).flow.restrict
      (inter_subset_left : (P (some (g' k))).times ∩ Iic T ⊆ _)).Slice ⟨t₀, ht₀k⟩ =>
      C.embedding (some (g' k)) ⟨t₀, hcn.1⟩ x :=
    (C.isometry_embedding (some (g' k)) ⟨t₀, hcn.1⟩).continuous.measurable
  have hφn : Measurable fun x : ((P none).flow.restrict
      (inter_subset_left : (P none).times ∩ Iic T ⊆ _)).Slice ⟨t₀, ht₀n⟩ =>
      C.embedding none ⟨t₀, hcn.2⟩ x :=
    (C.isometry_embedding none ⟨t₀, hcn.2⟩).continuous.measurable
  have hG := (abs_integral_comp_sub_le_mul_wassersteinOnePrimal
    ((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩)
    ((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩) hφk hφn f hfL).trans
    (mul_le_mul' le_rfl hWk)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hG
  set Fk := ∫ x, f (C.embedding (some (g' k)) ⟨t₀, hcn.1⟩ x)
    ∂((μ (some (g' k))).probability ⟨t₀, hn⟩).toMeasure
  set Fn := ∫ x, f (C.embedding none ⟨t₀, hcn.2⟩ x) ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure
  set Gk := ∫ x, f (C.embedding (some (g' k)) ⟨t₀, hcn.1⟩ x)
    ∂((C'.terminalFlow hT'' μ' (some k)).probability ⟨t₀, ht₀k⟩).toMeasure
  set Gn := ∫ x, f (C.embedding none ⟨t₀, hcn.2⟩ x)
    ∂((C'.terminalFlow hT'' μ' none).probability ⟨t₀, ht₀n⟩).toMeasure
  have hGb : |Gk - Gn| ≤ α := hG.trans hKδ
  have haG : |a * Gk - a * Gn| ≤ α := by
    rw [← mul_sub, abs_mul, abs_of_pos ha0]
    nlinarith [abs_nonneg (Gk - Gn)]
  have hk' : |Fk - a * Gk| ≤ 1 - a := hsqk
  have hn' : |Fn - a * Gn| ≤ 1 - a := hsqn
  rw [abs_le] at hk' hn' haG ⊢
  constructor <;> linarith [hk'.1, hk'.2, hn'.1, hn'.2, haG.1, haG.2]
end Bamler.MetricFlowPair
