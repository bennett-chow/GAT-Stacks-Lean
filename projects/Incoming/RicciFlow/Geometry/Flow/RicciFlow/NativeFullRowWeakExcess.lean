/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateRowExcess
import RicciFlow.Analysis.MeasureTheory.TranslatedDiagonalQuotient
import RicciFlow.Analysis.Parabolic.TimeSobolev.RawTestSecantIdentity
import RicciFlow.Analysis.Sobolev.ScalarL2MassVariation
import RicciFlow.Geometry.Metric.Family.CompactSlabGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Weak excess identity against the actual full conjugate row -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private lemma scalar_mass_h1 (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    scalarL2MetricFamilyMass q g hb t (scalarH1ToL2 q a) (scalarH1ToL2 q b) =
      scalarMetricFamilyMass q g hb t a b := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t _ _).2]
  change _ = ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b)⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2] with x ha hb
  simp only [Real.inner_apply, ha, hb]


omit [I.Boundaryless] in
private lemma volume_ac (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M q :=
  Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q h
    (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))

private lemma mass_pair (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    Integrable (fun x => scalarH1ToL2 q a x * scalarH1ToL2 q b x)
      (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyMass q g hb t a b =
      ∫ x, scalarH1ToL2 q a x * scalarH1ToL2 q b x
        ∂riemannianVolumeMeasure I M (g t) := by
  rw [← scalar_mass_h1 q g hb t a b]
  exact scalarL2MetricFamilyMass_pair q g hb t _ _

private lemma excess_secant (a k d : ℝ) (hd : 0 ≤ d) :
    2 * (a * d - a * max (a - k) 0 - (k * d - k * max (a - k) 0)) ≤
      d * d - max (a - k) 0 * max (a - k) 0 := by
  by_cases ha : 0 ≤ a - k
  · rw [max_eq_left ha]
    nlinarith [sq_nonneg (d - (a - k))]
  · rw [max_eq_right (le_of_not_ge ha)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hd, sq_nonneg d]

private lemma native_barrier_secant (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (κ : M → ℝ) (r : TensorH1Compl q 0 0 →L[ℝ] ℝ)
    (hr : ∀ v : TensorH1Compl q 0 0,
      Integrable (fun x => κ x * scalarH1ToL2 q v x) (riemannianVolumeMeasure I M (g t)) ∧
      r v = ∫ x, κ x * scalarH1ToL2 q v x ∂riemannianVolumeMeasure I M (g t))
    (a b d : TensorH1Compl q 0 0)
    (hbs : scalarH1ToL2 q b =ᵐ[riemannianVolumeMeasure I M q]
      (fun x => max (scalarH1ToL2 q a x - κ x) 0))
    (hds : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q d x) :
    2 * (scalarMetricFamilyMass q g hb t a (d - b) - r (d - b)) ≤
      scalarMetricFamilyMass q g hb t d d - scalarMetricFamilyMass q g hb t b b := by
  have hac := volume_ac q (g t) (hb t t.property)
  have hpoint := (hac.ae_eq hbs).and (hac.ae_le hds)
  have hi := integral_mono_ae
    ((((mass_pair q g hb t a d).1.sub (mass_pair q g hb t a b).1).sub
      ((hr d).1.sub (hr b).1)).const_mul 2)
    ((mass_pair q g hb t d d).1.sub (mass_pair q g hb t b b).1) ?_
  · simp only [Pi.sub_apply] at hi
    have hsplit := integral_sub
      ((mass_pair q g hb t a d).1.sub (mass_pair q g hb t a b).1)
      ((hr d).1.sub (hr b).1)
    simp only [Pi.sub_apply] at hsplit
    rw [integral_const_mul, hsplit,
      integral_sub (mass_pair q g hb t a d).1 (mass_pair q g hb t a b).1,
      integral_sub (hr d).1 (hr b).1,
      integral_sub (mass_pair q g hb t d d).1 (mass_pair q g hb t b b).1,
      ← (mass_pair q g hb t a d).2, ← (mass_pair q g hb t a b).2,
      ← (hr d).2, ← (hr b).2, ← (mass_pair q g hb t d d).2,
      ← (mass_pair q g hb t b b).2] at hi
    simpa only [map_sub] using hi
  · filter_upwards [hpoint] with x hx
    simp only [Pi.sub_apply, hx.1]
    exact excess_secant _ _ _ hx.2

private theorem diagonal_mass_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T A : ℝ} (hT : 0 < T) (hA : 1 ≤ A)
    (J R : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hRc : Continuous (fun p : Icc (0 : ℝ) T × (X × X) => R p.1 p.2.1 p.2.2))
    (hB : ∀ t x y, |J t x y| ≤ A * ‖x‖ * ‖y‖ ∧
      |R t x y| ≤ A * ‖x‖ * ‖y‖ ∧ R t x y = R t y x)
    (hLip : ∀ s t, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)|)
    (hFTC : ∀ x y s t, J t x y - J s x y =
      ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) x y) :
    let pt := projIcc 0 T hT.le
    ∀ (η : ℝ → ℝ), Continuous η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
    ∀ u : ℝ → X, MemLp u 2 volume →
      (∀ᶠ h : ℝ in 𝓝[≠] 0,
        Integrable (fun t => η t * ((J (pt (t + h)) - J (pt t))
          (u (t + h)) (u (t + h)) / h)) volume) ∧
      Tendsto (fun h : ℝ => ∫ t,
        ‖η t * ((J (pt (t + h)) - J (pt t)) (u (t + h)) (u (t + h)) / h -
          R (pt t) (u t) (u t))‖) (𝓝[≠] 0) (𝓝 0) := by
  intro pt
  have hJc : Continuous J := by
    have hl : LipschitzWith ⟨A, zero_le_one.trans hA⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hpt : Continuous pt := continuous_projIcc (h := hT.le)
  have hc : Continuous (fun p : ℝ × (X × X) => J (pt p.1) p.2.1 p.2.2) :=
    ((hJc.comp (hpt.comp continuous_fst)).clm_apply continuous_snd.fst).clm_apply
      continuous_snd.snd
  have hrc : Continuous (fun p : ℝ × (X × X) => R (pt p.1) p.2.1 p.2.2) :=
    hRc.comp ((hpt.comp continuous_fst).prodMk continuous_snd)
  let : MeasurableSpace (ℝ × (X × X)) := borel _
  let : BorelSpace (ℝ × (X × X)) := ⟨rfl⟩
  intro η hη hηc hηs u hu
  apply localized_translated_diagonal_quotient (fun t => J (pt t)) (fun t => R (pt t))
    hc.measurable hrc.measurable (zero_le_one.trans hA) (zero_le_one.trans hA)
    (fun t x y => (hB (pt t) x y).2.1) _ _ η hη hηc hηs u hu
  · intro s hs t ht x y
    rw [show pt t = ⟨t, ht⟩ from projIcc_of_mem hT.le ht,
      show pt s = ⟨s, hs⟩ from projIcc_of_mem hT.le hs]
    calc
      _ ≤ ‖J ⟨t, ht⟩ - J ⟨s, hs⟩‖ * ‖x‖ * ‖y‖ :=
        (J ⟨t, ht⟩ - J ⟨s, hs⟩).le_opNorm₂ x y
      _ ≤ _ := by gcongr; exact hLip ⟨s, hs⟩ ⟨t, ht⟩
  · intro a ha b hb' x y
    have hh : J ⟨b, hb'⟩ x y - J ⟨a, ha⟩ x y =
        ∫ r in a..b, R (pt r) x y := hFTC x y ⟨a, ha⟩ ⟨b, hb'⟩
    simpa only [pt, projIcc_of_mem hT.le ha, projIcc_of_mem hT.le hb'] using hh


private lemma compact_weight_bound {η : ℝ → ℝ} (hc : Continuous η)
    (hs : HasCompactSupport η) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖η t‖ ≤ B := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport η
  · exact (hB t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

private lemma support_shift_mem {η : ℝ → ℝ} (hs : HasCompactSupport η)
    {lo hi : ℝ} (hsub : tsupport η ⊆ Ioo lo hi) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ t ∈ tsupport η, t + h ∈ Icc lo hi := by
  apply hs.eventually_forall_of_forall_eventually
  intro t ht
  have hp := hsub ht
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), t), p.2 + p.1 ∈ Ioo lo hi :=
    (continuous_snd.add continuous_fst).continuousAt.eventually
      (by simpa only [Pi.add_apply, add_zero] using isOpen_Ioo.eventually_mem hp)
  exact hh.mono (fun _ h => ⟨h.1.le, h.2.le⟩)

private lemma quadratic_energy_integrable {X K : Type*}
    [NormedAddCommGroup X] [PseudoMetricSpace K] (G : K × X → ℝ) (hG : Continuous G)
    {B : ℝ} (hb : ∀ t x, |G (t, x)| ≤ B * ‖x‖ ^ 2)
    (τ : ℝ → K) (hτ : Continuous τ) (u : ℝ → X) (hu : MemLp u 2 volume) :
    Integrable (fun t => G (τ t, u t)) volume := by
  have hm := hG.comp_aestronglyMeasurable (hτ.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hi : Integrable (fun t => B * ‖u t‖ ^ 2) volume := by
    simpa only [pow_two, Pi.mul_apply] using (hu.norm.integrable_mul hu.norm).const_mul B
  apply hi.mono' hm
  filter_upwards with t
  simpa only [Real.norm_eq_abs] using hb (τ t) (u t)

private lemma integral_tendsto_of_norm_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {l : Filter ℝ}
    (U : ℝ → Ω → ℝ) (f : Ω → ℝ) (hf : Integrable f μ)
    (hUi : ∀ᶠ h in l, Integrable (U h) μ)
    (hUl : Tendsto (fun h => ∫ x, ‖U h x - f x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun h => ∫ x, U h x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hUi, hUl.eventually (gt_mem_nhds hε)] with h hi hh
  calc
    dist (∫ x, U h x ∂μ) (∫ x, f x ∂μ) = ‖∫ x, U h x - f x ∂μ‖ := by
      rw [Real.dist_eq, integral_sub hi hf, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖U h x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ < ε := hh

private lemma chain_with_diagonal_correction
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T A : ℝ} (hT : 0 < T) (hA : 1 ≤ A) (j : X →L[ℝ] L)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hRc : Continuous (fun p : Icc (0 : ℝ) T × (L × L) => R p.1 p.2.1 p.2.2))
    (hB : ∀ t x y, |J t x y| ≤ A * ‖x‖ * ‖y‖ ∧
      |R t x y| ≤ A * ‖x‖ * ‖y‖ ∧ R t x y = R t y x)
    (hLip : ∀ s t, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)|)
    (hFTC : ∀ x y s t, J t x y - J s x y =
      ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) x y)
    (z : timeH1 (X →L[ℝ] ℝ) T) (W : ℝ → X) (hW : MemLp W 2 volume)
    (hcross : (fun t => z.toFun t (W t)) =ᵐ[timeMeasure T]
      fun t => J (projIcc 0 T hT.le t) (j (W t)) (j (W t)))
    (hsec : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc 0 T → ∀ t ∈ Icc 0 T,
      2 * z.toFun s (W t - W s) ≤
        J (projIcc 0 T hT.le s) (j (W t)) (j (W t)) -
          J (projIcc 0 T hT.le s) (j (W s)) (j (W s)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo 0 T) (hηn : ∀ t, 0 ≤ η t) :
    let pt := projIcc 0 T hT.le
    let e := fun t => J (pt t) (j (W t)) (j (W t))
    let f := fun t => R (pt t) (j (W t)) (j (W t))
    Integrable (fun t => deriv η t * e t) (timeMeasure T) ∧
    Integrable (fun t => η t * z.deriv t (W t)) (timeMeasure T) ∧
    Integrable (fun t => η t * f t) (timeMeasure T) ∧
    (∫ t, deriv η t * e t ∂timeMeasure T) +
      2 * (∫ t, η t * z.deriv t (W t) ∂timeMeasure T) -
        (∫ t, η t * f t ∂timeMeasure T) = 0 := by
  intro pt e f
  have hJc : Continuous J := by
    have hl : LipschitzWith ⟨A, zero_le_one.trans hA⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hpt : Continuous pt := continuous_projIcc (h := hT.le)
  have hJd : Continuous (fun p : Icc (0 : ℝ) T × L => J p.1 p.2 p.2) :=
    ((hJc.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hRd : Continuous (fun p : Icc (0 : ℝ) T × L => R p.1 p.2 p.2) :=
    hRc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
  have hjW : MemLp (fun t => j (W t)) 2 volume := j.comp_memLp' hW
  have he : Integrable e volume := quadratic_energy_integrable _ hJd
    (fun t x => by simpa only [pow_two, mul_assoc] using (hB t x x).1) pt hpt _ hjW
  have hf : Integrable f volume := quadratic_energy_integrable _ hRd
    (fun t x => by simpa only [pow_two, mul_assoc] using (hB t x x).2.1) pt hpt _ hjW
  obtain ⟨B, _hB0, hBd⟩ := compact_weight_bound hη.continuous hηc
  have hfi : Integrable (fun t => η t * f t) volume :=
    hf.bdd_mul hη.continuous.aestronglyMeasurable (ae_of_all _ hBd)
  let Q := fun h t =>
    (J (pt (t + h)) - J (pt t)) (j (W (t + h))) (j (W (t + h))) / h
  obtain ⟨hQi, hQl⟩ := diagonal_mass_limit hT hA J R hRc hB hLip hFTC
    η hη.continuous hηc hηs (fun t => j (W t)) hjW
  have hlim : Tendsto (fun h => ∫ t, η t * Q h t) (𝓝[≠] 0)
      (𝓝 (∫ t, η t * f t)) := by
    apply integral_tendsto_of_norm_error volume (fun h t => η t * Q h t)
      (fun t => η t * f t) hfi hQi
    simpa only [Q, f, mul_sub] using hQl
  let C := fun h t => -Q h t
  have hCi : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * C h t) volume := by
    filter_upwards [hQi] with h hh
    have hh' : Integrable (fun t => η t * Q h t) volume := hh
    exact hh'.neg.congr (ae_of_all _ fun t => by dsimp only [C, Pi.neg_apply]; ring)
  have hCl : Tendsto (fun h => ∫ t, η t * C h t) (𝓝[≠] 0)
      (𝓝 (-(∫ t, η t * f t))) := by
    simpa only [C, mul_neg, integral_neg] using hlim.neg
  have hs : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * z.toFun t ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t) ≤ e (t + h) - e t + h * C h t := by
    filter_upwards [(support_shift_mem hηc hηs).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hh hne
    filter_upwards [hsec] with t ht
    intro htη
    have htK := Ioo_subset_Icc_self (hηs htη)
    rw [indicator_of_mem (hh t htη), indicator_of_mem htK]
    have hineq := ht htK (t + h) (hh t htη)
    have hCeq : e (t + h) - e t + h * C h t =
        J (pt t) (j (W (t + h))) (j (W (t + h))) - J (pt t) (j (W t)) (j (W t)) := by
      dsimp only [e, C, Q]
      simp only [sub_apply]
      have hne' : h ≠ 0 := hne
      field_simp
      ring
    rw [hCeq]
    exact hineq
  obtain ⟨hEi, hZi, hid⟩ := z.chain_identity_of_raw_secant hT W hW e he hcross
    η hη hηc hηs hηn C (-(∫ t, η t * f t)) hCi hCl hs
  have hcut : (∫ t, η t * f t ∂timeMeasure T) = ∫ t, η t * f t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht (Ioo_subset_Icc_self (hηs h))), zero_mul]
  exact ⟨hEi, hZi, hfi.restrict, by simpa only [sub_eq_add_neg, hcut] using hid⟩

private lemma native_weak_excess_of_data (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T C A : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc 0 T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (κ : ℝ → M → ℝ) (r : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
    (F : Icc 0 T × TensorH1Compl q 0 0 → TensorH1Compl q 0 0)
    (hr : ∀ t ∈ Icc 0 T, ∀ v : TensorH1Compl q 0 0,
      Integrable (fun x => κ t x * scalarH1ToL2 q v x) (riemannianVolumeMeasure I M (g t)) ∧
      r.toFun t v = ∫ x, κ t x * scalarH1ToL2 q v x ∂riemannianVolumeMeasure I M (g t))
    (hF : ∀ (t : Icc 0 T) (a : TensorH1Compl q 0 0),
      scalarH1ToL2 q (F (t, a)) =ᵐ[riemannianVolumeMeasure I M q]
        (fun x => max (scalarH1ToL2 q a x - κ t x) 0))
    (htime : ∀ V : timeL2 (TensorH1Compl q 0 0) T,
      MemLp (fun t => F (projIcc 0 T hT.le t, V t)) 2 (timeMeasure T))
    (hcross : ∀ (t : Icc 0 T) (a : TensorH1Compl q 0 0),
      scalarMetricFamilyMass q g hb t a (F (t, a)) - r.toFun t (F (t, a)) =
        scalarMetricFamilyMass q g hb t (F (t, a)) (F (t, a)))
    (hflux : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc 0 T, ∀ a : TensorH1Compl q 0 0,
      -scalarMetricFamilyEnergy q g hb ⟨t, ht⟩ a (F (⟨t, ht⟩, a)) -
        r.deriv t (F (⟨t, ht⟩, a)) =
          -scalarMetricFamilyEnergy q g hb ⟨t, ht⟩ (F (⟨t, ht⟩, a)) (F (⟨t, ht⟩, a)))
    (R : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] ℝ)
    (hR : ∀ t f b, R t f b = ∫ x,
      metricScalarAt (g t) x * (f x * b x) ∂riemannianVolumeMeasure I M (g t))
    (hRc : Continuous (fun p : Icc 0 T × (Lp ℝ 2 (riemannianVolumeMeasure I M q) ×
      Lp ℝ 2 (riemannianVolumeMeasure I M q)) => R p.1 p.2.1 p.2.2))
    (hFTC : ∀ x y s t,
      scalarL2MetricFamilyMass q g hb t x y - scalarL2MetricFamilyMass q g hb s x y =
        ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) x y)
    (hA : 1 ≤ A)
    (hAB : ∀ t x y, |scalarL2MetricFamilyMass q g hb t x y| ≤ A * ‖x‖ * ‖y‖ ∧
      |R t x y| ≤ A * ‖x‖ * ‖y‖ ∧ R t x y = R t y x)
    (hLip : ∀ s t, ‖scalarL2MetricFamilyMass q g hb t - scalarL2MetricFamilyMass q g hb s‖ ≤
      A * |(t : ℝ) - (s : ℝ)|) :
    let pt := projIcc 0 T hT.le
      ∀ V : timeL2 (TensorH1Compl q 0 0) T,
        MemLp (fun t => F (pt t, V t)) 2 (timeMeasure T) ∧
        ∀ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
          (p.toFun =ᵐ[timeMeasure T] fun t => scalarMetricFamilyMass q g hb (pt t) (V t)) →
          (p.deriv =ᵐ[timeMeasure T] fun t => -scalarMetricFamilyEnergy q g hb (pt t) (V t)) →
          let W := fun t => F (pt t, V t)
          let e := fun t => scalarMetricFamilyMass q g hb (pt t) (W t) (W t)
          let d := fun t => scalarMetricFamilyEnergy q g hb (pt t) (W t) (W t)
          let R := fun t => ∫ x : M,
            metricScalarAt (g (pt t)) x * (scalarH1ToL2 q (W t) x * scalarH1ToL2 q (W t) x)
              ∂riemannianVolumeMeasure I M (g (pt t))
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
            tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
            Integrable (fun t => deriv η t * e t) (timeMeasure T) ∧
            Integrable (fun t => η t * d t) (timeMeasure T) ∧
            Integrable (fun t => η t * R t) (timeMeasure T) ∧
            (∫ t, deriv η t * e t ∂timeMeasure T) =
              2 * (∫ t, η t * d t ∂timeMeasure T) +
                (∫ t, η t * R t ∂timeMeasure T) := by
  intro pt
  let J := scalarL2MetricFamilyMass q g hb
  have hH1 (t : Icc 0 T) (a b : TensorH1Compl q 0 0) :
      J t (scalarH1ToL2 q a) (scalarH1ToL2 q b) = scalarMetricFamilyMass q g hb t a b :=
    scalar_mass_h1 q g hb t a b
  intro V
  have hW : MemLp (fun t => F (pt t, V t)) 2 (timeMeasure T) :=
    htime V
  refine ⟨hW, ?_⟩
  intro p hp hpd W e d Ractual η hη hηc hηs hηn
  let Z := p + (-1 : ℝ) • r
  let W₀ := (Icc (0 : ℝ) T).indicator W
  have hW₀ : MemLp W₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hW
  have ht_mem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : pt t = ⟨t, ht⟩ := projIcc_of_mem hT.le ht
  have hZ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Z.toFun t = p.toFun t - r.toFun t := by
    dsimp only [Z]
    rw [timeH1.toFun_add _ _ ht, timeH1.toFun_smul _ _ ht]
    simp only [neg_one_smul, sub_eq_add_neg]
  have hcrossZ : (fun t => Z.toFun t (W₀ t)) =ᵐ[timeMeasure T]
      fun t => J (pt t) (scalarH1ToL2 q (W₀ t)) (scalarH1ToL2 q (W₀ t)) := by
    filter_upwards [hp, ht_mem] with t hpt' ht
    rw [hZ t ht, hpt', show W₀ t = W t from indicator_of_mem ht W]
    change scalarMetricFamilyMass q g hb (pt t) (V t) (W t) - r.toFun t (W t) = _
    rw [hH1]
    have hh := hcross (pt t) (V t)
    simpa only [W, hpt t ht] using hh
  have hsec : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc 0 T → ∀ t ∈ Icc 0 T,
      2 * Z.toFun s (W₀ t - W₀ s) ≤
        J (pt s) (scalarH1ToL2 q (W₀ t)) (scalarH1ToL2 q (W₀ t)) -
          J (pt s) (scalarH1ToL2 q (W₀ s)) (scalarH1ToL2 q (W₀ s)) := by
    have hp' := (ae_restrict_iff' measurableSet_Icc).mp hp
    filter_upwards [hp'] with s hs
    intro hsK t htK
    rw [hZ s hsK, hs hsK, show W₀ t = W t from indicator_of_mem htK W,
      show W₀ s = W s from indicator_of_mem hsK W, hH1, hH1]
    have hdpos : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q (W t) x := by
      filter_upwards [hF (pt t) (V t)] with x hx
      rw [hx]
      exact le_max_right _ _
    have hrow : ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x : M => κ (pt s) x * scalarH1ToL2 q v x)
          (riemannianVolumeMeasure I M (g (pt s))) ∧
        r.toFun s v = ∫ x : M, κ (pt s) x * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I M (g (pt s)) := by
      simpa only [hpt s hsK] using hr s hsK
    exact native_barrier_secant q g hb (pt s) (κ (pt s)) (r.toFun s) hrow
      (V s) (W s) (W t) (hF (pt s) (V s)) hdpos
  obtain ⟨hEi, hZi, hRi, hid⟩ := chain_with_diagonal_correction hT hA (scalarH1ToL2 q)
    J R hRc hAB hLip hFTC Z W₀ hW₀ hcrossZ hsec η hη hηc hηs hηn
  have hEeq : (fun t => J (pt t) (scalarH1ToL2 q (W₀ t)) (scalarH1ToL2 q (W₀ t)))
      =ᵐ[timeMeasure T] e := by
    filter_upwards [ht_mem] with t ht
    rw [show W₀ t = W t from indicator_of_mem ht W, hH1]
  have hReq : (fun t => R (pt t) (scalarH1ToL2 q (W₀ t)) (scalarH1ToL2 q (W₀ t)))
      =ᵐ[timeMeasure T] Ractual := by
    filter_upwards [ht_mem] with t ht
    rw [show W₀ t = W t from indicator_of_mem ht W, hR]
  have hZd : Z.deriv = p.deriv + (-1 : ℝ) • r.deriv := rfl
  have hZeq : (fun t => Z.deriv t (W₀ t)) =ᵐ[timeMeasure T] fun t => -d t := by
    have hza := Lp.coeFn_add p.deriv ((-1 : ℝ) • r.deriv)
    have hzr := Lp.coeFn_smul (-1 : ℝ) r.deriv
    filter_upwards [hza, hzr, hpd, hflux, ht_mem] with t hzt hrt hpt' hft ht
    rw [hZd, hzt]
    simp only [Pi.add_apply]
    rw [hrt, hpt', show W₀ t = W t from indicator_of_mem ht W]
    change -scalarMetricFamilyEnergy q g hb (pt t) (V t) (W t) +
      (-1) * r.deriv t (W t) = -d t
    have hh := hft ht (V t)
    simpa only [W, d, hpt t ht, neg_one_mul, sub_eq_add_neg] using hh
  have hηE : (fun t => deriv η t * J (pt t)
      (scalarH1ToL2 q (W₀ t)) (scalarH1ToL2 q (W₀ t))) =ᵐ[timeMeasure T]
      fun t => deriv η t * e t := by
    filter_upwards [hEeq] with t ht
    rw [ht]
  have hηR : (fun t => η t * R (pt t)
      (scalarH1ToL2 q (W₀ t)) (scalarH1ToL2 q (W₀ t))) =ᵐ[timeMeasure T]
      fun t => η t * Ractual t := by
    filter_upwards [hReq] with t ht
    rw [ht]
  have hηZ : (fun t => η t * Z.deriv t (W₀ t)) =ᵐ[timeMeasure T]
      fun t => -(η t * d t) := by
    filter_upwards [hZeq] with t ht
    rw [ht, mul_neg]
  have hDi : Integrable (fun t => η t * d t) (timeMeasure T) := by
    exact (hZi.congr hηZ).neg.congr (ae_of_all _ fun t => by
      dsimp only [Pi.neg_apply]
      ring)
  refine ⟨hEi.congr hηE, hDi, hRi.congr hηR, ?_⟩
  rw [integral_congr_ae hηE, integral_congr_ae hηR, integral_congr_ae hηZ,
    integral_neg] at hid
  linarith only [hid]


theorem exists_native_open_full_row_weak_excess {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let κ : ℝ → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M), (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∃ (C : ℝ) (hb : ∀ t ∈ Icc 0 T,
      MetricUniformEquivalentOn (univ : Set U) q (g t) C),
    ∃ F : Icc 0 T × TensorH1Compl q 0 0 → TensorH1Compl q 0 0,
      (∀ (t : Icc 0 T) (a : TensorH1Compl q 0 0),
        scalarH1ToL2 q (F (t, a)) =ᵐ[riemannianVolumeMeasure I U q]
          (fun x => max (scalarH1ToL2 q a x - κ t x) 0)) ∧
      ∀ V : timeL2 (TensorH1Compl q 0 0) T,
        MemLp (fun t => F (pt t, V t)) 2 (timeMeasure T) ∧
        ∀ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
          (p.toFun =ᵐ[timeMeasure T] fun t => scalarMetricFamilyMass q g hb (pt t) (V t)) →
          (p.deriv =ᵐ[timeMeasure T] fun t => -scalarMetricFamilyEnergy q g hb (pt t) (V t)) →
          let W := fun t => F (pt t, V t)
          let e := fun t => scalarMetricFamilyMass q g hb (pt t) (W t) (W t)
          let d := fun t => scalarMetricFamilyEnergy q g hb (pt t) (W t) (W t)
          let R := fun t => ∫ x : U,
            metricScalarAt (g (pt t)) x * (scalarH1ToL2 q (W t) x * scalarH1ToL2 q (W t) x)
              ∂riemannianVolumeMeasure I U (g (pt t))
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
            tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
            Integrable (fun t => deriv η t * e t) (timeMeasure T) ∧
            Integrable (fun t => η t * d t) (timeMeasure T) ∧
            Integrable (fun t => η t * R t) (timeMeasure T) ∧
            (∫ t, deriv η t * e t ∂timeMeasure T) =
              2 * (∫ t, η t * d t ∂timeMeasure T) +
                (∫ t, η t * R t ∂timeMeasure T) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q g κ pt
  obtain ⟨C, hb, r, hr, _hrd, _hr0, _B, _hB, F, _hFm, _hFc, hF, htime, hcross, hflux⟩ :=
    exists_native_open_conjugate_row_excess S hS k hk hpos hheat hK U hUK hT hreg
  let JT := (fun t : ℝ => c - t) '' Icc (0 : ℝ) T
  have hJT : IsCompact JT := isCompact_Icc.image (continuous_const.sub continuous_id)
  have hJD : JT ⊆ D.regular := by
    rintro s ⟨t, ht, rfl⟩
    exact hreg t ht
  obtain ⟨KS, hKS, hcurv⟩ := hS.smoothMetric.exists_uniform_open_metric_curvature_bounds
    hJT hJD hK (S.family.metric c)
  have hSc : ∀ t ∈ Icc 0 T, ∀ x : U, |metricScalarAt (g t) x| ≤ KS :=
    fun t ht x => (hcurv U hUK (c - t) ⟨t, ht, rfl⟩ x).2.2
  obtain ⟨R, hR, _hH1, hRc, hFTC, _hd, A, hA, hAB, hLip⟩ :=
    reversed_scalarL2_mass_variation (solutionOnRestrictOpen S U)
      (isSolutionOn_restrictOpen S hS U) hT (zero_le_one.trans hKS) hreg hb hSc
  refine ⟨C, hb, F, fun t a => (hF t a).1, ?_⟩
  exact native_weak_excess_of_data q g hT hb (fun t x => κ t x) r F hr
    (fun t a => (hF t a).1)
    (fun V => htime (timeMeasure T) pt continuous_projIcc.measurable V (Lp.memLp V))
    hcross hflux R (fun t f b => (hR t f b).2) hRc hFTC hA hAB hLip

end DifferentialGeometry.PDE.RicciFlow
