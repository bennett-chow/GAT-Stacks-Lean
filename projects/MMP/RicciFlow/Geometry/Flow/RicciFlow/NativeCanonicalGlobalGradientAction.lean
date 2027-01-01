/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.NonnegativeExhaustionBudget
import DifferentialGeometry.Topology.Manifold.CompactCutoff
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalSpacetimeAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalGlobalGradientDensity
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientH1
import RicciFlow.Analysis.Integration.ObservedDensityGluing

/-! # Sharp global moving-volume action of the canonical gradient -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

set_option maxHeartbeats 600000 in
-- The dependent original-density action contract exhausted the default 200000 limit.
/-- The actual global gradient density has integrable sharp action with the same mass. -/
def nativeCanonicalGlobalGradientActionContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht)
    (hG : nativeCanonicalGlobalGradientDensityContract S k hT ht.choose.choose) : Prop :=
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ Z : Test,
    let G := (hG Z).choose
    let en := fun r => ∫ x : M, k (pr r) x * G (r, x) ^ 2
      ∂riemannianVolumeMeasure I M (S.family.metric (pr r))
    let mass := fun t : Icc (0 : ℝ) T => ‖(hW Z t).choose‖ ^ 2
    Integrable (fun p : ℝ × M =>
      riemannianVolumeDensity q (S.family.metric (pr p.1)) p.2 *
        (k (pr p.1) p.2 * G p ^ 2))
      ((timeMeasure T).prod (riemannianVolumeMeasure I M q)) ∧
    (∀ᵐ r ∂timeMeasure T, Integrable (fun x => k (pr r) x * G (r, x) ^ 2)
      (riemannianVolumeMeasure I M (S.family.metric (pr r)))) ∧
    Integrable en (timeMeasure T) ∧
    ∀ t : Icc (0 : ℝ) T,
      0 ≤ mass t ∧ 0 ≤ (∫ r in (0 : ℝ)..(t : ℝ), en r) ∧
      mass t + 2 * (∫ r in (0 : ℝ)..(t : ℝ), en r) ≤
        ∫ x, k c x * q.inner x (Z.val x) (Z.val x)
          ∂riemannianVolumeMeasure I M q

open private rawExtension_not_mem from RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
open private volume_ac spacetime_slice from RicciFlow.Analysis.Integration.L2.ScalarOpenSpacetime
open private window_integral from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientSourceBudget

private lemma observed_energy_integrable (q h : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (θ k d : M → ℝ) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ (f : U → ℝ),
      ((fun x => θ x * d x) =ᵐ[riemannianVolumeMeasure I M q]
        fun x => θ x * (Subtype.val : U → M).extend f 0 x) →
      Integrable (fun x : U => θ x * k x * f x ^ 2)
        (riemannianVolumeMeasure I U (h.restrictOpen U)) →
      Integrable (fun x => θ x * k x * d x ^ 2) (riemannianVolumeMeasure I M h) ∧
      (∫ x, θ x * k x * d x ^ 2 ∂riemannianVolumeMeasure I M h) =
        ∫ x : U, θ x * k x * f x ^ 2 ∂riemannianVolumeMeasure I U (h.restrictOpen U) := by
  intro _σU f heq hi
  let e := fun x => θ x * k x * ((Subtype.val : U → M).extend f 0 x) ^ 2
  have hzero (x : M) (hx : x ∉ U) : e x = 0 := by
    simp only [e, rawExtension_not_mem U f hx, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hc : (e ∘ (Subtype.val : U → M)) = fun x : U => θ x * k x * f x ^ 2 := by
    funext x
    simp only [Function.comp_apply, e, Subtype.val_injective.extend_apply]
  have hme := U.isOpenEmbedding'.measurableEmbedding
  have hiU : IntegrableOn e (U : Set M) (riemannianVolumeMeasure I M h) := by
    change Integrable e ((riemannianVolumeMeasure I M h).restrict U)
    rw [← map_riemannianVolumeMeasure_restrictOpen h U]
    apply hme.integrable_map_iff.mpr
    rwa [hc]
  have hie := hiU.integrable_of_forall_notMem_eq_zero hzero
  have hid : (fun x => θ x * k x * d x ^ 2) =ᵐ[riemannianVolumeMeasure I M h] e := by
    filter_upwards [(volume_ac h q).ae_eq heq] with x hx
    have hs : θ x * d x ^ 2 = θ x * ((Subtype.val : U → M).extend f 0 x) ^ 2 := by
      by_cases hz : θ x = 0
      · simp only [hz, zero_mul]
      · rw [mul_left_cancel₀ hz hx]
    calc
      θ x * k x * d x ^ 2 = k x * (θ x * d x ^ 2) := by ring
      _ = k x * (θ x * ((Subtype.val : U → M).extend f 0 x) ^ 2) := congrArg (k x * ·) hs
      _ = e x := by dsimp only [e]; ring
  refine ⟨hie.congr hid.symm, (integral_congr_ae hid).trans ?_⟩
  calc
    (∫ x, e x ∂riemannianVolumeMeasure I M h) =
        ∫ x in (U : Set M), e x ∂riemannianVolumeMeasure I M h :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ x : U, e x ∂riemannianVolumeMeasure I U (h.restrictOpen U) := by
      rw [← map_riemannianVolumeMeasure_restrictOpen h U]
      exact hme.integral_map e
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrFun hc x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma compact_weight_bound
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    {c T : ℝ} (hKD : Icc (c - T) c ⊆ D.regular)
    (V : TopologicalSpace.Opens M) (hV : IsCompact (closure (V : Set M)))
    (θ : M → ℝ) (hn : ∀ x, 0 ≤ θ x) (hl : ∀ x, θ x ≤ 1)
    (hs : tsupport θ ⊆ (V : Set M)) :
    ∃ A : ℝ, ∃ _hA : 0 ≤ A, ∀ r ∈ Icc (c - T) c, ∀ x, |θ x * k r x| ≤ A := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hV).exists_bound_of_continuousOn
    (hk.continuousOn.mono (prod_mono hKD (subset_univ _)))
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro r hr x
  by_cases hx : x ∈ closure (V : Set M)
  · have hb : |k r x| ≤ B := hB (r, x) ⟨hr, hx⟩
    rw [abs_mul, abs_of_nonneg (hn x)]
    exact (mul_le_mul_of_nonneg_right (hl x) (abs_nonneg _)).trans
      ((one_mul _).le.trans (hb.trans (le_max_left _ _)))
  · have hz : θ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hxθ => hx (subset_closure (hs hxθ)))
    rw [hz, zero_mul, abs_zero]
    exact le_max_right _ _

omit [I.Boundaryless] in
private lemma weighted_coefficient_continuous
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    let pt := projIcc 0 T hT.le
    Continuous (fun p : ℝ × M =>
      riemannianVolumeDensity (S.family.metric c) (S.family.metric (c - pt p.1)) p.2 *
        k (c - pt p.1) p.2) := by
  intro pt
  have hρ := (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
    hS.smoothMetric (S.family.metric c)).continuousOn
  rw [← continuousOn_univ]
  apply (hρ.mul hk.continuousOn).comp
    ((continuous_const.sub (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))).prodMk continuous_snd).continuousOn
  intro p _hp
  exact ⟨hKD ⟨sub_le_sub_left (pt p.1).2.2 c, sub_le_self c (pt p.1).2.1⟩, mem_univ _⟩

private lemma whole_time_integral {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    (∫ r, f r ∂timeMeasure T) = ∫ r in (0 : ℝ)..T, f r := by
  rw [intervalIntegral.integral_of_le hT]
  change (∫ r, f r ∂volume.restrict (Icc (0 : ℝ) T)) = _
  rw [restrict_Ioc_eq_restrict_Icc]

private lemma window_congr {T : ℝ} (t : Icc (0 : ℝ) T) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[timeMeasure T] g) :
    (∫ r in (0 : ℝ)..(t : ℝ), f r) = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  rw [← window_integral t f, ← window_integral t g]
  apply integral_congr_ae
  filter_upwards [hfg] with r hr
  rw [hr]

omit [I.Boundaryless] in
private lemma product_window_integral (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (t : Icc (0 : ℝ) T)
    (f : ℝ × M → ℝ)
    (hi : Integrable (fun p => riemannianVolumeDensity q (g p.1) p.2 * f p)
      ((timeMeasure T).prod (riemannianVolumeMeasure I M q))) :
    (∫ p, riemannianVolumeDensity q (g p.1) p.2 * f p
      ∂((timeMeasure T).restrict (Ioc 0 (t : ℝ))).prod (riemannianVolumeMeasure I M q)) =
      ∫ r in (0 : ℝ)..(t : ℝ), ∫ x, f (r, x) ∂riemannianVolumeMeasure I M (g r) := by
  let : SigmaFinite (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_sigmaFinite q
  have hit : Integrable (fun p => riemannianVolumeDensity q (g p.1) p.2 * f p)
      (((timeMeasure T).restrict (Ioc 0 (t : ℝ))).prod
        (riemannianVolumeMeasure I M q)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.integrableOn
  change (∫ p, riemannianVolumeDensity q (g p.1) p.2 • f p
    ∂((timeMeasure T).restrict (Ioc 0 (t : ℝ))).prod
      (riemannianVolumeMeasure I M q)) = _
  rw [integral_prod_volumeDensity_smul _ q g f hit]
  rw [← window_integral t (fun r => ∫ x, f (r, x) ∂riemannianVolumeMeasure I M (g r))]
  rw [← integral_indicator measurableSet_Ioc]
  simp only [indicator_apply]

set_option maxHeartbeats 4800000 in
-- The dependent canonical local fields exhausted the default 200000 heartbeat limit.
/-- Exhaust the actual moving-volume action while retaining the same canonical mass. -/
theorem native_canonical_global_gradient_action
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hW : nativeCanonicalWeightedL2Contract S k hT ht)
    (hG : nativeCanonicalGlobalGradientDensityContract S k hT ht.choose.choose) :
    nativeCanonicalGlobalGradientActionContract S k hT ht hW hG := by
  classical
  have hAction := native_canonical_spacetime_action S hS k hk hpos hheat hT hKD hki hkm ht hW
  unfold nativeCanonicalGlobalGradientActionContract
  intro q Test pt pr Z G en mass
  let : SigmaFinite (riemannianVolumeMeasure I M q) := riemannianVolumeMeasure_sigmaFinite q
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let g := fun r => S.family.metric (pr r)
  let f := fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2 *
    (k (pr p.1) p.2 * G p ^ 2)
  have hm : Measurable f := by
    have hh := (weighted_coefficient_continuous S hS k hk hT hKD).measurable.mul
      ((hG Z).choose_spec.1.measurable.pow_const 2)
    change Measurable (fun p : ℝ × M =>
      (riemannianVolumeDensity q (g p.1) p.2 * k (pr p.1) p.2) * G p ^ 2) at hh
    simpa only [mul_assoc] using hh
  have hp (p : ℝ × M) : 0 ≤ f p := mul_nonneg
    (riemannianVolumeDensity_pos q (g p.1) p.2).le
    (mul_nonneg (hpos _ (hKD (pr p.1).property) _).le (sq_nonneg _))
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  choose η hη hcη hsη hbη hnη using fun n =>
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
  let V : ℕ → O := fun n => ⟨⟨interior (K (n + 2)), isOpen_interior⟩,
    (K.isCompact (n + 2)).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact (n + 2)).isClosed)⟩
  let χ := fun n => η (n + 1)
  let : ∀ n, SigmaCompactSpace (V n).val := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I (V n).val.isOpen)
  have hsχ (n : ℕ) : tsupport (χ n) ⊆ ((V n).val : Set M) := hsη (n + 1)
  have hnχ (n : ℕ) (x : M) (hx : x ∈ tsupport (η n)) :
      ∀ᶠ y in 𝓝 x, χ n y = 1 :=
    (eventually_nhdsSet_iff_forall.mp (hnη (n + 1))) x (interior_subset (hsη n hx))
  have hlim (x : M) : Tendsto (fun n => η n x) atTop (𝓝 1) := by
    obtain ⟨n₀, hn₀⟩ := K.exists_mem x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (((eventually_nhdsSet_iff_forall.mp (hnη n)) x
      (K.subset hn hn₀)).self_of_nhds).symm
  choose Fv L hL hPacket using fun n => hAction (V n)
  choose A hA hs ha M₀ hM₀ hY using fun n =>
    hPacket n (χ n) (hη (n + 1)) (hcη (n + 1)) (hsχ n)
  choose Y hy hyUnique using fun n => hY n Z
  choose R hR hRu using fun n => (hy n).2.2
  let source := ∫ x, k c x * q.inner x (Z.val x) (Z.val x)
    ∂riemannianVolumeMeasure I M q
  have hstep (n : ℕ) :
      Integrable (fun p => η n p.2 * f p)
        ((timeMeasure T).prod (riemannianVolumeMeasure I M q)) ∧
      ∀ t : Icc (0 : ℝ) T, mass t + 2 * (∫ p, η n p.2 * f p
        ∂((timeMeasure T).restrict (Ioc 0 (t : ℝ))).prod
          (riemannianVolumeMeasure I M q)) ≤ source := by
    let qV := q.restrictOpen (V n).val
    let gV := fun r => (S.family.metric r).restrictOpen (V n).val
    let w := fun p : ℝ × M => η n p.2 * k (pr p.1) p.2 * G p ^ 2
    let ev := fun r => ∫ x : (V n).val, η n x * k (pr r) x * R n (r, x) ^ 2
      ∂riemannianVolumeMeasure I (V n).val (gV (pr r))
    let eg := fun r => ∫ x : M, w (r, x) ∂riemannianVolumeMeasure I M (g r)
    have hen := (hR n).2 (η n) (hη n) (fun x => (hbη n x).1)
      (fun x => (hbη n x).2) (hnχ n)
    have ho := (hG Z).choose_spec.2.2.1 (V n) (χ n) (hη (n + 1))
      (hcη (n + 1)) (hsχ n) (A n) (hA n) (hs n) (ha n) (Y n)
      (hy n).1 (Fv n) (L n) (R n) (hR n).1 (η n) (hη n) (hnχ n)
    have ho' : (fun p => η n p.2 * G p)
        =ᵐ[(timeMeasure T).prod (riemannianVolumeMeasure I M q)]
          fun p => η n p.2 * scalarOpenSpacetime (V n).val (R n) p := by
      simpa only [abs_of_nonneg (hbη n _).1] using ho
    have hηV : tsupport (η n) ⊆ ((V n).val : Set M) := by
      intro x hx
      exact K.subset_interior_succ (n + 1) (interior_subset (hsη n hx))
    obtain ⟨B, hB, hb⟩ := compact_weight_bound k hk hKD (V n).val (V n).property
      (η n) (fun x => (hbη n x).1) (fun x => (hbη n x).2) hηV
    have hlocal := vectorGradientSpacetime_weighted_integral qV gV (Fv n).metricBound
      (Fv n).connectionBound (Fv n).metricBound (Fv n).connectionBound
      (timeMeasure T) pr (fun r => Y n r) (R n) (hR n).1
      (fun r (x : (V n).val) => η n x * k r x)
      (fun r _hr => ((hη n).mul (k r).contMDiff).comp
        (contMDiff_subtype_val (U := (V n).val))) B hB (fun r hr x => hb r hr x)
    have hslice : ∀ᵐ r ∂timeMeasure T,
        Integrable (fun x => w (r, x)) (riemannianVolumeMeasure I M (g r)) ∧
          eg r = ev r := by
      filter_upwards [hlocal, Measure.ae_ae_of_ae_prod ho'] with r hr hor
      apply observed_energy_integrable q (g r) (V n).val (η n) (k (pr r))
        (fun x => G (r, x)) (fun x => R n (r, x)) ?_ hr.1
      filter_upwards [hor] with x hx
      rw [spacetime_slice] at hx
      exact hx
    have hie : Integrable eg (timeMeasure T) := hen.1.congr
      (hslice.mono fun _ hr => hr.2.symm)
    have hwp (p : ℝ × M) : 0 ≤ w p := mul_nonneg
      (mul_nonneg (hbη n p.2).1 (hpos _ (hKD (pr p.1).property) _).le) (sq_nonneg _)
    have heq : (fun p => η n p.2 * f p) =
        fun p => riemannianVolumeDensity q (g p.1) p.2 * w p := by
      funext p
      dsimp only [f, w]
      ring
    have hmw : AEStronglyMeasurable
        (fun p => riemannianVolumeDensity q (g p.1) p.2 • w p)
        ((timeMeasure T).prod (riemannianVolumeMeasure I M q)) := by
      have hh := ((hη n).continuous.measurable.comp measurable_snd).mul hm
      change Measurable (fun p => η n p.2 * f p) at hh
      rw [heq] at hh
      exact hh.aestronglyMeasurable
    have hiw := (integrable_prod_volumeDensity_smul_iff (timeMeasure T) q g w hmw).mpr
      ⟨hslice.mono fun _ hr => hr.1, hie.congr (Eventually.of_forall fun r => by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => (Real.norm_of_nonneg (hwp (r, x))).symm)⟩
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact hiw
    · intro t
      have hw := product_window_integral q g t w hiw
      have hc := window_congr t (hslice.mono fun _ hr => hr.2)
      rw [heq, hw, hc]
      exact (hen.2 t).2.2
  have hterm : (timeMeasure T).restrict (Ioc (0 : ℝ) T) = timeMeasure T := by
    change (volume.restrict (Icc (0 : ℝ) T)).restrict (Ioc 0 T) =
      volume.restrict (Icc (0 : ℝ) T)
    have hsub : Ioc (0 : ℝ) T ⊆ Icc 0 T := fun _ h => ⟨h.1.le, h.2⟩
    rw [Measure.restrict_restrict_of_subset hsub, restrict_Ioc_eq_restrict_Icc]
  have hi : Integrable f ((timeMeasure T).prod (riemannianVolumeMeasure I M q)) := by
    apply (integrable_exhaustion_joint_budget _ (fun n p => η n p.2) f hm
      (Eventually.of_forall hp) (fun n p => hbη n p.2) (fun p => hlim p.2)
      (fun n => (hstep n).1) (mass ⟨T, hT.le, le_rfl⟩) source ?_).1
    intro n
    simpa only [hterm] using (hstep n).2 ⟨T, hT.le, le_rfl⟩
  have hfiber := (integrable_prod_volumeDensity_smul_iff (timeMeasure T) q g
    (fun p => k (pr p.1) p.2 * G p ^ 2) hm.aestronglyMeasurable).mp hi
  refine ⟨hi, hfiber.1, integrable_integral_riemannianVolumeMeasure (timeMeasure T)
    q g (fun p => k (pr p.1) p.2 * G p ^ 2) hi, ?_⟩
  intro t
  have hb := (integrable_exhaustion_joint_budget
    (((timeMeasure T).restrict (Ioc 0 (t : ℝ))).prod (riemannianVolumeMeasure I M q))
    (fun n p => η n p.2) f hm (Eventually.of_forall hp)
    (fun n p => hbη n p.2) (fun p => hlim p.2)
    (fun n => by rw [Measure.restrict_prod_eq_prod_univ]; exact (hstep n).1.integrableOn)
    (mass t) source (fun n => (hstep n).2 t)).2
  have hw := product_window_integral q g t (fun p => k (pr p.1) p.2 * G p ^ 2) hi
  change (∫ p, f p ∂((timeMeasure T).restrict (Ioc 0 (t : ℝ))).prod
    (riemannianVolumeMeasure I M q)) = ∫ r in (0 : ℝ)..(t : ℝ), en r at hw
  rw [hw] at hb
  refine ⟨sq_nonneg _, intervalIntegral.integral_nonneg_of_forall t.property.1 ?_, hb⟩
  intro r
  exact integral_nonneg fun x =>
    mul_nonneg (hpos _ (hKD (pr r).property) x).le (sq_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
end
