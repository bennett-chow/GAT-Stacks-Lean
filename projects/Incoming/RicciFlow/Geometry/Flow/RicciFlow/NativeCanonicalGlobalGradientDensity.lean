/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ObservedDensityGluing
import DifferentialGeometry.Topology.Manifold.CompactCutoff
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalSpacetimeCoherence
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientH1
import RicciFlow.Analysis.Integration.ObservedDensityGluing
import DifferentialGeometry.Topology.Manifold.CompactCutoff

/-! # Global measurable density of the original canonical covariant gradient -/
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

/-- Every permitted original local quotient observes the same global gradient density. -/
def nativeCanonicalGlobalGradientRepresentative
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT)
    (Z : {Z : (∀ x : M, TangentSpace I x) //
      @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
        (S.family.metric c).inner x (Z x) (Z x) ≤ 1})
    (G : ℝ × M → ℝ) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ (V : O) (χ : M → ℝ) (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
    let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    let ψ := fun (t : Icc (0 : ℝ) T) (x : V.val) => χ x / k (c - t) x
    ∀ (A : ℝ) (hA : 0 ≤ A)
      (hs : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (ψ t)) (ha : ∀ t x, |ψ t x| ≤ A)
      (Y : timeL2 (TensorH1Compl qV 1 0) T),
      ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
        fun r => vectorL2Mul qV (ψ (pt r)) (hs (pt r)) A hA (ha (pt r))
          (hc.choose V Z (pt r))) →
      ∀ (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT)
        (L : ℝ≥0)
        (GV : Lp ℝ 2 ((timeMeasure T).prod (riemannianVolumeMeasure I V.val qV))),
        vectorMetricFamilyGradientSpacetimeContract qV g F.metricBound
          F.connectionBound L (timeMeasure T) pr (fun r => Y r) GV →
        ∀ (θ : M → ℝ) (_hθ : ContMDiff I 𝓘(ℝ) ∞ θ),
          (∀ x ∈ tsupport θ, ∀ᶠ y in 𝓝 x, χ y = 1) →
          (fun p => |θ p.2| * G p)
            =ᵐ[(timeMeasure T).prod (riemannianVolumeMeasure I M q)]
              fun p => |θ p.2| * scalarOpenSpacetime V.val GV p


/-- A measurable global gradient density with uniqueness modulo the original null sets. -/
def nativeCanonicalGlobalGradientDensityContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ Z : Test, ∃ G : ℝ × M → ℝ,
    StronglyMeasurable G ∧
    (∀ᵐ p ∂(timeMeasure T).prod (riemannianVolumeMeasure I M q), 0 ≤ G p) ∧
    nativeCanonicalGlobalGradientRepresentative S k hT hc Z G ∧
    ∀ G' : ℝ × M → ℝ,
      nativeCanonicalGlobalGradientRepresentative S k hT hc Z G' →
      G' =ᵐ[(timeMeasure T).prod (riemannianVolumeMeasure I M q)] G


open private spacetime_slice from RicciFlow.Analysis.Integration.L2.ScalarOpenSpacetime
open private rawExtension_not_mem from RicciFlow.Analysis.Integration.L2.ScalarOpenExtension

private lemma extended_density (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (T : ℝ) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ (G : Lp ℝ 2 ((timeMeasure T).prod
      (riemannianVolumeMeasure I U (q.restrictOpen U)))),
      (∀ᵐ p ∂(timeMeasure T).prod
        (riemannianVolumeMeasure I U (q.restrictOpen U)), 0 ≤ G p) →
      StronglyMeasurable (scalarOpenSpacetime U G) ∧
        ∀ᵐ p ∂(timeMeasure T).prod (riemannianVolumeMeasure I M q),
          0 ≤ scalarOpenSpacetime U G p := by
  intro _σU G hpos
  let : SigmaFinite (riemannianVolumeMeasure I M q) := riemannianVolumeMeasure_sigmaFinite q
  let : SigmaFinite (riemannianVolumeMeasure I U (q.restrictOpen U)) :=
    riemannianVolumeMeasure_sigmaFinite (q.restrictOpen U)
  have he := U.isOpenEmbedding'.measurableEmbedding
  have hm : StronglyMeasurable (scalarOpenSpacetime U G) :=
    (MeasurableEmbedding.id.prodMap he).stronglyMeasurable_extend
      (Lp.stronglyMeasurable G) stronglyMeasurable_const
  refine ⟨hm, (Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const hm.measurable)).mpr ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hpos] with r hr
  have hu : ∀ᵐ x ∂(riemannianVolumeMeasure I M q).restrict U,
      0 ≤ (Subtype.val : U → M).extend (fun y => G (r, y)) 0 x := by
    rw [← map_riemannianVolumeMeasure_restrictOpen q U]
    apply he.ae_map_iff.mpr
    filter_upwards [hr] with y hy
    rwa [Subtype.val_injective.extend_apply]
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp hu] with x hx
  rw [spacetime_slice]
  by_cases hxu : x ∈ U
  · exact hx hxu
  · rw [rawExtension_not_mem U _ hxu]

set_option maxHeartbeats 4800000 in
-- Elaborate the specified canonical witness and its countable dependent local fields.
open private quotient_from_time_witness from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientH1 in
/-- Glue the same original canonical local gradients into one measurable global density. -/
theorem native_canonical_global_gradient_density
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
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) :
    nativeCanonicalGlobalGradientDensityContract S k hT ht.choose.choose := by
  classical
  have hLocal := quotient_from_time_witness S hS k hk hpos hheat hT hKD hki hkm ht
  have hCo := native_canonical_spacetime_coherence S hS k hk hpos hheat hT hKD
    ht.choose.choose
  unfold nativeCanonicalGlobalGradientDensityContract
  intro q Test Z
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
  have hcover (x : M) : ∃ n, η n x ≠ 0 := by
    obtain ⟨n, hn⟩ := K.exists_mem x
    have hx : η n x = 1 :=
      ((eventually_nhdsSet_iff_forall.mp (hnη n)) x hn).self_of_nhds
    exact ⟨n, hx.trans_ne one_ne_zero⟩
  choose A hA hs ha M₀ hM₀ hY using fun n =>
    hLocal (V n) (χ n) (hη (n + 1)) (hcη (n + 1)) (hsχ n)
  choose Y hy hyUnique using fun n => hY n Z
  let FS := (exists_native_coherent_proper_evolution_family S hS hT hKD).choose
  let F := fun n => FS (V n)
  let qV := fun n => q.restrictOpen (V n).val
  let g := fun n r => (S.family.metric r).restrictOpen (V n).val
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  have hpr : Continuous pr := by
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  choose L hL hDensity using fun n => exists_unique_vectorMetricFamilyGradientSpacetime
    (qV n) (g n) (isSolutionOn_restrictOpen S hS (V n).val).smoothMetric
    hKD (F n).metricBound (F n).connectionBound
  choose G hG hGu using fun n => hDensity n (timeMeasure T) pr hpr.measurable
    (fun r => Y n r) (Lp.memLp (Y n))
  let f := fun n => scalarOpenSpacetime (V n).val (G n)
  have hf (n : ℕ) := extended_density q (V n).val T (G n) (hG n).2.2.1
  have hpair (i j : ℕ) :
      (fun p : ℝ × M => (η i p.2 * η j p.2) * f i p)
        =ᵐ[(timeMeasure T).prod (riemannianVolumeMeasure I M q)]
          fun p => (η i p.2 * η j p.2) * f j p := by
    have hh := hCo (V i) (V j) (χ i) (χ j) (hη (i + 1)) (hη (j + 1))
      (hcη (i + 1)) (hcη (j + 1)) (hsχ i) (hsχ j) Z
      (A i) (A j) (hA i) (hA j) (hs i) (hs j) (ha i) (ha j)
      (Y i) (Y j) (hy i).1 (hy j).1 (F i) (F j) (L i) (L j) (G i) (G j)
      (hG i) (hG j) (fun x => η i x * η j x) ((hη i).mul (hη j))
      (fun x hx => hnχ i x (tsupport_mul_subset_left hx))
      (fun x hx => hnχ j x (tsupport_mul_subset_right hx))
    simpa only [abs_mul, abs_of_nonneg (hbη i _).1, abs_of_nonneg (hbη j _).1] using hh
  obtain ⟨Dg, hm, hp, hobs, huniq⟩ := exists_observed_density
    ((timeMeasure T).prod (riemannianVolumeMeasure I M q))
    (fun n (p : ℝ × M) => η n p.2) f
    (fun n => (hη n).continuous.measurable.comp measurable_snd)
    (fun n => (hf n).1.measurable) (fun p => hcover p.2) (fun n => (hf n).2) hpair
  refine ⟨Dg, hm.stronglyMeasurable, hp, ?_, ?_⟩
  · unfold nativeCanonicalGlobalGradientRepresentative
    intro _q _O _pt _pr V' χ' hχ' hcχ' hsχ' _σV' _qV' _g' _ψ' A' hA' hs' ha' Y' hy'
      F' L' G' hG' θ hθ hnθ
    have hcomp (n : ℕ) :
        (fun p : ℝ × M => η n p.2 * (|θ p.2| * Dg p))
          =ᵐ[(timeMeasure T).prod (riemannianVolumeMeasure I M q)]
            fun p => η n p.2 * (|θ p.2| * scalarOpenSpacetime V'.val G' p) := by
      have hh := hCo (V n) V' (χ n) χ' (hη (n + 1)) hχ'
        (hcη (n + 1)) hcχ' (hsχ n) hsχ' Z
        (A n) A' (hA n) hA' (hs n) hs' (ha n) ha' (Y n) Y' (hy n).1 hy'
        (F n) F' (L n) L' (G n) G' (hG n) hG'
        (fun x => η n x * θ x) ((hη n).mul hθ)
        (fun x hx => hnχ n x (tsupport_mul_subset_left hx))
        (fun x hx => hnθ x (tsupport_mul_subset_right hx))
      filter_upwards [hh, hobs n] with p he ho
      change |η n p.2 * θ p.2| * f n p =
        |η n p.2 * θ p.2| * scalarOpenSpacetime V'.val G' p at he
      rw [abs_mul, abs_of_nonneg (hbη n p.2).1] at he
      calc
        η n p.2 * (|θ p.2| * Dg p) = |θ p.2| * (η n p.2 * Dg p) := by ring
        _ = |θ p.2| * (η n p.2 * f n p) := congrArg (|θ p.2| * ·) ho
        _ = (η n p.2 * |θ p.2|) * f n p := by ring
        _ = (η n p.2 * |θ p.2|) * scalarOpenSpacetime V'.val G' p := he
        _ = η n p.2 * (|θ p.2| * scalarOpenSpacetime V'.val G' p) := by ring
    filter_upwards [ae_all_iff.mpr hcomp] with p hp
    obtain ⟨n, hn⟩ := hcover p.2
    exact mul_left_cancel₀ hn (hp n)
  · intro D' hD'
    apply huniq D'
    intro n
    have hh := hD' (V n) (χ n) (hη (n + 1)) (hcη (n + 1)) (hsχ n)
      (A n) (hA n) (hs n) (ha n) (Y n) (hy n).1 (F n) (L n) (G n) (hG n)
      (η n) (hη n) (hnχ n)
    simpa only [abs_of_nonneg (hbη n _).1] using hh
end DifferentialGeometry.PDE.RicciFlow
end
