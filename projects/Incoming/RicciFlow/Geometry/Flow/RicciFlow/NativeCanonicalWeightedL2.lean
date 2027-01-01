/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientSourceBudget
import DifferentialGeometry.Topology.Manifold.CompactCutoff

/-! # Global native weighted L2 realization of the canonical density -/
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
-- Elaborate all original proper carriers and dependent physical metric transports.
/-- The canonical density divided by sqrt(k) has a unique actual global native L2 realization. -/
def nativeCanonicalWeightedL2Contract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  ∀ (Z : Test) (t : Icc (0 : ℝ) T),
    let g := S.family.metric (c - t)
    ∃! W : TensorL2 1 0 g,
      ‖W‖ ^ 2 ≤ ∫ x, k c x * q.inner x (Z.val x) (Z.val x)
        ∂riemannianVolumeMeasure I M q ∧
      ∀ V : O,
        let qV := q.restrictOpen V.val
        let gV := g.restrictOpen V.val
        let ψ := fun x : V.val => (Real.sqrt (k (c - t) (x : M)))⁻¹
        let R := (exists_unique_native_vector_open_L2_restriction g V.val).choose
        ∃ A : ℝ, ∃ hA : 0 ≤ A,
          ∃ hs : ContMDiff I 𝓘(ℝ) ∞ ψ, ∃ ha : ∀ x, |ψ x| ≤ A,
          ∀ FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
            R W = vectorL2Mul gV ψ hs A hA ha
              (vectorL2MetricEquiv qV gV
                (FV.metricBound (c - t)
                  ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
                (hc.choose V Z t))

private lemma native_restrictions_separate (g : SmoothRiemannianMetric I M)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (hcover : (⋃ n, (U n : Set M)) = univ) (a b : TensorL2 1 0 g)
    (hres : ∀ n, (exists_unique_native_vector_open_L2_restriction g (U n)).choose a =
      (exists_unique_native_vector_open_L2_restriction g (U n)).choose b) : a = b := by
  let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
  have hN := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose_spec.1
  have hNzero : N 0 = 0 := norm_eq_zero.mp (by rw [(hN.2.2.1 0).1, norm_zero])
  have hz (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ U n → N (a - b) x = 0 := by
    let R := (exists_unique_native_vector_open_L2_restriction g (U n)).choose
    let L := (exists_unique_native_vector_open_extension g (U n)).choose
    have hr : R (a - b) = 0 := by rw [map_sub, hres n, sub_self]
    have he := (exists_unique_native_vector_open_L2_restriction g (U n)).choose_spec.1.2.2.2.2.2
      (a - b)
    change N (L (R (a - b))) =ᵐ[riemannianVolumeMeasure I M g]
      (U n : Set M).indicator (N (a - b) : M → ℝ) at he
    rw [hr, map_zero, hNzero] at he
    filter_upwards [he, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hx0 hxu
    rw [indicator_of_mem hxu] at hx
    exact hx.symm.trans hx0
  have he : N (a - b) = 0 := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hz,
      Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hx0
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hcover x
    exact (hx n hn).trans hx0.symm
  have hn := (hN.2.2.1 (a - b)).1
  change ‖N (a - b)‖ = ‖a - b‖ at hn
  rw [he, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M] in
private lemma smooth_positive_sqrt (k : C^∞⟮I, M; ℝ⟯) (hp : ∀ x, 0 < k x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (k x)) := by
  intro x
  have hh : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ Real.sqrt (k x) :=
    (Real.contDiffAt_sqrt (hp x).ne').contMDiffAt
  exact hh.comp x (k.contMDiff x)

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold I ∞ M] in
private lemma proper_inverse_sqrt (k : C^∞⟮I, M; ℝ⟯) (hp : ∀ x, 0 < k x)
    (V : TopologicalSpace.Opens M) (hV : IsCompact (closure (V : Set M))) :
    ∃ A : ℝ, ∃ _hA : 0 ≤ A,
      ∃ _hs : ContMDiff I 𝓘(ℝ) ∞ (fun x : V => (Real.sqrt (k (x : M)))⁻¹),
      ∀ x : V, |(Real.sqrt (k (x : M)))⁻¹| ≤ A := by
  have hs := (smooth_positive_sqrt k hp).inv₀ (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  obtain ⟨A₀, ha⟩ := hV.exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max 0 A₀, le_max_left _ _, hs.comp contMDiff_subtype_val, fun x => ?_⟩
  exact (show |(Real.sqrt (k (x : M)))⁻¹| ≤ A₀ from
    ha x (subset_closure x.property)).trans (le_max_right _ _)

open private hilbert_weak_subsequence from RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness in
private lemma native_global_of_local_limits (g : SmoothRiemannianMetric I M)
    {J : Type*} (U : J → TopologicalSpace.Opens M) [∀ j, SigmaCompactSpace (U j)]
    (i : ℕ → J)
    (hcover : (⋃ n, (U (i n) : Set M)) = univ)
    (v : ∀ n, TensorL2 1 0 (g.restrictOpen (U n)))
    (s : ℕ → TensorL2 1 0 g) (C : NNReal) (hb : ∀ n, ‖s n‖ ≤ (C : ℝ))
    (hl : ∀ n, Tendsto (fun j =>
      (exists_unique_native_vector_open_L2_restriction g (U n)).choose (s j)) atTop (𝓝 (v n))) :
    ∃! a : TensorL2 1 0 g, ‖a‖ ≤ (C : ℝ) ∧
      ∀ n, (exists_unique_native_vector_open_L2_restriction g (U n)).choose a = v n := by
  obtain ⟨a, ι, hι, ha, hw⟩ := hilbert_weak_subsequence s C hb
  have hr (n : J) :
      (exists_unique_native_vector_open_L2_restriction g (U n)).choose a = v n := by
    let R := (exists_unique_native_vector_open_L2_restriction g (U n)).choose
    apply ext_inner_left ℝ
    intro z
    have hweak := hw ((innerSL ℝ z).comp R)
    have hstrong := ((innerSL ℝ z).continuous.tendsto (v n)).comp
      ((hl n).comp hι.tendsto_atTop)
    exact tendsto_nhds_unique hweak hstrong
  refine ⟨a, ⟨ha, hr⟩, ?_⟩
  intro b hb'
  exact native_restrictions_separate g (fun n => U (i n)) hcover b a
    (fun n => (hb'.2 (i n)).trans (hr (i n)).symm)

set_option maxHeartbeats 600000 in
-- Compare the dependent native restrictions on a nested proper carrier.
open private nested_metric_transport from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorPhysicalBound in
open private vector_nested_restrict_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit in
private lemma restrict_extended_metric (q g : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace A] {CU CA : ℝ}
    (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (g.restrictOpen U) CU)
    (hbA : MetricUniformEquivalentOn (univ : Set A) (q.restrictOpen A) (g.restrictOpen A) CA)
    (u : TensorL2 1 0 (q.restrictOpen U)) :
    (exists_unique_native_vector_open_L2_restriction g A).choose
      ((exists_unique_native_vector_open_extension g U).choose
        (vectorL2MetricEquiv (q.restrictOpen U) (g.restrictOpen U) hbU u)) =
      vectorL2MetricEquiv (q.restrictOpen A) (g.restrictOpen A) hbA
        ((exists_unique_native_vector_open_L2_restriction q A).choose
          ((exists_unique_native_vector_open_extension q U).choose u)) := by
  let W := nestedOpen (U := U) (V := A)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  have hbW : MetricUniformEquivalentOn (univ : Set W) ((q.restrictOpen U).restrictOpen W)
      ((g.restrictOpen U).restrictOpen W) CU :=
    ⟨hbU.1, fun x _ v => by
      simpa only [SmoothRiemannianMetric.restrictOpen_inner] using hbU.2 x.val (mem_univ _) v⟩
  rw [← vector_nested_restrict_extension g hAU,
    native_vector_metric_restriction (q.restrictOpen U) (g.restrictOpen U) hbU W hbW,
    nested_metric_transport q g hAU hbA hbW, vector_nested_restrict_extension q hAU]

open private inner_core from RicciFlow.Analysis.Integration.L2.VectorOpenExtension in
omit [I.Boundaryless] in
private lemma weighted_mass_identity (g : SmoothRiemannianMetric I M)
    (f p w : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |p x| ≤ B) (hc : ∀ x, |w x| ≤ C)
    (he : ∀ x, f x * f x = w x * (p x * p x)) (v : TensorL2 1 0 g) :
    ‖vectorL2Mul g f hf A hA ha v‖ ^ 2 =
      ⟪vectorL2Mul g w hw C hC hc (vectorL2Mul g p hp B hB hb v),
        vectorL2Mul g p hp B hB hb v⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [← real_inner_self_eq_norm_sq]
  simp only [vectorL2Mul_core, inner_core]
  apply integral_congr_ae
  filter_upwards [] with x
  change g.inner x (f x • X.val x) (f x • X.val x) =
    g.inner x (w x • (p x • X.val x)) (p x • X.val x)
  simp only [map_smul, smul_apply, smul_eq_mul]
  linear_combination (g.inner x (X.val x) (X.val x)) * he x

private lemma sqrt_weight_algebra (e a v : ℝ) (hv : 0 < v) (he : e * a = e) :
    (e / Real.sqrt v) * (e / Real.sqrt v) =
      (e * e * v) * ((a / v) * (a / v)) := by
  calc
    _ = e ^ 2 / v := by rw [← pow_two, div_pow, Real.sq_sqrt hv.le]
    _ = (e * a) ^ 2 / v := by rw [he]
    _ = _ := by field_simp

set_option maxHeartbeats 4800000 in
-- Instantiate the same canonical endpoint budget and native physical multipliers.
open private l2_mul_extension from RicciFlow.Analysis.Sobolev.FixedLocalH1Comparison in
open private multiplier_metric from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSharpLocalQuotientMass in
private lemma compact_weighted_bound
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hBudget : nativeCanonicalQuotientSourceBudgetContract S k hT ht)
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    (hV : IsCompact (closure (V : Set M)))
    (χ η : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hη : ContMDiff I 𝓘(ℝ) ∞ η)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ (V : Set M))
    (heη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hnear : ∀ x ∈ tsupport η, ∀ᶠ y in 𝓝 x, χ y = 1)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
      (S.family.metric c).inner x (Z x) (Z x) ≤ 1)
    (t : Icc (0 : ℝ) T) (hp : ∀ x, 0 < k (c - t) x)
    (A : ℝ) (hA : 0 ≤ A)
    (hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => η x / Real.sqrt (k (c - t) x)))
    (ha : ∀ x, |η x / Real.sqrt (k (c - t) x)| ≤ A)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT) :
    let q := S.family.metric c
    let g := S.family.metric (c - t)
    let E := (exists_unique_native_vector_open_extension g V).choose
    let F := vectorL2MetricEquiv (q.restrictOpen V) (g.restrictOpen V)
      (FV.metricBound (c - t)
        ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
    let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
    ‖vectorL2Mul g (fun x => η x / Real.sqrt (k (c - t) x)) hf A hA ha
      (E (F (hc.choose ⟨V, hV⟩ ⟨Z, hZ, hunit⟩ t)))‖ ^ 2 ≤
        ∫ x, k c x * q.inner x (Z x) (Z x) ∂riemannianVolumeMeasure I M q := by
  classical
  intro q g E F hc
  obtain ⟨Aχ, hAχ, hψ, hbψ, M₀, _hM₀, hY⟩ := hBudget ⟨V, hV⟩ χ hχ hcχ hsχ
  obtain ⟨Y, hY, _hunique⟩ := hY ⟨Z, hZ, hunit⟩
  let θ := fun x => η x * η x
  have hθ := hη.mul hη
  have hnθ (x : M) : 0 ≤ θ x := mul_self_nonneg _
  have hlθ (x : M) : θ x ≤ 1 := by
    dsimp only [θ]
    nlinarith only [(heη x).1, (heη x).2]
  have heθ (x : M) (hx : x ∈ tsupport θ) : ∀ᶠ y in 𝓝 x, χ y = 1 :=
    hnear x (tsupport_mul_subset_left hx)
  obtain ⟨FB, Aφ, hAφ, haφ, _hi, hclock⟩ := hY.2.2 θ hθ hnθ hlθ heθ
  have hm := (hclock t).2.2
  have haction := (hclock t).2.1
  have hχη (x : M) : η x * χ x = η x := by
    by_cases hx : x ∈ tsupport η
    · rw [(hnear x hx).self_of_nhds, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have he := weighted_mass_identity (g.restrictOpen V)
    (fun x : V => η x / Real.sqrt (k (c - t) x))
    (fun x : V => χ x / k (c - t) x) (fun x : V => θ x * k (c - t) x)
    (hf.comp contMDiff_subtype_val) (hψ t)
    ((hθ.mul (k (c - t)).contMDiff).comp contMDiff_subtype_val)
    A Aχ Aφ hA hAχ hAφ (fun x => ha x) (hbψ t)
    (fun x => haφ (c - t)
      ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ x)
    (fun x => sqrt_weight_algebra (η x) (χ x) (k (c - t) x) (hp x) (hχη x))
    (F (hc.choose ⟨V, hV⟩ ⟨Z, hZ, hunit⟩ t))
  have hF : F = vectorL2MetricEquiv (q.restrictOpen V) (g.restrictOpen V)
      (FB.metricBound (c - t)
        ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) :=
    vectorL2MetricEquiv_independent _ _ _ _
  rw [hF] at he
  have hmove := multiplier_metric (q.restrictOpen V) (g.restrictOpen V)
    (FB.metricBound (c - t)
      ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
    (fun x : V => χ x / k (c - t) x) (hψ t) Aχ hAχ (hbψ t)
    (hc.choose ⟨V, hV⟩ ⟨Z, hZ, hunit⟩ t)
  rw [← hmove] at he
  rw [l2_mul_extension g V _ hf A hA ha, E.norm_map, hF]
  rw [he]
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) haction)).trans hm


omit [I.Boundaryless] in
private lemma multiplier_congr (g : SmoothRiemannianMetric I M)
    (f p : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |p x| ≤ B) (he : ∀ x, f x = p x)
    (v : TensorL2 1 0 g) : vectorL2Mul g f hf A hA ha v = vectorL2Mul g p hp B hB hb v := by
  have heq : f = p := funext he
  subst p
  exact DFunLike.congr_fun (vectorL2Mul_bounds_independent g f hf A B hA hB ha hb) v

set_option maxHeartbeats 4800000 in
-- Construct one bounded native sequence and identify all proper restrictions.
open private l2_weight_restrict from RicciFlow.Analysis.Sobolev.VectorLocalL2WeightTime in
open private vector_nested_restrict_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit in
/-- The same canonical density has an actual global weighted L2 realization at every clock. -/
theorem native_canonical_weighted_L2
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
    nativeCanonicalWeightedL2Contract (c := c) S k hT ht := by
  classical
  have hBudget := native_canonical_quotient_source_budget S hS k hk hpos hheat hT hKD hki hkm ht
  obtain ⟨F₀, _b, _hb, _hcmp⟩ :=
    exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  unfold nativeCanonicalWeightedL2Contract
  intro q O _σO Test hc Z t g
  have htime : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
  have hp : ∀ x, 0 < k (c - t) x := hpos (c - t) htime
  have hweight (V : O) := proper_inverse_sqrt (k (c - t)) hp V.val V.property
  choose A hA hψ haψ using hweight
  let ψ := fun (V : O) (x : V.val) => (Real.sqrt (k (c - t) (x : M)))⁻¹
  let hb := fun V : O => (F₀ V).metricBound (c - t)
    ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
  let F := fun V : O => vectorL2MetricEquiv (q.restrictOpen V.val) (g.restrictOpen V.val) (hb V)
  let v := fun V : O => vectorL2Mul (g.restrictOpen V.val) (ψ V) (hψ V)
    (A V) (hA V) (haψ V) (F V (hc.choose V Z t))
  let R := fun V : O => (exists_unique_native_vector_open_L2_restriction g V.val).choose
  let L := ∫ x, k c x * q.inner x (Z.val x) (Z.val x) ∂riemannianVolumeMeasure I M q
  have hL : 0 ≤ L := integral_nonneg fun x =>
    mul_nonneg (hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩) x).le
      (metric_inner_self_nonneg q x (Z.val x))
  let C : NNReal := ⟨Real.sqrt L, Real.sqrt_nonneg L⟩
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  have hcut (n : ℕ) := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
    (I := I) (K.isCompact n) isOpen_interior (K.subset_interior_succ n)
  choose η hη hcη hsη heη hηone using hcut
  let U : ℕ → O := fun n => ⟨⟨interior (K (n + 2)), isOpen_interior⟩,
    (K.isCompact (n + 2)).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact (n + 2)).isClosed)⟩
  have hcover : (⋃ n, ((U n).val : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n, K.subset_interior (by omega : n < n + 2) hn⟩
  let f := fun (n : ℕ) (x : M) => η n x / Real.sqrt (k (c - t) x)
  have hf (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (f n) :=
    (hη n).div₀ (smooth_positive_sqrt (k (c - t)) hp)
      (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  have hcf (n : ℕ) : HasCompactSupport (f n) := by
    apply (hcη n).of_isClosed_subset (isClosed_tsupport _)
    dsimp only [f]
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hbf (n : ℕ) := exists_vectorMultiplier_bounds_of_compactSupport g (f n) (hf n) (hcf n)
  choose B _D hB _hD ha _hd using hbf
  let E := fun n => (exists_unique_native_vector_open_extension g (U n).val).choose
  let s := fun n => vectorL2Mul g (f n) (hf n) (B n) (hB n) (ha n)
    (E n (F (U n) (hc.choose (U n) Z t)))
  have hsbound (n : ℕ) : ‖s n‖ ≤ (C : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    apply compact_weighted_bound S k hT ht hBudget (U n).val (U n).property
      (η (n + 1)) (η n) (hη (n + 1)) (hη n) (hcη (n + 1)) (hsη (n + 1))
      (heη n) _ Z.val Z.property.1 Z.property.2 t hp (B n) (hB n) (hf n) (ha n) (F₀ (U n))
    intro x hx
    exact (eventually_nhdsSet_iff_forall.mp (hηone (n + 1))) x
      (interior_subset (hsη n hx))
  have hlocal (V : O) : Tendsto (fun n => R V (s n)) atTop (𝓝 (v V)) := by
    obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact V.property
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hVK : (V.val : Set M) ⊆ K n := subset_closure.trans (hN.trans (K.subset hn))
    have hVU : V.val ≤ (U n).val := hVK.trans (K.subset_interior (by omega : n < n + 2))
    have hrow : (exists_unique_native_vector_open_L2_restriction q V.val).choose
        ((exists_unique_native_vector_open_extension q (U n).val).choose
          (hc.choose (U n) Z t)) = hc.choose V Z t := by
      rw [← vector_nested_restrict_extension q hVU]
      exact hc.choose_spec.2 V (U n) hVU Z t
    have heq : R V (E n (F (U n) (hc.choose (U n) Z t))) = F V (hc.choose V Z t) := by
      rw [restrict_extended_metric q g hVU (hb (U n)) (hb V), hrow]
    have hfn (x : V.val) : f n x = ψ V x := by
      have hone : η n (x : M) = 1 :=
        ((eventually_nhdsSet_iff_forall.mp (hηone n)) x (hVK x.property)).self_of_nhds
      simp only [f, ψ, hone, one_div]
    have hr := l2_weight_restrict g V.val (f n) (hf n) (B n) (hB n) (ha n)
      (E n (F (U n) (hc.choose (U n) Z t)))
    change R V (s n) = _ at hr
    rw [heq] at hr
    exact (hr.trans (multiplier_congr (g.restrictOpen V.val) _ _
      ((hf n).comp contMDiff_subtype_val) (hψ V) (B n) (A V) (hB n) (hA V)
      (fun x => ha n x) (haψ V) hfn _)).symm
  obtain ⟨W, hW, _hunique⟩ := native_global_of_local_limits g
    (fun V : O => V.val) U hcover v s C hsbound hlocal
  refine ⟨W, ⟨(Real.le_sqrt (norm_nonneg W) hL).mp hW.1, ?_⟩, ?_⟩
  · intro V qV gV ψV RV
    refine ⟨A V, hA V, hψ V, haψ V, ?_⟩
    intro FV
    have hFF : F V = vectorL2MetricEquiv qV gV
        (FV.metricBound (c - t)
          ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩) :=
      vectorL2MetricEquiv_independent _ _ _ _
    exact (hW.2 V).trans (congrArg
      (fun F' => vectorL2Mul gV ψV (hψ V) (A V) (hA V) (haψ V)
        (F' (hc.choose V Z t))) hFF)
  · intro W' hW'
    apply native_restrictions_separate g (fun n => (U n).val) hcover
    intro n
    obtain ⟨A', hA', hs', ha', hval⟩ := hW'.2 (U n)
    exact ((hval (F₀ (U n))).trans
      (multiplier_congr (g.restrictOpen (U n).val) _ _ hs' (hψ (U n)) A' (A (U n))
        hA' (hA (U n)) ha' (haψ (U n)) (fun _ => rfl) _)).trans (hW.2 (U n)).symm

end DifferentialGeometry.PDE.RicciFlow
end
