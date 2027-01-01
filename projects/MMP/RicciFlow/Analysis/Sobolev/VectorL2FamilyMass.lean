/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyForms
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassVariation
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition

/-! # Physical vector L2 mass and its reversed-time variation -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma bilin_difference_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ a b, |B a b| ≤ L * ‖a‖ * ‖b‖) (a b c d : V) :
    |B a b - B c d| ≤ L * ‖a - c‖ * ‖b‖ + L * ‖c‖ * ‖b - d‖ := by
  have he : B a b - B c d = B (a - c) b + B c (b - d) := by simp
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

private lemma continuous_bilin_of_dense {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : P → V →L[ℝ] V →L[ℝ] ℝ)
    {L : ℝ} (hb : ∀ t a b, |B t a b| ≤ L * ‖a‖ * ‖b‖)
    {s : Set V} (hs : Dense s)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Continuous (fun t => B t a b)) :
    Continuous (fun p : P × (V × V) => B p.1 p.2.1 p.2.2) := by
  have hfixed (a b : V) : Continuous (fun t => B t a b) := by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp ((hs.prod hs) (a, b))
    have ha := (continuous_fst.tendsto (a, b)).comp hlim
    have hd := (continuous_snd.tendsto (a, b)).comp hlim
    have herror : Tendsto (fun n => L * ‖(x n).1 - a‖ * ‖(x n).2‖ +
        L * ‖a‖ * ‖(x n).2 - b‖) atTop (𝓝 0) := by
      simpa using ((((tendsto_const_nhds (x := L)).mul
        (ha.sub (tendsto_const_nhds (x := a))).norm).mul hd.norm).add
        ((tendsto_const_nhds (x := L * ‖a‖)).mul
          (hd.sub (tendsto_const_nhds (x := b))).norm))
    have hu : TendstoUniformly (fun n t => B t (x n).1 (x n).2) (fun t => B t a b) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hn t
      rw [Real.dist_eq, abs_sub_comm]
      exact (bilin_difference_bound (B t) (hb t) _ _ _ _).trans_lt hn
    exact hu.continuous (Eventually.of_forall fun n => hc _ (hx n).1 _ (hx n).2).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have herror : Tendsto (fun q : P × (V × V) =>
      L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc' : Continuous (fun q : P × (V × V) =>
        L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖) := by fun_prop
    simpa using hc'.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × (V × V) => B q.1 q.2.1 q.2.2 - B q.1 p.2.1 p.2.2)
      (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun q => norm_nonneg _)
      (fun q => by simpa only [Real.norm_eq_abs] using
        bilin_difference_bound (B q.1) (hb q.1) q.2.1 q.2.2 p.2.1 p.2.2) herror
  have ht := ((hfixed p.2.1 p.2.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht

private lemma continuous_pair_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : ℝ → V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ r a b, |B r a b| ≤ L * ‖a‖ * ‖b‖)
    (hc : ∀ a b, Continuous (fun r => B r a b)) (s t : ℝ) :
    Continuous (fun p : V × V => ∫ r in s..t, B r p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let A (z : V × V) :=
    L * ‖z.1 - p.1‖ * ‖z.2‖ + L * ‖p.1‖ * ‖z.2 - p.2‖
  have he : Tendsto (fun z => A z * |t - s|) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun z => A z * |t - s|) := by dsimp [A]; fun_prop
    simpa [A] using h.continuousAt.tendsto (x := p)
  have hn (z : V × V) :
      ‖(∫ r in s..t, B r z.1 z.2) - ∫ r in s..t, B r p.1 p.2‖ ≤ A z * |t - s| := by
    rw [← intervalIntegral.integral_sub ((hc _ _).intervalIntegrable _ _)
      ((hc _ _).intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r _
    exact (by simpa only [Real.norm_eq_abs] using
      bilin_difference_bound (B r) (hb r) z.1 z.2 p.1 p.2)
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun z => norm_nonneg _) hn he)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add (tendsto_const_nhds (x := ∫ r in s..t, B r p.1 p.2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  {K : Set ℝ} {C KR KS : ℝ}
  (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
  (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
  (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)

def vectorL2FamilyMass (t : K) : TensorL2 1 0 q →L[ℝ] TensorL2 1 0 q →L[ℝ] ℝ :=
  let F := (vectorL2MetricEquiv q (g t.val) (hb t.val t.property)).toContinuousLinearMap
  (innerSL ℝ : TensorL2 1 0 (g t.val) →L[ℝ]
    TensorL2 1 0 (g t.val) →L[ℝ] ℝ).bilinearComp F F

def vectorL2FamilyMassRate (t : K) : TensorL2 1 0 q →L[ℝ] TensorL2 1 0 q →L[ℝ] ℝ :=
  let F := (vectorL2MetricEquiv q (g t.val) (hb t.val t.property)).toContinuousLinearMap
  (2 • vectorL2RicciForm (g t.val) (hR t.val t.property) +
    vectorL2ScalarForm (g t.val) (hSc t.val t.property)).bilinearComp F F

private lemma rate_apply (t : K) (a b : TensorL2 1 0 q) :
    vectorL2FamilyMassRate q g hb hR hSc t a b =
      2 * vectorL2RicciForm (g t.val) (hR t.val t.property)
        (vectorL2MetricEquiv q (g t.val) (hb t.val t.property) a)
        (vectorL2MetricEquiv q (g t.val) (hb t.val t.property) b) +
      vectorL2ScalarForm (g t.val) (hSc t.val t.property)
        (vectorL2MetricEquiv q (g t.val) (hb t.val t.property) a)
        (vectorL2MetricEquiv q (g t.val) (hb t.val t.property) b) := by
  simp [vectorL2FamilyMassRate, two_smul, two_mul]

theorem vectorL2FamilyMass_core (t : K)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    let μ := riemannianVolumeMeasure I M (g t.val)
    let a := (compactTangentTensorEquiv q U : TensorL2 1 0 q)
    let b := (compactTangentTensorEquiv q V : TensorL2 1 0 q)
    Integrable (fun x => (g t.val).inner x (U.val x) (V.val x)) μ ∧
    Integrable (fun x => 2 * ricciTensor (g t.val) x (U.val x) (V.val x) +
      metricScalarAt (g t.val) x * (g t.val).inner x (U.val x) (V.val x)) μ ∧
    vectorL2FamilyMass q g hb t a b = ∫ x, (g t.val).inner x (U.val x) (V.val x) ∂μ ∧
    vectorL2FamilyMassRate q g hb hR hSc t a b =
      ∫ x, 2 * ricciTensor (g t.val) x (U.val x) (V.val x) +
        metricScalarAt (g t.val) x * (g t.val).inner x (U.val x) (V.val x) ∂μ := by
  intro μ a b
  let F := vectorL2MetricEquiv q (g t.val) (hb t.val t.property)
  have hU := vectorL2MetricEquiv_tangent q (g t.val) (hb t.val t.property) U
  have hV := vectorL2MetricEquiv_tangent q (g t.val) (hb t.val t.property) V
  have hr := vectorL2RicciForm_core (g t.val) (hR t.val t.property) U V
  have hs := vectorL2ScalarForm_core (g t.val) (hSc t.val t.property) U V
  have hi := integrable_vectorCore_mass (g t.val)
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V
  refine ⟨hi, (hr.1.const_mul 2).add hs.1, ?_, ?_⟩
  · change ⟪F a, F b⟫_ℝ = _
    rw [hU, hV]
    exact inner_vectorCoreToTensor (g t.val)
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U V
  · rw [rate_apply]
    change 2 * vectorL2RicciForm (g t.val) (hR t.val t.property) (F a) (F b) +
      vectorL2ScalarForm (g t.val) (hSc t.val t.property) (F a) (F b) = _
    rw [hU, hV, hr.2, hs.2, integral_add (hr.1.const_mul 2) hs.1, integral_const_mul]


theorem vectorL2FamilyMass_bounds (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (t : K) (a b : TensorL2 1 0 q),
      |vectorL2FamilyMass q g hb t a b| ≤ L * ‖a‖ * ‖b‖ ∧
      |vectorL2FamilyMassRate q g hb hR hSc t a b| ≤ L * ‖a‖ * ‖b‖ ∧
      L⁻¹ * ‖a‖ ^ 2 ≤ vectorL2FamilyMass q g hb t a a ∧
      vectorL2FamilyMass q g hb t a b = vectorL2FamilyMass q g hb t b a ∧
      vectorL2FamilyMassRate q g hb hR hSc t a b =
        vectorL2FamilyMassRate q g hb hR hSc t b a := by
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) * C
  let N := |Q| + 1
  let L := max 1 ((2 * KR + KS + 1) * N ^ 2)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hQN : Q ≤ N ^ 2 := by dsimp [N]; nlinarith [le_abs_self Q, abs_nonneg Q]
  have hNL : N ^ 2 ≤ L :=
    (by nlinarith [sq_nonneg N] : N ^ 2 ≤ (2 * KR + KS + 1) * N ^ 2).trans
      (le_max_right _ _)
  have hRL : (2 * KR + KS) * N ^ 2 ≤ L :=
    (by nlinarith [sq_nonneg N] : (2 * KR + KS) * N ^ 2 ≤
      (2 * KR + KS + 1) * N ^ 2).trans (le_max_right _ _)
  have hLn : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L, le_max_left _ _, fun t a b => ?_⟩
  let F := vectorL2MetricEquiv q (g t.val) (hb t.val t.property)
  have hn (z : TensorL2 1 0 q) : ‖F z‖ ≤ N * ‖z‖ := by
    have hh := (vectorL2MetricEquiv_norm_sq_le q (g t.val) (hb t.val t.property)).1 z
    have hq := mul_le_mul_of_nonneg_right hQN (sq_nonneg ‖z‖)
    have hz : 0 ≤ N * ‖z‖ := mul_nonneg hN (norm_nonneg _)
    change ‖F z‖ ^ 2 ≤ Q * ‖z‖ ^ 2 at hh
    nlinarith only [hh, hq, hz, norm_nonneg (F z)]
  have hp : ‖F a‖ * ‖F b‖ ≤ N ^ 2 * ‖a‖ * ‖b‖ := by
    calc
      _ ≤ (N * ‖a‖) * (N * ‖b‖) :=
        mul_le_mul (hn a) (hn b) (norm_nonneg _) (mul_nonneg hN (norm_nonneg _))
      _ = _ := by ring
  have hm : |vectorL2FamilyMass q g hb t a b| ≤ L * ‖a‖ * ‖b‖ := by
    change |⟪F a, F b⟫_ℝ| ≤ _
    exact (abs_real_inner_le_norm _ _).trans (hp.trans (by gcongr))
  have hr := vectorL2RicciForm_bound (g t.val) (hR t.val t.property) (F a) (F b)
  have hs := vectorL2ScalarForm_bound (g t.val) (hSc t.val t.property) (F a) (F b)
  have hrate : |vectorL2FamilyMassRate q g hb hR hSc t a b| ≤ L * ‖a‖ * ‖b‖ := by
    rw [rate_apply]
    change |2 * vectorL2RicciForm (g t.val) (hR t.val t.property) (F a) (F b) +
      vectorL2ScalarForm (g t.val) (hSc t.val t.property) (F a) (F b)| ≤ _
    calc
      _ ≤ 2 * |vectorL2RicciForm (g t.val) (hR t.val t.property) (F a) (F b)| +
        |vectorL2ScalarForm (g t.val) (hSc t.val t.property) (F a) (F b)| := by
          simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
            using abs_add_le (2 * vectorL2RicciForm (g t.val) (hR t.val t.property) (F a) (F b))
              (vectorL2ScalarForm (g t.val) (hSc t.val t.property) (F a) (F b))
      _ ≤ (2 * KR + KS) * (‖F a‖ * ‖F b‖) := by nlinarith [hr, hs]
      _ ≤ (2 * KR + KS) * (N ^ 2 * ‖a‖ * ‖b‖) := by gcongr
      _ ≤ L * ‖a‖ * ‖b‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hRL
          (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
  refine ⟨hm, hrate, ?_, ?_, ?_⟩
  · change L⁻¹ * ‖a‖ ^ 2 ≤ ⟪F a, F a⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    apply (inv_mul_le_iff₀ hLn).mpr
    have hh := (vectorL2MetricEquiv_norm_sq_le q (g t.val) (hb t.val t.property)).2 (F a)
    change ‖F.symm (F a)‖ ^ 2 ≤ Q * ‖F a‖ ^ 2 at hh
    rw [F.symm_apply_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hQN.trans hNL) (sq_nonneg _))
  · change ⟪F a, F b⟫_ℝ = ⟪F b, F a⟫_ℝ
    exact real_inner_comm _ _
  · rw [rate_apply, rate_apply]
    change 2 * vectorL2RicciForm (g t.val) (hR t.val t.property) (F a) (F b) +
        vectorL2ScalarForm (g t.val) (hSc t.val t.property) (F a) (F b) =
      2 * vectorL2RicciForm (g t.val) (hR t.val t.property) (F b) (F a) +
        vectorL2ScalarForm (g t.val) (hSc t.val t.property) (F b) (F a)
    rw [vectorL2RicciForm_symm _ _ (F a) (F b), vectorL2ScalarForm_symm _ _ (F a) (F b)]


theorem vectorL2FamilyMass_h1 {B : ℝ}
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (t : K) (a b : TensorH1Compl q 1 0) :
    vectorL2FamilyMass q g hb t (TensorH1ComplToTensorL2 q 1 0 a)
      (TensorH1ComplToTensorL2 q 1 0 b) = vectorMetricFamilyMass q g hb hA t a b := by
  have he (z : TensorH1Compl q 1 0) := congrArg (fun L => L z)
    (vectorH1MetricEquiv_toL2 q (g t.val) (hb t.val t.property) (hA t.val t.property))
  change ⟪vectorL2MetricEquiv q (g t.val) (hb t.val t.property)
      (TensorH1ComplToTensorL2 q 1 0 a),
    vectorL2MetricEquiv q (g t.val) (hb t.val t.property)
      (TensorH1ComplToTensorL2 q 1 0 b)⟫_ℝ = _
  change ∀ z, TensorH1ComplToTensorL2 (g t.val) 1 0
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property) z) =
    vectorL2MetricEquiv q (g t.val) (hb t.val t.property)
      (TensorH1ComplToTensorL2 q 1 0 z) at he
  rw [← he a, ← he b]
  rfl


theorem vectorL2FamilyMass_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    Continuous (fun p : K × (TensorL2 1 0 q × TensorL2 1 0 q) =>
      vectorL2FamilyMass q g hb p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorL2 1 0 q × TensorL2 1 0 q) =>
      vectorL2FamilyMassRate q g hb hR hSc p.1 p.2.1 p.2.2) := by
  let Cc := compactlySupportedSmoothTangentSections I M
  let core (U : Cc) := (compactTangentTensorEquiv q U : TensorL2 1 0 q)
  have hc (U V : Cc) :
      Continuous (fun t => vectorL2FamilyMass q g hb t (core U) (core V)) ∧
      Continuous (fun t => vectorL2FamilyMassRate q g hb hR hSc t (core U) (core V)) := by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let G : MetricConnectionFamilyOn (I := I) (M := M) D := {
      metric := g
      connection := fun t =>
        DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t =>
        DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
          (g t) }
    have hm : ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2 (U.val p.2) (V.val p.2))
        (D.regular ×ˢ (univ : Set M)) := by
      intro p hp
      exact (hg.pairSmoothAt (x := p.2)
        (D.regular_isOpen.mem_nhds hp.1) ![U.val, V.val]).continuousAt.continuousWithinAt
    have hr := ((hg.ricciPair_continuousOn U.val V.val).const_mul 2).add
      (hg.metricScalar_continuousOn.mul hm)
    have hmi := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (hg.chartGramMatrix_continuousOn (G := G) hKD)
      (fun t x => (g t).inner x (U.val x) (V.val x))
      (hm.mono (prod_mono hKD Subset.rfl)) (compactlySupportedSmoothTangentSections_support U)
      (fun t _ x hx => by
        have hz : U.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
        rw [hz, ((g t).inner x).map_zero₂])
    have hri := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (hg.chartGramMatrix_continuousOn (G := G) hKD)
      (fun t x => 2 * ricciTensor (g t) x (U.val x) (V.val x) +
        metricScalarAt (g t) x * (g t).inner x (U.val x) (V.val x))
      (hr.mono (prod_mono hKD Subset.rfl)) (compactlySupportedSmoothTangentSections_support U)
      (fun t _ x hx => by
        have hz : U.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
        rw [hz]
        simp only [ContinuousLinearMap.map_zero₂, mul_zero, add_zero])
    have he (t : K) := vectorL2FamilyMass_core q g hb hR hSc t U V
    exact ⟨(hmi.comp_continuous continuous_subtype_val (fun t : K => t.property)).congr
        (fun t => (he t).2.2.1.symm),
      (hri.comp_continuous continuous_subtype_val (fun t : K => t.property)).congr
        (fun t => (he t).2.2.2.symm)⟩
  obtain ⟨L, _, hL⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  have hd : Dense (Set.range core) := denseRange_compactTangentTensorL2 q
  refine ⟨?_, ?_⟩
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).1) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).1
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).2.1) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma derivative_of_ftc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {lo hi : ℝ} (hlt : lo < hi)
    (J R : Icc lo hi → Y) (hR : Continuous R)
    (hftc : ∀ (s t : Icc lo hi), J t - J s = ∫ r in (s : ℝ)..(t : ℝ), R (projIcc lo hi hlt.le r))
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    HasDerivWithinAt (fun r => J (projIcc lo hi hlt.le r)) (R ⟨t,ht⟩) (Icc lo hi) t := by
  have hc := hR.comp (continuous_projIcc (h := hlt.le))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable lo t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (J ⟨lo,left_mem_Icc.mpr hlt.le⟩)
  simp only [Function.comp_apply,projIcc_of_mem hlt.le ht] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro r hr
  rw [projIcc_of_mem hlt.le hr]
  have he := hftc ⟨lo,left_mem_Icc.mpr hlt.le⟩ ⟨r,hr⟩
  exact (eq_add_of_sub_eq he).trans (add_comm _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

theorem reversed_vectorL2FamilyMass_variation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let J := vectorL2FamilyMass q g hb
    let R := vectorL2FamilyMassRate q g hb hR hSc
    (∀ (a b : TensorL2 1 0 q) (s t : Icc (0 : ℝ) T),
      J t a b - J s a b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) a b) ∧
    (∀ (a b : TensorL2 1 0 q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (pt r) a b) (R ⟨t, ht⟩ a b) (Icc 0 T) t) ∧
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (s t : Icc (0 : ℝ) T),
      ‖J t - J s‖ ≤ L * |(t : ℝ) - (s : ℝ)|
 := by
  intro q g pt J R
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  have hc := vectorL2FamilyMass_continuous q g hb hR hSc hg hreg hKR hKS
  obtain ⟨L, hL, hB⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  have hpt : Continuous pt := continuous_projIcc (h := hT.le)
  have hpair (a b : TensorL2 1 0 q) : Continuous (fun r => R (pt r) a b) := by
    have hh := hc.2.comp (hpt.prodMk (continuous_const (y := (a, b))))
    exact hh
  let Cc := compactlySupportedSmoothTangentSections I M
  let core (U : Cc) := (compactTangentTensorEquiv q U : TensorL2 1 0 q)
  have hcore (U V : Cc) (s t : Icc (0 : ℝ) T) :
      J t (core U) (core V) - J s (core U) (core V) =
        ∫ r in (s : ℝ)..(t : ℝ), R (pt r) (core U) (core V) := by
    let F (r : ℝ) := ∫ x, (g r).inner x (U.val x) (V.val x)
      ∂riemannianVolumeMeasure I M (g r)
    have hd (r : ℝ) (hr : r ∈ uIcc (s : ℝ) (t : ℝ)) :
        HasDerivAt F (R (pt r) (core U) (core V)) r := by
      have hr' : r ∈ Icc (0 : ℝ) T := (uIcc_subset_Icc s.property t.property) hr
      have hh := (hasDerivAt_vectorL2Pairing S hS U.val V.val
        (compactlySupportedSmoothTangentSections_support U) (hreg r hr')).scomp r
        ((hasDerivAt_const r c).sub (hasDerivAt_id r))
      change HasDerivAt F _ r at hh
      apply hh.congr_deriv
      simp only [zero_sub, neg_smul, one_smul]
      rw [show pt r = ⟨r, hr'⟩ from projIcc_of_mem hT.le hr']
      rw [(vectorL2FamilyMass_core q g hb hR hSc ⟨r, hr'⟩ U V).2.2.2,
        ← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [g]
      ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hpair (core U) (core V)).intervalIntegrable s t)
    rw [(vectorL2FamilyMass_core q g hb hR hSc t U V).2.2.1,
      (vectorL2FamilyMass_core q g hb hR hSc s U V).2.2.1]
    exact he.symm
  have hftc (a b : TensorL2 1 0 q) (s t : Icc (0 : ℝ) T) :
      J t a b - J s a b = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) a b := by
    have hi := continuous_pair_integral (fun r => R (pt r))
      (fun r a b => (hB (pt r) a b).2.1) hpair (s : ℝ) (t : ℝ)
    have hd : Dense (Set.range core) := denseRange_compactTangentTensorL2 q
    have hclosed : IsClosed {p : TensorL2 1 0 q × TensorL2 1 0 q |
        J t p.1 p.2 - J s p.1 p.2 = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) p.1 p.2} :=
      isClosed_eq (by fun_prop) hi
    refine (hd.prod hd).induction
      (P := fun p => J t p.1 p.2 - J s p.1 p.2 =
        ∫ r in (s : ℝ)..(t : ℝ), R (pt r) p.1 p.2) ?_ hclosed (a, b)
    rintro ⟨a, b⟩ ⟨⟨U, rfl⟩, ⟨V, rfl⟩⟩
    exact hcore U V s t
  refine ⟨hftc, ?_, L, hL, ?_⟩
  · intro a b t ht
    have hrc : Continuous (fun t => R t a b) := by
      have hh := hc.2.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
        (continuous_const (y := (a, b))))
      exact hh
    exact derivative_of_ftc hT (fun t => J t a b) (fun t => R t a b) hrc (hftc a b) t ht
  · intro s t
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg (zero_le_one.trans hL)
      (abs_nonneg _))
    intro a b
    change ‖J t a b - J s a b‖ ≤ _
    rw [hftc]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r => R (pt r) a b) (C := L * ‖a‖ * ‖b‖)
      (a := (s : ℝ)) (b := (t : ℝ))
      (fun r _ => by simpa only [Real.norm_eq_abs] using (hB (pt r) a b).2.1)
    convert hh using 1; ring

end DifferentialGeometry.PDE.RicciFlow
