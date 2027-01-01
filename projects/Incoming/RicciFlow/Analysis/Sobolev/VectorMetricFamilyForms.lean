/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorAdjointForm
import RicciFlow.Geometry.Measure.VectorDirichletForm
import RicciFlow.Geometry.Measure.VectorGalerkinMass

/-! # Actual moving vector forms on one native reference H1 carrier -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  {K : Set ℝ} {C B KR KS : ℝ}
  (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
  (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
  (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
  (hS : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)

def vectorMetricFamilyMass (t : K) :
    TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  let F := (vectorH1MetricEquiv q (g t.val) (hb t.val t.property)
    (hA t.val t.property)).toContinuousLinearMap
  let j := (TensorH1ComplToTensorL2 (g t.val) 1 0).comp F
  (innerSL ℝ : TensorL2 1 0 (g t.val) →L[ℝ]
    TensorL2 1 0 (g t.val) →L[ℝ] ℝ).bilinearComp j j

def vectorMetricFamilyEnergy (t : K) :
    TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  let F := (vectorH1MetricEquiv q (g t.val) (hb t.val t.property)
    (hA t.val t.property)).toContinuousLinearMap
  (vectorH1Energy (g t.val)).bilinearComp F F

def vectorMetricFamilyAdjoint (t : K) :
    TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  let F := (vectorH1MetricEquiv q (g t.val) (hb t.val t.property)
    (hA t.val t.property)).toContinuousLinearMap
  (vectorH1AdjointForm (g t.val) (hR t.val t.property)
    (hS t.val t.property)).bilinearComp F F

private lemma mass_norm_le (m : SmoothRiemannianMetric I M) (a : TensorH1Compl m 1 0) :
    ‖TensorH1ComplToTensorL2 m 1 0 a‖ ≤ ‖a‖ := by
  refine UniformSpace.Completion.induction_on a (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro S
  rw [UniformSpace.Completion.norm_coe]
  change ‖TensorH1ComplToTensorL2 m 1 0 (smoothToTensorH1Compl m 1 0 S)‖ ≤ ‖S‖
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

theorem vectorMetricFamilyForms_bound (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (t : K) (a b : TensorH1Compl q 1 0),
      |vectorMetricFamilyMass q g hb hA t a b| ≤ L * ‖a‖ * ‖b‖ ∧
      |vectorMetricFamilyEnergy q g hb hA t a b| ≤ L * ‖a‖ * ‖b‖ ∧
      |vectorMetricFamilyAdjoint q g hb hA hR hS t a b| ≤ L * ‖a‖ * ‖b‖ := by
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  let P := (Q + 1) ^ 2
  let L := max 1 ((1 + KR + KS) * P)
  refine ⟨L, le_max_left _ _, fun t a b => ?_⟩
  have hC : 0 ≤ C := zero_le_one.trans (hb t.val t.property).1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let F := vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
  have hN (z : TensorH1Compl q 1 0) : ‖F z‖ ≤ (Q + 1) * ‖z‖ := by
    have hz := (vectorH1MetricEquiv_norm_sq_le q (g t.val)
      (hb t.val t.property) (hA t.val t.property)).1 z
    change ‖F z‖ ^ 2 ≤ Q * ‖z‖ ^ 2 at hz
    have hh : Q ≤ (Q + 1) ^ 2 := by nlinarith [sq_nonneg Q]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hz.trans (by simpa only [mul_pow] using
      mul_le_mul_of_nonneg_right hh (sq_nonneg ‖z‖))
  have hp : ‖F a‖ * ‖F b‖ ≤ P * ‖a‖ * ‖b‖ := by
    have hh := mul_le_mul (hN a) (hN b) (norm_nonneg _) (by positivity)
    dsimp only [P]
    nlinarith only [hh]
  have hPL : P ≤ L := by
    have hh : P ≤ (1 + KR + KS) * P := by dsimp [P]; nlinarith [sq_nonneg (Q + 1)]
    exact hh.trans (le_max_right _ _)
  have hpL : ‖F a‖ * ‖F b‖ ≤ L * ‖a‖ * ‖b‖ := hp.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPL (norm_nonneg _))
      (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · change |⟪TensorH1ComplToTensorL2 (g t.val) 1 0 (F a),
      TensorH1ComplToTensorL2 (g t.val) 1 0 (F b)⟫_ℝ| ≤ _
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (mass_norm_le _ _) (mass_norm_le _ _) (norm_nonneg _) (norm_nonneg _))
        |>.trans hpL)
  · exact (vectorH1Energy_bound (g t.val) (F a) (F b)).trans hpL
  · have hh := vectorH1AdjointForm_bound (g t.val) hKR hKS
      (hR t.val t.property) (hS t.val t.property) (F a) (F b)
    apply hh.trans
    calc
      (1 + KR + KS) * ‖F a‖ * ‖F b‖ ≤
          (1 + KR + KS) * (P * ‖a‖ * ‖b‖) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ L * ‖a‖ * ‖b‖ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 ((1 + KR + KS) * P))
            (norm_nonneg a)) (norm_nonneg b)

theorem vectorMetricFamilyForms_finite
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (t : K) (u v : V) :
    let a := smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u)
    let b := smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v)
    vectorMetricFamilyMass q g hb hA t a b = vectorGalerkinMass (g t.val) J hJ u v ∧
    vectorMetricFamilyEnergy q g hb hA t a b = vectorDirichletForm (g t.val) J hJ u v ∧
    vectorMetricFamilyAdjoint q g hb hA hR hS t a b = vectorAdjointForm (g t.val) J hJ u v := by
  dsimp only
  have htransport (z : V) :
      vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ z)) =
      smoothToTensorH1Compl (g t.val) 1 0 (vectorCoreToTensorH1 (g t.val) J hJ z) :=
    vectorH1MetricEquiv_core q (g t.val) (hb t.val t.property) (hA t.val t.property) _
  constructor
  · change ⟪TensorH1ComplToTensorL2 (g t.val) 1 0
        (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
          (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u))),
      TensorH1ComplToTensorL2 (g t.val) 1 0
        (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
          (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v)))⟫_ℝ = _
    rw [htransport, htransport, TensorH1ComplToTensorL2_vectorCoreToTensorH1,
      TensorH1ComplToTensorL2_vectorCoreToTensorH1, inner_vectorCoreToTensor]
    rfl
  constructor
  · change vectorH1Energy (g t.val)
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u)))
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v))) = _
    rw [htransport, htransport]
    exact (vectorH1Energy_core (g t.val) J hJ u v).2
  · change vectorH1AdjointForm (g t.val) (hR t.val t.property) (hS t.val t.property)
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u)))
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v))) = _
    rw [htransport, htransport]
    exact vectorH1AdjointForm_finite (g t.val) (hR t.val t.property)
      (hS t.val t.property) J hJ u v


theorem vectorMetricFamilyForms_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyMass q g hb hA p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyEnergy q g hb hA p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyAdjoint q g hb hA hR hS p.1 p.2.1 p.2.2) := by
  let Cc := compactlySupportedSmoothTangentSections I M
  let core (U : Cc) := smoothToTensorH1Compl q 1 0
    (vectorCoreToTensorH1 q Cc.subtype compactlySupportedSmoothTangentSections_support U)
  have hc (U V : Cc) :
      Continuous (fun t => vectorMetricFamilyMass q g hb hA t (core U) (core V)) ∧
      Continuous (fun t => vectorMetricFamilyEnergy q g hb hA t (core U) (core V)) ∧
      Continuous (fun t => vectorMetricFamilyAdjoint q g hb hA hR hS t (core U) (core V)) := by
    let A : ℝ × ℝ →ₗ[ℝ] Cc :=
      (LinearMap.fst ℝ ℝ ℝ).smulRight U + (LinearMap.snd ℝ ℝ ℝ).smulRight V
    let J := Cc.subtype.comp A
    have hJ (p : ℝ × ℝ) : HasCompactSupport (J p : ∀ x, TangentSpace I x) :=
      (A p).property
    have hcoreU : smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (1, 0)) =
        core U := by
          congr 1
          apply SmoothCcTensorH1.ext
          apply SmoothCcTensor.ext
          change covectorEvaluationField (J _) = covectorEvaluationField _
          congr 1
          simp [J, A]
    have hcoreV : smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (0, 1)) =
        core V := by
          congr 1
          apply SmoothCcTensorH1.ext
          apply SmoothCcTensor.ext
          change covectorEvaluationField (J _) = covectorEvaluationField _
          congr 1
          simp [J, A]
    have he (t : K) := vectorMetricFamilyForms_finite q g hb hA hR hS J hJ t (1, 0) (0, 1)
    dsimp only at he
    simp only [hcoreU, hcoreV] at he
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let G : MetricConnectionFamilyOn (I := I) (M := M) D := {
      metric := g
      connection := fun t =>
        DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t =>
        DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
          (g t) }
    have hm := vectorGalerkinMass_continuousOn (G := G) hg hKD J hJ
    have hd := vectorDirichletForm_continuousOn hg hKD J hJ
    have ha := vectorAdjointForm_continuousOn hg hKD J hJ
    refine ⟨?_, ?_, ?_⟩
    · have hh := ((hm.clm_apply (continuousOn_const (c := (1, 0)))).clm_apply
        (continuousOn_const (c := (0, 1)))).comp_continuous
        continuous_subtype_val (fun t : K => t.property)
      exact hh.congr (fun t => (he t).1.symm)
    · have hh := ((hd.clm_apply (continuousOn_const (c := (1, 0)))).clm_apply
        (continuousOn_const (c := (0, 1)))).comp_continuous
        continuous_subtype_val (fun t : K => t.property)
      exact hh.congr (fun t => (he t).2.1.symm)
    · have hh := ((ha.clm_apply (continuousOn_const (c := (1, 0)))).clm_apply
        (continuousOn_const (c := (0, 1)))).comp_continuous
        continuous_subtype_val (fun t : K => t.property)
      exact hh.congr (fun t => (he t).2.2.symm)
  obtain ⟨L, _, hL⟩ := vectorMetricFamilyForms_bound q g hb hA hR hS hKR hKS
  have hd : Dense (Set.range core) := denseRange_compactTangentTensorH1 q
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).1) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).1
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).2.1) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).2.1
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).2.2) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).2.2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
