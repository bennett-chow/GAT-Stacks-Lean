/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingVectorIdealTest
import RicciFlow.Analysis.Sobolev.ScalarH1Lattice
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian

/-! # Moving native positive-excess tests and mass secants -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma positive_product (a : ℝ) : a * max a 0 = (max a 0) ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]; ring
  · rw [max_eq_right (le_of_not_ge ha)]; ring

private lemma positive_secant (a b : ℝ) :
    2 * ((b - a) * max a 0) ≤ (max b 0) ^ 2 - (max a 0) ^ 2 := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [max_eq_left ha, max_eq_left hb]
    nlinarith [sq_nonneg (b - a)]
  · rw [max_eq_left ha, max_eq_right (le_of_not_ge hb)]
    nlinarith
  · rw [max_eq_right (le_of_not_ge ha), max_eq_left hb]
    nlinarith [sq_nonneg b]
  · rw [max_eq_right (le_of_not_ge ha), max_eq_right (le_of_not_ge hb)]
    norm_num

private lemma lp_positive_cross {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : Lp ℝ 2 μ) : ⟪f, Lp.posPart f⟫_ℝ = ‖Lp.posPart f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart f] with x hx
  simp only [Real.inner_apply, hx]
  nlinarith [positive_product (f x)]

private lemma lp_positive_secant {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f h : Lp ℝ 2 μ) :
    2 * (⟪h, Lp.posPart f⟫_ℝ - ⟪f, Lp.posPart f⟫_ℝ) ≤
      ‖Lp.posPart h‖ ^ 2 - ‖Lp.posPart f‖ ^ 2 := by
  have hi (a b : Lp ℝ 2 μ) := L2.integrable_inner (𝕜 := ℝ) a b
  have hle : (∫ x, 2 * (⟪h x, Lp.posPart f x⟫_ℝ - ⟪f x, Lp.posPart f x⟫_ℝ) ∂μ) ≤
      ∫ x, ⟪Lp.posPart h x, Lp.posPart h x⟫_ℝ - ⟪Lp.posPart f x, Lp.posPart f x⟫_ℝ ∂μ := by
    apply integral_mono_ae (((hi h _).sub (hi f _)).const_mul 2) ((hi _ _).sub (hi _ _))
    filter_upwards [Lp.coeFn_posPart f, Lp.coeFn_posPart h] with x hf hh
    simp only [Pi.sub_apply, Real.inner_apply, hf, hh]
    nlinarith [positive_secant (f x) (h x)]
  rw [integral_const_mul, integral_sub (hi h _) (hi f _), integral_sub (hi _ _) (hi _ _)] at hle
  change 2 * (⟪h, Lp.posPart f⟫_ℝ - ⟪f, Lp.posPart f⟫_ℝ) ≤
    ⟪Lp.posPart h, Lp.posPart h⟫_ℝ - ⟪Lp.posPart f, Lp.posPart f⟫_ℝ at hle
  simpa only [real_inner_self_eq_norm_sq] using hle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma scalar_pos_l2 (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1PosPart q a) = Lp.posPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1PosPart_scalar q a).trans (Lp.coeFn_posPart _).symm)

private lemma scalar_pos_measurable (q : SmoothRiemannianMetric I M) :
    @Measurable _ _ (borel _) (borel _) (scalarH1PosPart q) := by
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  apply ((scalarH1ToL2 q).continuous.measurableEmbedding
    (scalarH1ToL2_injective q)).measurable_comp_iff.mp
  have hc := Lp.continuous_posPart.comp (scalarH1ToL2 q).continuous
  have he : (scalarH1ToL2 q) ∘ (scalarH1PosPart q) =
      Lp.posPart ∘ (scalarH1ToL2 q) := funext (scalar_pos_l2 q)
  rw [he]
  exact hc.measurable

private lemma pos_transport (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0) :
    scalarH1MetricEquiv q r hb (scalarH1PosPart q a) =
      scalarH1PosPart r (scalarH1MetricEquiv q r hb a) := by
  apply scalarH1ToL2_injective r
  apply Lp.ext
  have hac : (riemannianVolumeMeasure I M r).AbsolutelyContinuous
      (riemannianVolumeMeasure I M q) :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q r
      (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))
  filter_upwards [(scalarH1MetricEquiv_ae q r hb (scalarH1PosPart q a)).2,
    (scalarH1MetricEquiv_ae q r hb a).2, hac.ae_eq (scalarH1PosPart_scalar q a),
    scalarH1PosPart_scalar r (scalarH1MetricEquiv q r hb a)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄, h₂]

private lemma pos_energy (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarMinimalEnergy q a (scalarH1PosPart q a) =
      scalarMinimalEnergy q (scalarH1PosPart q a) (scalarH1PosPart q a) := by
  have hinner : ⟪a, scalarH1PosPart q a⟫_ℝ = ‖scalarH1PosPart q a‖ ^ 2 := by
    calc
      _ = ⟪scalarH1PosPart q a - scalarH1NegPart q a, scalarH1PosPart q a⟫_ℝ :=
        congrArg (fun b => ⟪b, scalarH1PosPart q a⟫_ℝ) (scalarH1Parts_sub q a)
      _ = _ := by
        rw [inner_sub_left, real_inner_comm (scalarH1PosPart q a) (scalarH1NegPart q a),
          scalarH1Parts_inner,
          real_inner_self_eq_norm_sq, sub_zero]
  change ⟪a, scalarH1PosPart q a⟫_ℝ -
    ⟪scalarH1ToL2 q a, scalarH1ToL2 q (scalarH1PosPart q a)⟫_ℝ =
    ⟪scalarH1PosPart q a, scalarH1PosPart q a⟫_ℝ -
    ⟪scalarH1ToL2 q (scalarH1PosPart q a), scalarH1ToL2 q (scalarH1PosPart q a)⟫_ℝ
  rw [hinner, scalar_pos_l2, lp_positive_cross, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

omit [I.Boundaryless] in
private lemma physical_properties (q : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor q 1 0,
      N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
        (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
          (reconstructVectorField q S x)))) :
    ∀ u, ‖N u‖ = ‖u‖ ∧ ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ N u x := by
  obtain ⟨N₀, h₀, _⟩ := VectorPhysicalNorm.exists_unique_physical_vector_norm q
  have he : N = N₀ := by
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous h₀.1.continuous
    funext S
    exact Lp.ext ((hNc S).trans (h₀.2.1 S).symm)
  rw [he]
  exact h₀.2.2.1

omit [I.Boundaryless] in
private lemma physical_cauchy (q : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hN : LipschitzWith 1 N) (hn : ∀ u, ‖N u‖ = ‖u‖) (u v : TensorL2 1 0 q) :
    ⟪u, v⟫_ℝ ≤ ⟪N u, N v⟫_ℝ := by
  have hd := hN.dist_le_mul u v
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hd
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd
  rw [norm_sub_sq_real, norm_sub_sq_real, hn, hn] at hs
  linarith

private lemma moving_pos_pairings
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a : TensorH1Compl q 0 0) :
    scalarMetricFamilyMass q g hb t a (scalarH1PosPart q a) =
      scalarMetricFamilyMass q g hb t (scalarH1PosPart q a) (scalarH1PosPart q a) ∧
    scalarMetricFamilyEnergy q g hb t a (scalarH1PosPart q a) =
      scalarMetricFamilyEnergy q g hb t (scalarH1PosPart q a) (scalarH1PosPart q a) := by
  let T := scalarH1MetricEquiv q (g t) (hb t t.property)
  constructor
  · change ⟪scalarH1ToL2 (g t) (T a), scalarH1ToL2 (g t) (T (scalarH1PosPart q a))⟫_ℝ =
      ⟪scalarH1ToL2 (g t) (T (scalarH1PosPart q a)),
        scalarH1ToL2 (g t) (T (scalarH1PosPart q a))⟫_ℝ
    rw [pos_transport q (g t) (hb t t.property), scalar_pos_l2, lp_positive_cross,
      real_inner_self_eq_norm_sq]
  · change scalarMinimalEnergy (g t) (T a) (T (scalarH1PosPart q a)) =
      scalarMinimalEnergy (g t) (T (scalarH1PosPart q a)) (T (scalarH1PosPart q a))
    rw [pos_transport q (g t) (hb t t.property)]
    exact pos_energy (g t) (T a)

private lemma moving_pos_secant
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    2 * (scalarMetricFamilyMass q g hb t b (scalarH1PosPart q a) -
      scalarMetricFamilyMass q g hb t a (scalarH1PosPart q a)) ≤
        scalarMetricFamilyMass q g hb t (scalarH1PosPart q b) (scalarH1PosPart q b) -
          scalarMetricFamilyMass q g hb t (scalarH1PosPart q a) (scalarH1PosPart q a) := by
  let T := scalarH1MetricEquiv q (g t) (hb t t.property)
  change 2 * (⟪scalarH1ToL2 (g t) (T b), scalarH1ToL2 (g t) (T (scalarH1PosPart q a))⟫_ℝ -
    ⟪scalarH1ToL2 (g t) (T a), scalarH1ToL2 (g t) (T (scalarH1PosPart q a))⟫_ℝ) ≤
      ⟪scalarH1ToL2 (g t) (T (scalarH1PosPart q b)),
        scalarH1ToL2 (g t) (T (scalarH1PosPart q b))⟫_ℝ -
      ⟪scalarH1ToL2 (g t) (T (scalarH1PosPart q a)),
        scalarH1ToL2 (g t) (T (scalarH1PosPart q a))⟫_ℝ
  rw [pos_transport q (g t) (hb t t.property), pos_transport q (g t) (hb t t.property),
    scalar_pos_l2, scalar_pos_l2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact lp_positive_secant _ _ _

private theorem excess_identities
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hN : ∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x))))
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)))
    (t : K) (a w : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hw : L (t, w) = scalarH1PosPart q (L (t, a) - k))
    (hm : vectorMetricFamilyMass q g hb hA t a w =
      scalarMetricFamilyMass q g hb t (L (t, a)) (scalarH1PosPart q (L (t, a) - k)))
    (he : scalarMetricFamilyEnergy q g hb t (L (t, a)) (scalarH1PosPart q (L (t, a) - k)) ≤
      vectorMetricFamilyEnergy q g hb hA t a w) :
    let b := scalarH1PosPart q (L (t, a) - k)
    vectorMetricFamilyMass q g hb hA t a w - scalarMetricFamilyMass q g hb t k b =
      scalarMetricFamilyMass q g hb t b b ∧
    scalarMetricFamilyEnergy q g hb t b b ≤
      vectorMetricFamilyEnergy q g hb hA t a w - scalarMetricFamilyEnergy q g hb t k b ∧
    ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
      let b' := scalarH1PosPart q (L (t, a') - k')
      2 * (vectorMetricFamilyMass q g hb hA t (a' - a) w -
        scalarMetricFamilyMass q g hb t (k' - k) b) ≤
          scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b := by
  intro b
  have hp := moving_pos_pairings q g hb t (L (t, a) - k)
  change scalarMetricFamilyMass q g hb t (L (t, a) - k) b =
      scalarMetricFamilyMass q g hb t b b ∧
    scalarMetricFamilyEnergy q g hb t (L (t, a) - k) b =
      scalarMetricFamilyEnergy q g hb t b b at hp
  simp only [map_sub, sub_apply] at hp
  refine ⟨by linarith only [hm, hp.1], by linarith only [he, hp.2], ?_⟩
  intro a' k' b'
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let T := scalarH1MetricEquiv q (g t) (hb t t.property)
  have hcs : vectorMetricFamilyMass q g hb hA t a' w ≤
      scalarMetricFamilyMass q g hb t (L (t, a')) b := by
    have hn := physical_properties (g t) (N t) (hN t).1 (hN t).2
    have hh := physical_cauchy (g t) (N t) (hN t).1 (fun u => (hn u).1)
      (TensorH1ComplToTensorL2 (g t) 1 0 (F a')) (TensorH1ComplToTensorL2 (g t) 1 0 (F w))
    rw [← hL t a', ← hL t w, hw] at hh
    exact hh
  have hs := moving_pos_secant q g hb t (L (t, a) - k) (L (t, a') - k')
  change 2 * (scalarMetricFamilyMass q g hb t (L (t, a') - k') b -
    scalarMetricFamilyMass q g hb t (L (t, a) - k) b) ≤
      scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b at hs
  simp only [map_sub, sub_apply] at hs ⊢
  linarith only [hcs, hm, hs]

private lemma transported_nonnegative (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M r,
      0 ≤ scalarH1ToL2 r (scalarH1MetricEquiv q r hb a) x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q a x := by
  have hs := metricUniformEquivalentOn_symm hb
  have hac : (riemannianVolumeMeasure I M q).AbsolutelyContinuous
      (riemannianVolumeMeasure I M r) :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le r q
      (zero_lt_one.trans_le hs.1) (fun x v => (hs.2 x (mem_univ x) v).2))
  filter_upwards [hac.ae_le ha, (scalarH1MetricEquiv_ae q r hb a).1] with x hx he
  rw [he] at hx
  exact hx

private lemma excess_admissible (q : SmoothRiemannianMetric I M) (a k : TensorH1Compl q 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q a x)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ scalarH1ToL2 q (scalarH1PosPart q (a - k)) x ∧
        scalarH1ToL2 q (scalarH1PosPart q (a - k)) x ≤ scalarH1ToL2 q a x := by
  have hp := scalarH1PosPart_scalar q (a - k)
  rw [map_sub] at hp
  filter_upwards [ha, hk, hp, Lp.coeFn_sub (scalarH1ToL2 q a) (scalarH1ToL2 q k)]
    with x hax hkx hpx hsx
  rw [hpx, hsx]
  exact ⟨le_max_right _ _, max_le (sub_le_self _ hkx) hax⟩

/-- Actual positive-excess tests have sharp energy coercivity and moving mass secants. -/
theorem exists_moving_vector_excess_tests
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B KR KS : ℝ}
    (hg : MetricFamilySmoothOn D g) (hK : IsCompact K) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
        (Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0),
        (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
          N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
            (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
              (reconstructVectorField (g t) S x)))) ∧
        Continuous (fun p => scalarH1ToL2 q (L p)) ∧
        @Measurable _ _ (borel _) (borel _) L ∧
        @Measurable _ _ (borel _) (borel _) Z ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0),
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
            N t (TensorH1ComplToTensorL2 (g t) 1 0
              (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          let b := scalarH1PosPart q (L (t, a) - k)
          ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let b := scalarH1PosPart q (L (t, a) - k)
          L (t, Z (t, (a, k))) = b ∧
          vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
            scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
          scalarMetricFamilyEnergy q g hb t b b ≤
            vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
              scalarMetricFamilyEnergy q g hb t k b ∧
          ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
            let b' := scalarH1PosPart q (L (t, a') - k')
            2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
              scalarMetricFamilyMass q g hb t (k' - k) b) ≤
                scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K), Measurable τ →
          ∀ (u : Ω → TensorH1Compl q 1 0) (k : Ω → TensorH1Compl q 0 0),
            MemLp u 2 μ → MemLp k 2 μ →
            MemLp (fun r => scalarH1PosPart q (L (τ r, u r) - k r)) 2 μ ∧
            MemLp (fun r => Z (τ r, (u r, k r))) 2 μ := by
  classical
  let : MeasurableSpace (TensorH1Compl q 1 0) := borel _
  let : BorelSpace (TensorH1Compl q 1 0) := ⟨rfl⟩
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  obtain ⟨AL, AW, hAL, hAW, N, L, W, hN, hLc, hLm, hWm, hL, hWn, hWa, _⟩ :=
    exists_moving_vector_ideal_tests.{_, _, _, 0} q g hg hK hKD hb hA hKR hKS hR hSc
  have hLm' : Measurable L := hLm.mono OpensMeasurableSpace.borel_le le_rfl
  have hWm' : Measurable W := hWm.mono OpensMeasurableSpace.borel_le le_rfl
  let β : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 0 0 :=
    fun p => scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
  let Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0 :=
    fun p => W (p.1, (p.2.1, β p))
  have hβm : Measurable β := (scalar_pos_measurable q).comp
    ((hLm'.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_snd.comp measurable_snd))
  have hZm : Measurable Z := hWm'.comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hβm))
  let ca := AW + 2 * (1 + AW) * AL ^ 2
  let ck := 2 * (1 + AW)
  let A := |ca| + |ck| + 1
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [abs_nonneg ca, abs_nonneg ck]
  have hbound (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0) :
      ‖β (t, (a, k))‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2) := by
    have hAL0 := zero_le_one.trans hAL
    have hAW0 := zero_le_one.trans hAW
    have hbnd : ‖β (t, (a, k))‖ ≤ AL * ‖a‖ + ‖k‖ :=
      ((scalarH1Parts_norm_le q (L (t, a) - k)).1.trans (norm_sub_le _ _)).trans
        (add_le_add (hL t a).2 le_rfl)
    have hbnd2 : ‖β (t, (a, k))‖ ^ 2 ≤ 2 * AL ^ 2 * ‖a‖ ^ 2 + 2 * ‖k‖ ^ 2 := by
      have hs := pow_le_pow_left₀ (norm_nonneg _) hbnd 2
      nlinarith [sq_nonneg (AL * ‖a‖ - ‖k‖)]
    have hw := hWn t a (β (t, (a, k)))
    change ‖Z (t, (a, k))‖ ^ 2 ≤ AW * (‖a‖ ^ 2 + ‖β (t, (a, k))‖ ^ 2) at hw
    have hm := mul_le_mul_of_nonneg_left hbnd2 (by linarith : 0 ≤ 1 + AW)
    have hcaa : ca ≤ A := by dsimp only [A]; linarith [le_abs_self ca, abs_nonneg ck]
    have hcka : ck ≤ A := by dsimp only [A]; linarith [le_abs_self ck, abs_nonneg ca]
    have hca := mul_le_mul_of_nonneg_right hcaa (sq_nonneg ‖a‖)
    have hck := mul_le_mul_of_nonneg_right hcka (sq_nonneg ‖k‖)
    dsimp only [ca, ck] at hca hck
    nlinarith only [hw, hm, hca, hck]
  refine ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm.mono prod_le_borel_prod le_rfl,
    fun t a => (hL t a).1, hbound, ?_, ?_⟩
  · intro t a k hk b
    have hlpos : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q (L (t, a)) x := by
      apply transported_nonnegative q (g t) (hb t t.property)
      rw [(hL t a).1]
      exact (physical_properties (g t) (N t) (hN t).1 (hN t).2 _).2
    have hbtest := excess_admissible q (L (t, a)) k hlpos hk
    obtain ⟨hlen, hmass, henergy⟩ := hWa t a b hbtest
    have hi := excess_identities q g hb hA N hN L (fun s v => (hL s v).1)
      t a (Z (t, (a, k))) k hlen hmass henergy
    exact ⟨hlen, hi⟩
  · intro Ω _ μ τ hτ u k hu hk
    have hinput := hτ.aemeasurable.prodMk
      (hu.aestronglyMeasurable.aemeasurable.prodMk hk.aestronglyMeasurable.aemeasurable)
    have hβms : AEStronglyMeasurable (fun r => β (τ r, (u r, k r))) μ :=
      (hβm.comp_aemeasurable hinput).aestronglyMeasurable
    have hZms : AEStronglyMeasurable (fun r => Z (τ r, (u r, k r))) μ :=
      (hZm.comp_aemeasurable hinput).aestronglyMeasurable
    have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    have hki := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
    have hBi := (hui.add hki).const_mul A
    constructor
    · apply (memLp_two_iff_integrable_sq_norm hβms).mpr
      apply hBi.mono' (hβms.norm.pow 2)
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hbound (τ r) (u r) (k r))
    · apply (memLp_two_iff_integrable_sq_norm hZms).mpr
      apply hBi.mono' (hZms.norm.pow 2)
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hbound (τ r) (u r) (k r))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
