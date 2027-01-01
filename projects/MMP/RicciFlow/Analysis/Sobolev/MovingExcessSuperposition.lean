/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompletedVectorExcessVariation
import RicciFlow.Analysis.Sobolev.VectorExcessRateStability
import RicciFlow.Analysis.MeasureTheory.ShiftedQuadraticSuperposition

/-! # Actual moving-metric correction on Bochner L2 data -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def massTransport (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B) : TensorH1Compl q 1 0 →L[ℝ] TensorL2 1 0 r :=
  (TensorH1ComplToTensorL2 r 1 0).comp (vectorH1MetricEquiv q r hb hA).toContinuousLinearMap

private lemma massTransport_eq (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B) (u : TensorH1Compl q 1 0) :
    massTransport q r hb hA u =
      vectorL2MetricEquiv q r hb (TensorH1ComplToTensorL2 q 1 0 u) :=
  congrArg (fun F => F u) (vectorH1MetricEquiv_toL2 q r hb hA)


section Curvature
variable (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  {K : Set ℝ} {C B KR KS : ℝ}
  (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
  (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
  (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
  (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)

private def ricciForm (t : K) : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  (vectorL2RicciForm (g t) (hR t t.property)).bilinearComp
    (massTransport q (g t) (hb t t.property) (hA t t.property))
    (massTransport q (g t) (hb t t.property) (hA t t.property))

private def scalarForm (t : K) : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  (vectorL2ScalarForm (g t) (hSc t t.property)).bilinearComp
    (massTransport q (g t) (hb t t.property) (hA t t.property))
    (massTransport q (g t) (hb t t.property) (hA t t.property))

private lemma curvature_identities (t : K) (a b : TensorH1Compl q 1 0) :
    vectorL2FamilyMassRate q g hb hR hSc t
        (TensorH1ComplToTensorL2 q 1 0 a) (TensorH1ComplToTensorL2 q 1 0 b) =
      2 * ricciForm q g hb hA hR t a b + scalarForm q g hb hA hSc t a b ∧
    vectorMetricFamilyAdjoint q g hb hA hR hSc t a b =
      vectorMetricFamilyEnergy q g hb hA t a b +
        ricciForm q g hb hA hR t a b + scalarForm q g hb hA hSc t a b := by
  constructor
  · simp only [ricciForm, scalarForm, ContinuousLinearMap.bilinearComp_apply,
      massTransport_eq, vectorL2FamilyMassRate, two_smul]
    simp [two_mul]
  · rfl

private lemma curvature_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      ricciForm q g hb hA hR p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      scalarForm q g hb hA hSc p.1 p.2.1 p.2.2) := by
  have hh := vectorMetricFamilyForms_continuous q g hb hA hR hSc hg hKD hKR hKS
  have hl := (vectorL2FamilyMass_continuous q g hb hR hSc hg hKD hKR hKS).2
  have hp : Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      (p.1, (TensorH1ComplToTensorL2 q 1 0 p.2.1,
        TensorH1ComplToTensorL2 q 1 0 p.2.2))) := by fun_prop
  have hrate := hl.comp hp
  have hr : Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      ricciForm q g hb hA hR p.1 p.2.1 p.2.2) := by
    apply (hrate.sub (hh.2.2.sub hh.2.1)).congr
    intro p
    have h := curvature_identities q g hb hA hR hSc p.1 p.2.1 p.2.2
    simp only [Function.comp_apply, Pi.sub_apply]
    linarith only [h.1, h.2]
  refine ⟨hr, ?_⟩
  apply ((hh.2.2.sub hh.2.1).sub hr).congr
  intro p
  have h := (curvature_identities q g hb hA hR hSc p.1 p.2.1 p.2.2).2
  simp only [Pi.sub_apply]
  linarith only [h]


end Curvature

private lemma scalar_pos_l2 (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1PosPart q a) = Lp.posPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1PosPart_scalar q a).trans (Lp.coeFn_posPart _).symm)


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


private def scalarTransport (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    TensorH1Compl q 0 0 →L[ℝ] ScalarComparison.ScalarL2 r :=
  (scalarH1ToL2 r).comp (scalarH1MetricEquiv q r hb).toContinuousLinearMap

omit [I.Boundaryless] in
private def scalarMeasureChange (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    ScalarComparison.ScalarL2 q →L[ℝ] ScalarComparison.ScalarL2 r :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (volumeMeasure_le q r (zero_lt_one.trans_le hb.1)
      (fun x v => (hb.2 x (mem_univ x) v).2))

private lemma scalarTransport_eq (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0) :
    scalarTransport q r hb a = scalarMeasureChange q r hb (scalarH1ToL2 q a) := by
  apply Lp.ext
  exact (scalarH1MetricEquiv_ae q r hb a).2.trans
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (volumeMeasure_le q r (zero_lt_one.trans_le hb.1)
        (fun x v => (hb.2 x (mem_univ x) v).2)) (scalarH1ToL2 q a)).symm

private lemma scalarTransport_pos (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0) :
    scalarTransport q r hb (scalarH1PosPart q a) =
      Lp.posPart (scalarTransport q r hb a) := by
  change scalarH1ToL2 r (scalarH1MetricEquiv q r hb (scalarH1PosPart q a)) = _
  rw [pos_transport, scalar_pos_l2]
  rfl

private lemma scalarTransport_nonnegative (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q a x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M r, 0 ≤ scalarTransport q r hb a x := by
  have hac := Measure.absolutelyContinuous_of_le_smul
    (volumeMeasure_le q r (zero_lt_one.trans_le hb.1)
      (fun x v => (hb.2 x (mem_univ x) v).2))
  filter_upwards [hac.ae_le ha, (scalarH1MetricEquiv_ae q r hb a).2] with x hx he
  change 0 ≤ scalarH1ToL2 r (scalarH1MetricEquiv q r hb a) x
  rw [he]
  exact hx

private lemma positive_cross {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : Lp ℝ 2 μ) : ⟪f, Lp.posPart f⟫_ℝ = ⟪Lp.posPart f, Lp.posPart f⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart f] with x hx
  simp only [Real.inner_apply, hx]
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]
    simp

private lemma native_alignment (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B)
    (N : TensorL2 1 0 r → ScalarComparison.ScalarL2 r) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor r 1 0,
      N (S : TensorL2 1 0 r) =ᵐ[riemannianVolumeMeasure I M r]
        (fun x => Real.sqrt (r.inner x (reconstructVectorField r S x)
          (reconstructVectorField r S x))))
    (L : TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ a, scalarTransport q r hb (L a) = N (massTransport q r hb hA a))
    (a w : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x)
    (hw : L w = scalarH1PosPart q (L a - k))
    (hm : let b := scalarTransport q r hb (scalarH1PosPart q (L a - k))
      ⟪massTransport q r hb hA a, massTransport q r hb hA w⟫_ℝ -
        ⟪scalarTransport q r hb k, b⟫_ℝ = ⟪b, b⟫_ℝ) :
    let b := scalarTransport q r hb (scalarH1PosPart q (L a - k))
    (∀ᵐ x ∂riemannianVolumeMeasure I M r,
      0 ≤ b x ∧ b x ≤ N (massTransport q r hb hA a) x) ∧
    N (massTransport q r hb hA w) = b ∧
    ⟪massTransport q r hb hA a, massTransport q r hb hA w⟫_ℝ =
      ⟪N (massTransport q r hb hA a), b⟫_ℝ := by
  intro b
  have he : b = Lp.posPart (N (massTransport q r hb hA a) - scalarTransport q r hb k) := by
    dsimp only [b]
    rw [scalarTransport_pos, map_sub, hL]
  have hp := positive_cross (riemannianVolumeMeasure I M r)
    (N (massTransport q r hb hA a) - scalarTransport q r hb k)
  rw [← he, inner_sub_left] at hp
  refine ⟨?_, (hL w).symm.trans (congrArg (scalarTransport q r hb) hw), ?_⟩
  · have hpos := (physical_properties r N hN hNc (massTransport q r hb hA a)).2
    have hkp := scalarTransport_nonnegative q r hb k hk
    rw [he]
    filter_upwards [hpos, hkp, Lp.coeFn_posPart
      (N (massTransport q r hb hA a) - scalarTransport q r hb k),
      Lp.coeFn_sub (N (massTransport q r hb hA a)) (scalarTransport q r hb k)]
      with x hx hkx hbx hsx
    rw [hbx, hsx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ hkx) hx⟩
  · change ⟪massTransport q r hb hA a, massTransport q r hb hA w⟫_ℝ -
      ⟪scalarTransport q r hb k, b⟫_ℝ = ⟪b, b⟫_ℝ at hm
    linarith only [hm, hp]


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

private lemma scalar_pos_nonneg (q : SmoothRiemannianMetric I M)
    (k : TensorH1Compl q 0 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q (scalarH1PosPart q k) x := by
  filter_upwards [scalarH1PosPart_scalar q k] with x hx
  rw [hx]
  exact le_max_right _ _

private lemma scalar_pos_eq (q : SmoothRiemannianMetric I M)
    (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) :
    scalarH1PosPart q k = k := by
  apply scalarH1ToL2_injective q
  apply Lp.ext
  filter_upwards [scalarH1PosPart_scalar q k, hk] with x hx hn
  rw [hx, max_eq_left hn]

private lemma measurable_nonlinear_curvature
    {T V W : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace W]
    (F G : T × (V × V) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (Z : T × (V × W) → V) (hZ : Measurable Z) (P : W → W) (hP : Measurable P) :
    Measurable (fun p : T × (V × W) =>
      -2 * F (p.1, (p.2.1, Z (p.1, (p.2.1, P p.2.2)))) -
        G (p.1, (Z (p.1, (p.2.1, P p.2.2)), Z (p.1, (p.2.1, P p.2.2))))) := by
  have hz := hZ.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (hP.comp (measurable_snd.comp measurable_snd))))
  exact (measurable_const.mul (hF.measurable.comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hz)))).sub
      (hG.measurable.comp (measurable_fst.prodMk (hz.prodMk hz)))

private lemma measurable_clipped {X : Type*} [TopologicalSpace X]
    {lo hi : ℝ} (hlt : lo ≤ hi) (F : (Icc lo hi) × X → ℝ)
    (hF : @Measurable _ _ (borel _) (borel _) F) :
    @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × X => F (projIcc lo hi hlt p.1, p.2)) := by
  let : MeasurableSpace ((Icc lo hi) × X) := borel _
  let : BorelSpace ((Icc lo hi) × X) := ⟨rfl⟩
  let : MeasurableSpace (ℝ × X) := borel _
  let : BorelSpace (ℝ × X) := ⟨rfl⟩
  exact hF.comp (((continuous_projIcc (a := lo) (b := hi) (h := hlt)).comp continuous_fst).prodMk
    continuous_snd).measurable

section TimeData
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
  (hb : ∀ t ∈ Icc lo hi,
    MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
  (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
  (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
  (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS)
variable (N : ∀ t : (Icc lo hi), TensorL2 1 0 (S.family.metric t) → ScalarComparison.ScalarL2
  (S.family.metric t))
  (hN : ∀ t, LipschitzWith 1 (N t) ∧ ∀ U : SmoothCcTensor (S.family.metric t) 1 0,
    N t (U : TensorL2 1 0 (S.family.metric t)) =ᵐ[riemannianVolumeMeasure I M (S.family.metric t)]
      (fun x => Real.sqrt ((S.family.metric t).inner x (reconstructVectorField (S.family.metric
        t) U x)
        (reconstructVectorField (S.family.metric t) U x))))
  (L : (Icc lo hi) × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
  (hL : ∀ (t : (Icc lo hi)) (a : TensorH1Compl q 1 0),
    scalarTransport q (S.family.metric t) (hb t t.property) (L (t, a)) =
      N t (massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a))
  (Z : (Icc lo hi) × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0)
  (hZ : ∀ (t : (Icc lo hi)) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
    (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
    let b := scalarH1PosPart q (L (t, a) - k)
    L (t, Z (t, (a, k))) = b ∧
    vectorMetricFamilyMass q S.family.metric hb hA t a (Z (t, (a, k))) -
      scalarMetricFamilyMass q S.family.metric hb t k b = scalarMetricFamilyMass q
        S.family.metric hb t b b)


private def excessRate (t : (Icc lo hi)) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0) : ℝ :=
  -2 * ricciForm q S.family.metric hb hA hR t a (Z (t, (a, k))) -
    scalarForm q S.family.metric hb hA hSc t (Z (t, (a, k))) (Z (t, (a, k)))

include hN hL hZ in
private lemma data_alignment (t : (Icc lo hi)) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) :
    let b := scalarTransport q (S.family.metric t) (hb t t.property) (scalarH1PosPart q (L (t,
      a) - k))
    let v := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a
    let w := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) (Z (t, (a, k)))
    (∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric t), 0 ≤ b x ∧ b x ≤ N t v x) ∧
      N t w = b ∧ ⟪v, w⟫_ℝ = ⟪N t v, b⟫_ℝ :=
  native_alignment q (S.family.metric t) (hb t t.property) (hA t t.property) (N t) (hN t).1 (hN t).2
    (fun a => L (t, a)) (hL t) a (Z (t, (a, k))) k hk (hZ t a k hk).1 (hZ t a k hk).2


include hR hSc in
private lemma transport_bounds (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : Icc lo hi,
      (∀ a : TensorH1Compl q 1 0,
        ‖massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a‖ ≤ T * ‖a‖) ∧
      (∀ k : TensorH1Compl q 0 0,
        ‖scalarTransport q (S.family.metric t) (hb t t.property) k‖ ≤ T * ‖k‖) := by
  obtain ⟨A, hA1, hbound⟩ :=
    vectorMetricFamilyForms_bound q S.family.metric hb hA hR hSc hKR hKS
  let B₀ := Real.sqrt (C ^ Module.finrank ℝ E) * C
  let T := A + |B₀| + 1
  have hT1 : 1 ≤ T := by dsimp only [T]; linarith [abs_nonneg B₀]
  have hTA : A ≤ T ^ 2 := by
    have h : A ≤ T := by dsimp only [T]; linarith [abs_nonneg B₀]
    nlinarith
  have hTB : B₀ ≤ T ^ 2 := by
    have h : B₀ ≤ T := by dsimp only [T]; linarith [le_abs_self B₀]
    nlinarith
  refine ⟨T, hT1, fun t => ⟨?_, ?_⟩⟩
  · intro a
    have hm := (hbound t a a).1
    change |⟪massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a,
      massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a⟫_ℝ| ≤ _ at hm
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hm
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
    nlinarith [mul_le_mul_of_nonneg_right hTA (sq_nonneg ‖a‖)]
  · intro k
    have hm := (scalarMetricFamilyForms_bound q S.family.metric hb t k k).1
    change |⟪scalarTransport q (S.family.metric t) (hb t t.property) k,
      scalarTransport q (S.family.metric t) (hb t t.property) k⟫_ℝ| ≤ B₀ * ‖k‖ * ‖k‖ at hm
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hm
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp
    nlinarith [mul_le_mul_of_nonneg_right hTB (sq_nonneg ‖k‖)]

include hN hL hZ in
private lemma rate_increment (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (t : Icc lo hi)
      (p p' : TensorH1Compl q 1 0 × TensorH1Compl q 0 0),
      |excessRate S q hb hA hR hSc Z t p.1 (scalarH1PosPart q p.2) -
        excessRate S q hb hA hR hSc Z t p'.1 (scalarH1PosPart q p'.2)| ≤
          J * (‖p‖ + ‖p'‖) * dist p p' := by
  obtain ⟨T, hT1, hT⟩ := transport_bounds S q hb hA hR hSc hKR hKS
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  refine ⟨4 * (2 * KR + KS) * T ^ 2, by positivity, ?_⟩
  intro t p p'
  let V := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property)
  let P := scalarTransport q (S.family.metric t) (hb t t.property)
  let k := scalarH1PosPart q p.2
  let l := scalarH1PosPart q p'.2
  have hk := scalar_pos_nonneg q p.2
  have hl := scalar_pos_nonneg q p'.2
  have hw := data_alignment S q hb hA N hN L hL Z hZ t p.1 k hk
  have hz := data_alignment S q hb hA N hN L hL Z hZ t p'.1 l hl
  have hbeta (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0) :
      P (scalarH1PosPart q (L (t, a) - b)) = Lp.posPart (N t (V a) - P b) := by
    dsimp only [P]
    rw [scalarTransport_pos, map_sub, hL]
  have hr := vector_positiveExcess_curvature_dist_le (S.family.metric t) hKR hKS
    (hR t t.property) (hSc t t.property) (N t) (hN t).1 (hN t).2
    (V p.1) (V p'.1) (V (Z (t, (p.1, k)))) (V (Z (t, (p'.1, l)))) (P k) (P l)
    (scalarTransport_nonnegative q _ _ k hk) (scalarTransport_nonnegative q _ _ l hl)
    (by simpa only [← hbeta] using hw.2) (by simpa only [← hbeta] using hz.2)
  have hn : ‖V p.1‖ + ‖V p'.1‖ ≤ T * (‖p‖ + ‖p'‖) := by
    have h₁ := (hT t).1 p.1
    have h₂ := (hT t).1 p'.1
    have h₃ := mul_le_mul_of_nonneg_left (norm_fst_le p) hT0
    have h₄ := mul_le_mul_of_nonneg_left (norm_fst_le p') hT0
    change ‖V p.1‖ ≤ _ at h₁
    change ‖V p'.1‖ ≤ _ at h₂
    linarith
  have hv : dist (V p.1) (V p'.1) ≤ T * dist p p' := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact ((hT t).1 (p.1 - p'.1)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) hT0)
  have hp : dist (P k) (P l) ≤ T * dist p p' := by
    have hc : dist (Lp.posPart (P p.2)) (Lp.posPart (P p'.2)) ≤ dist (P p.2) (P p'.2) := by
      simpa only [dist_eq_norm, Lp.posPart, NNReal.coe_one, one_mul] using
        Lp.lipschitzWith_pos_part.norm_compLp_sub_le (by simp) (P p.2) (P p'.2)
    change dist (P (scalarH1PosPart q p.2)) (P (scalarH1PosPart q p'.2)) ≤ _
    dsimp only [P] at *
    rw [scalarTransport_pos, scalarTransport_pos]
    apply hc.trans
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact ((hT t).2 (p.2 - p'.2)).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) hT0)
  have hd : 3 * dist (V p.1) (V p'.1) + dist (P k) (P l) ≤ 4 * T * dist p p' := by
    linarith
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * KR + KS)) hd
    (by positivity) (by positivity)
  have hfinal := hr.trans hprod
  change |excessRate S q hb hA hR hSc Z t p.1 (scalarH1PosPart q p.2) -
    excessRate S q hb hA hR hSc Z t p'.1 (scalarH1PosPart q p'.2)| ≤ _ at hfinal
  convert hfinal using 1
  ring

include hN hL hZ in
private lemma rate_zero (t : Icc lo hi) (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) :
    excessRate S q hb hA hR hSc Z t 0 k = 0 := by
  let V := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property)
  let w := V (Z (t, (0, k)))
  have ha := data_alignment S q hb hA N hN L hL Z hZ t 0 k hk
  have hn := physical_properties (S.family.metric t) (N t) (hN t).1 (hN t).2
  have hw : ‖w‖ ≤ ‖V 0‖ := by
    rw [← (hn w).1, ← (hn (V 0)).1, ha.2.1]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ha.1, (hn (V 0)).2] with x hx hvx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg hvx] using hx.2
  have hw0 : w = 0 := norm_le_zero_iff.mp (by simpa only [map_zero, norm_zero] using hw)
  change -2 * vectorL2RicciForm (S.family.metric t) (hR t t.property) (V 0) w -
    vectorL2ScalarForm (S.family.metric t) (hSc t t.property) w w = 0
  rw [hw0]
  simp

private lemma rate_measurable (hS : IsSolutionOn S) (hKD : Icc lo hi ⊆ D.regular)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) (hZm : @Measurable _ _ (borel _) (borel _) Z) :
    @Measurable _ _ (borel _) (borel _)
      (fun p : (Icc lo hi) × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) =>
        excessRate S q hb hA hR hSc Z p.1 p.2.1 (scalarH1PosPart q p.2.2)) := by
  let : MeasurableSpace (TensorH1Compl q 1 0) := borel _
  let : BorelSpace (TensorH1Compl q 1 0) := ⟨rfl⟩
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  have hc := curvature_continuous q S.family.metric hb hA hR hSc hS.smoothMetric hKD hKR hKS
  exact (measurable_nonlinear_curvature
    (fun p => ricciForm q S.family.metric hb hA hR p.1 p.2.1 p.2.2)
    (fun p => scalarForm q S.family.metric hb hA hSc p.1 p.2.1 p.2.2)
    hc.1 hc.2 Z (hZm.mono OpensMeasurableSpace.borel_le le_rfl)
    (scalarH1PosPart q) (scalar_pos_measurable q)).mono prod_le_borel_prod le_rfl

end TimeData

/-- The actual moving-metric correction has a unique shifted L1 realization and averaged limit. -/
theorem moving_vector_excess_curvature_superposition
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
    (hlt : lo < hi) (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS)
    (N : ∀ t : Icc lo hi, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (hN : ∀ t, LipschitzWith 1 (N t) ∧ ∀ U : SmoothCcTensor (S.family.metric t) 1 0,
      N t (U : TensorL2 1 0 (S.family.metric t)) =ᵐ[riemannianVolumeMeasure I M
        (S.family.metric t)] (fun x => Real.sqrt ((S.family.metric t).inner x
          (reconstructVectorField (S.family.metric t) U x)
          (reconstructVectorField (S.family.metric t) U x))))
    (L : (Icc lo hi) × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ (t : Icc lo hi) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (S.family.metric t)
        (scalarH1MetricEquiv q (S.family.metric t) (hb t t.property) (L (t, a))) =
          N t (TensorH1ComplToTensorL2 (S.family.metric t) 1 0
            (vectorH1MetricEquiv q (S.family.metric t) (hb t t.property) (hA t t.property) a)))
    (Z : (Icc lo hi) × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0)
    (hZm : @Measurable _ _ (borel _) (borel _) Z)
    (hZ : ∀ (t : Icc lo hi) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L (t, a) - k)
      L (t, Z (t, (a, k))) = b ∧
      vectorMetricFamilyMass q S.family.metric hb hA t a (Z (t, (a, k))) -
        scalarMetricFamilyMass q S.family.metric hb t k b =
          scalarMetricFamilyMass q S.family.metric hb t b b) :
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let V : ∀ t : Icc lo hi, TensorH1Compl q 1 0 → TensorL2 1 0 (S.family.metric t) :=
      fun t a => TensorH1ComplToTensorL2 (S.family.metric t) 1 0
        (vectorH1MetricEquiv q (S.family.metric t) (hb t t.property) (hA t t.property) a)
    let F : ℝ × X → ℝ := fun p =>
      let t := projIcc lo hi hlt.le p.1
      let w := V t (Z (t, (p.2.1, scalarH1PosPart q p.2.2)));
      -2 * vectorL2RicciForm (S.family.metric t) (hR t t.property) (V t p.2.1) w -
        vectorL2ScalarForm (S.family.metric t) (hSc t t.property) w w
    ∃ J : ℝ, 0 ≤ J ∧ @Measurable _ _ (borel _) (borel _) F ∧
      (∀ t, F (t, 0) = 0) ∧
      (∀ t x y, |F (t, x) - F (t, y)| ≤ J * (‖x‖ + ‖y‖) * dist x y) ∧
      (∀ k : TensorH1Compl q 0 0,
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          scalarH1PosPart q k = k) ∧
      ∃! Q : ℝ × Lp X 2 (volume : Measure ℝ) → Lp ℝ 1 (volume : Measure ℝ),
        Continuous Q ∧
        (∀ h u, Q (h, u) =ᵐ[volume] fun t => F (t + h, u t)) ∧
        (∀ h u v, dist (Q (h, u)) (Q (h, v)) ≤
          J * (‖u‖ + ‖v‖) * dist u v) ∧
        ∀ u, Tendsto (fun h : ℝ => h⁻¹ • ∫ r in (0 : ℝ)..h, Q (r, u))
          (𝓝[≠] 0) (𝓝 (Q (0, u))) := by
  intro X V F
  let : MeasurableSpace (TensorH1Compl q 1 0) := borel _
  let : BorelSpace (TensorH1Compl q 1 0) := ⟨rfl⟩
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨J, hJ, hbound⟩ := rate_increment S q hb hA hR hSc N hN L hL Z hZ hKR hKS
  have hF : @Measurable _ _ (borel _) (borel _) F :=
    measurable_clipped hlt.le _ (rate_measurable S q hb hA hR hSc Z hS hKD hKR hKS hZm)
  have hzero (t : ℝ) : F (t, 0) = 0 :=
    rate_zero S q hb hA hR hSc N hN L hL Z hZ (projIcc lo hi hlt.le t)
      (scalarH1PosPart q 0) (scalar_pos_nonneg q 0)
  have hbF (t : ℝ) (x y : X) :
      |F (t, x) - F (t, y)| ≤ J * (‖x‖ + ‖y‖) * dist x y :=
    hbound (projIcc lo hi hlt.le t) x y
  refine ⟨J, hJ, hF, hzero, hbF, scalar_pos_eq q, ?_⟩
  exact exists_unique_shifted_quadratic_superposition F
    (hF.mono OpensMeasurableSpace.borel_le le_rfl) hJ hzero hbF

end DifferentialGeometry.PDE.RicciFlow
