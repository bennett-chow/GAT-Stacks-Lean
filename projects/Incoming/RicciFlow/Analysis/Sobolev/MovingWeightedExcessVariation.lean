/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompletedVectorExcessVariation
import RicciFlow.Analysis.Sobolev.VectorScalarAlignedPairing
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Analysis.Sobolev.VectorRadialRicciPairing
import RicciFlow.Analysis.Sobolev.VectorScalarVolumeRealization
import RicciFlow.Geometry.Flow.RicciFlow.VectorExcessTimeIntegral

/-! # Same-witness moving weighted positive-excess variation -/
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


private def scalarTransport (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    TensorH1Compl q 0 0 →L[ℝ] ScalarComparison.ScalarL2 r :=
  (scalarH1ToL2 r).comp (scalarH1MetricEquiv q r hb).toContinuousLinearMap

private lemma scalarTransport_pos (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0) :
    scalarTransport q r hb (scalarH1PosPart q a) =
      Lp.posPart (scalarTransport q r hb a) := by
  change scalarH1ToL2 r (scalarH1MetricEquiv q r hb (scalarH1PosPart q a)) = _
  rw [pos_transport, scalar_pos_l2]
  rfl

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

private lemma weighted_cross (q r : SmoothRiemannianMetric I M) {C B KS : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B) (hSc : ∀ x : M, |metricScalarAt r x| ≤ KS)
    (N : TensorL2 1 0 r → Lp ℝ 2 (riemannianVolumeMeasure I M r)) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor r 1 0,
      N (S : TensorL2 1 0 r) =ᵐ[riemannianVolumeMeasure I M r]
        (fun x => Real.sqrt (r.inner x (reconstructVectorField r S x)
          (reconstructVectorField r S x))))
    (L : TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ a, scalarTransport q r hb (L a) = N (massTransport q r hb hA a))
    (a z : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hz : L z = scalarH1PosPart q (L a - k))
    (hm : let b := scalarTransport q r hb (scalarH1PosPart q (L a - k))
      ⟪massTransport q r hb hA a, massTransport q r hb hA z⟫_ℝ -
        ⟪scalarTransport q r hb k, b⟫_ℝ = ⟪b, b⟫_ℝ) :
    let v := massTransport q r hb hA a
    let w := massTransport q r hb hA z
    let κ := scalarTransport q r hb k
    let b := scalarTransport q r hb (scalarH1PosPart q (L a - k))
    Integrable (fun x => metricScalarAt r x * (κ x * b x))
      (riemannianVolumeMeasure I M r) ∧
    vectorL2ScalarForm r hSc v w -
      (∫ x, metricScalarAt r x * (κ x * b x) ∂riemannianVolumeMeasure I M r) =
        vectorL2ScalarForm r hSc w w := by
  intro v w κ b
  have he : b = Lp.posPart (N v - κ) := by
    dsimp only [b]
    rw [scalarTransport_pos, map_sub, hL]
  have hp := positive_cross (riemannianVolumeMeasure I M r) (N v - κ)
  rw [← he, inner_sub_left] at hp
  have hnw : N w = b := (hL z).symm.trans (congrArg (scalarTransport q r hb) hz)
  have ha : ⟪v, w⟫_ℝ = ⟪N v, b⟫_ℝ := by
    change ⟪v, w⟫_ℝ - ⟪κ, b⟫_ℝ = ⟪b, b⟫_ℝ at hm
    linarith only [hm, hp]
  have hh := vectorL2ScalarForm_positive_excess_cancellation r hSc N hN hNc v w κ
    (hnw.trans he) (by rw [← he]; exact ha)
  simpa only [← he] using hh

variable {D : RealTimeInterval}

/-- The same completed moving tests retain their FTC and the original weighted cross identity. -/
theorem exists_moving_vector_excess_weighted_variation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
    (hlt : lo < hi) (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS) :
    let g := S.family.metric
    let K := Icc lo hi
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
        ∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let β : K → TensorH1Compl q 0 0 := fun r =>
            scalarH1PosPart q (L (r, a) - k)
          let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
          let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
                (Z (r, (a, k))))
          let Q : K → ℝ := fun r =>
            -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
          (∀ (s t : K),
            IntervalIntegrable (fun r => Q (projIcc lo hi hlt.le r)) volume (s : ℝ) (t : ℝ) ∧
            scalarMetricFamilyMass q g hb t (β t) (β t) -
              scalarMetricFamilyMass q g hb s (β s) (β s) =
                ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc lo hi hlt.le r)) ∧
          ∀ r : K,
            let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
            let b := scalarH1ToL2 (g r)
              (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
            Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
              (riemannianVolumeMeasure I M (g r)) ∧
            Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
              ∫ x, metricScalarAt (g r) x * (κ x * b x)
                ∂riemannianVolumeMeasure I M (g r) := by
  intro g K
  obtain ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, hFTC⟩ :=
    exists_moving_vector_excess_integral_variation S hS q hlt hKD hb hA hKR hKS hR hSc
  refine ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, ?_⟩
  intro a k hk β v w Q
  refine ⟨hFTC a k hk, ?_⟩
  intro r κ b
  have hz := htest r a k hk
  have hh := weighted_cross q (g r) (hb r r.property) (hA r r.property) (hSc r r.property)
    (N r) (hN r).1 (hN r).2 (fun a => L (r, a)) (fun a => hL r a)
    a (Z (r, (a, k))) k hz.1 hz.2.1
  refine ⟨hh.1, ?_⟩
  have he := hh.2
  change vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) -
    (∫ x, metricScalarAt (g r) x * (κ x * b x) ∂riemannianVolumeMeasure I M (g r)) =
      vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r) at he
  dsimp only [Q]
  linarith only [he]

end DifferentialGeometry.PDE.RicciFlow
