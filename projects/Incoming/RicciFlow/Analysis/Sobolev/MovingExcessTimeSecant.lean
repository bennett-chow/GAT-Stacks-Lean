/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingWeightedExcessVariation

/-! # Same-witness two-time positive-excess secant -/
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

variable {D : RealTimeInterval}

/-- The same completed moving tests obey the two-time dual secant with exact mass corrections. -/
theorem exists_moving_vector_excess_time_secant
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
        (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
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
                ∂riemannianVolumeMeasure I M (g r)) ∧
        ∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
          let b := scalarH1PosPart q (L (s, a) - k)
          let b' := scalarH1PosPart q (L (t, a') - k')
          let b₀ := scalarH1PosPart q (L (t, a) - k)
          let z := Z (s, (a, k))
          let z' := Z (t, (a', k'))
          let mv := vectorMetricFamilyMass q g hb hA
          let ms := scalarMetricFamilyMass q g hb
          2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
            (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
              2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b')) := by
  intro g K
  obtain ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, hFTC⟩ :=
    exists_moving_vector_excess_weighted_variation S hS q hlt hKD hb hA hKR hKS hR hSc
  refine ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, hFTC, ?_⟩
  intro s t a a' k k' hk hk' b b' b₀ z z' mv ms
  have hs := (htest s a k hk).2.1
  have ht := (htest t a' k' hk').2.1
  have hp := (htest t a' k' hk').2.2.2 a k
  change mv s a z - ms s k b = ms s b b at hs
  change mv t a' z' - ms t k' b' = ms t b' b' at ht
  change 2 * (mv t (a - a') z' - ms t (k - k') b') ≤
    ms t b₀ b₀ - ms t b' b' at hp
  simp only [map_sub, sub_apply] at hp ⊢
  linarith only [hs, ht, hp]

end DifferentialGeometry.PDE.RicciFlow
