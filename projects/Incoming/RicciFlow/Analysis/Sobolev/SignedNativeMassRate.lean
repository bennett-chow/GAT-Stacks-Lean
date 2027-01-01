/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeH1PairMass
import RicciFlow.Analysis.Sobolev.VectorScalarAlignedPairing
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Analysis.Sobolev.VectorRadialRicciPairing
import RicciFlow.Analysis.Sobolev.VectorScalarVolumeRealization
import RicciFlow.Geometry.Flow.RicciFlow.VectorExcessTimeIntegral

/-! # Original signed excess mass rate -/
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

/-- The original signed mass rate equals the reversed excess curvature rate. -/
theorem signed_h1_pair_mass_rate
    (q g : SmoothRiemannianMetric I M) {C B KR KS : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (hA : VectorConnectionBound q g B)
    (hR : ∀ (x : M) (v : TangentSpace I x), |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hSc : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (L : TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ a, scalarH1ToL2 g (scalarH1MetricEquiv q g hb (L a)) =
      N (TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA a)))
    (R : (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) →L[ℝ]
      (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) →L[ℝ] ℝ)
    (hRate : ∀ x y,
      let V := fun a => TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA a)
      let scalar := fun k => scalarH1ToL2 g (scalarH1MetricEquiv q g hb k)
      R x y = 2 * vectorL2RicciForm g hR (V x.1) (V y.1) +
        vectorL2ScalarForm g hSc (V x.1) (V y.1) +
        ∫ z, metricScalarAt g z * (scalar x.2 z * scalar y.2 z)
          ∂riemannianVolumeMeasure I M g)
    (a z : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hz : L z = scalarH1PosPart q (L a - k))
    (hm : let v := TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA a)
      let w := TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA z)
      let scalar := fun b => scalarH1ToL2 g (scalarH1MetricEquiv q g hb b)
      let b := scalar (scalarH1PosPart q (L a - k))
      ⟪v, w⟫_ℝ - ⟪scalar k, b⟫_ℝ = ⟪b, b⟫_ℝ) :
    let v := TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA a)
    let w := TensorH1ComplToTensorL2 g 1 0 (vectorH1MetricEquiv q g hb hA z)
    let scalar := fun b => scalarH1ToL2 g (scalarH1MetricEquiv q g hb b)
    let b := scalarH1PosPart q (L a - k)
    Integrable (fun x => metricScalarAt g x * (scalar k x * scalar b x))
      (riemannianVolumeMeasure I M g) ∧
    R (a, k) (z, -b) = 2 * vectorL2RicciForm g hR v w + vectorL2ScalarForm g hSc w w := by
  intro v w scalar b
  have hh := weighted_cross q g hb hA hSc N hN hNc L hL a z k hz hm
  change Integrable (fun x => metricScalarAt g x * (scalar k x * scalar b x))
      (riemannianVolumeMeasure I M g) ∧
    vectorL2ScalarForm g hSc v w -
      (∫ x, metricScalarAt g x * (scalar k x * scalar b x)
        ∂riemannianVolumeMeasure I M g) = vectorL2ScalarForm g hSc w w at hh
  refine ⟨hh.1, ?_⟩
  have hneg : scalar (-b) = -scalar b := by simp only [scalar, map_neg]
  have hI : (∫ x, metricScalarAt g x * (scalar k x * scalar (-b) x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, metricScalarAt g x * (scalar k x * scalar b x)
        ∂riemannianVolumeMeasure I M g) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (scalar b)] with x hx
    rw [hneg, hx]
    simp only [Pi.neg_apply, mul_neg]
  rw [hRate]
  change 2 * vectorL2RicciForm g hR v w + vectorL2ScalarForm g hSc v w +
    (∫ x, metricScalarAt g x * (scalar k x * scalar (-b) x)
      ∂riemannianVolumeMeasure I M g) = _
  rw [hI]
  linarith only [hh.2]

end DifferentialGeometry.PDE.RicciFlow
