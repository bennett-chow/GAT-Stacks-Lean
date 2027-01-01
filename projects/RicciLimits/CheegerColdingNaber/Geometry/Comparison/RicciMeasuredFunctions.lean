/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredPrecompact
import CheegerColdingNaber.Geometry.Metric.BallGradientLipschitz
import CheegerColdingNaber.MeasureTheory.MeasuredLipschitzLimit

/-! Actual centered function and moment limits on Ricci-controlled compact balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology GromovHausdorff
open Geometry.Operator Integral.Measure MeasureTheory
open scoped NNReal ProbabilityTheory
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual local gradient bounds give a measured subsequential limit of centered
functions on Ricci-controlled balls, including their original normalized moments. -/
theorem exists_measured_riemannian_function_subseq_of_gradient_bound
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R ρ : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hρ : 3 * R < ρ)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : ∀ i, M i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (f i) (riemannianBallOf (g i) (o i) ρ))
    {K : ℝ≥0} (hK : ∀ i x, x ∈ riemannianBallOf (g i) (o i) ρ →
      Real.sqrt ((g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (f i) x)) ≤ K) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
        let : MeasurableSpace Z := borel Z
        let : BorelSpace Z := ⟨rfl⟩
        ∃ (e : ∀ n, riemannianClosedBallOf (g (σ n)) (o (σ n)) R → Z),
          (∀ n x y, edist (e n x) (e n y) =
            riemannianEDistOf (g (σ n)) (x : M (σ n)) (y : M (σ n))) ∧
          ∃ (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z) (F : Z → ℝ),
            Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) ∧
            Tendsto (fun n => (riemannianBallProbability (g (σ n)) (hg (σ n))
              (o (σ n)) R hR).map (e n)) atTop (𝓝 ν) ∧
            (ν : Measure Z) (L : Set Z) = 1 ∧
            LipschitzWith K F ∧ (∀ z, |F z| ≤ K * R) ∧
            (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
              ∀ x : riemannianClosedBallOf (g (σ n)) (o (σ n)) R,
                |f (σ n) x - f (σ n) (o (σ n)) - F (e n x)| < ε) ∧
            Tendsto (fun n => ∫ x, f (σ n) x - f (σ n) (o (σ n))
              ∂(riemannianVolumeMeasure I (M (σ n)) (g (σ n)))[|
                riemannianBallOf (g (σ n)) (o (σ n)) R]) atTop
              (𝓝 (∫ z, F z ∂(ν : Measure Z))) ∧
            Tendsto (fun n => ∫ x, (f (σ n) x - f (σ n) (o (σ n))) ^ 2
              ∂(riemannianVolumeMeasure I (M (σ n)) (g (σ n)))[|
                riemannianBallOf (g (σ n)) (o (σ n)) R]) atTop
              (𝓝 (∫ z, F z ^ 2 ∂(ν : Measure Z))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨φ, hφ, Z, mZ, cZ, h⟩ :=
    exists_measured_riemannianBall_subseq_of_ricci_lower M g hg o hq hR hRic
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨e, he, L, ν, hL, hν, hνL⟩ := h
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let X (n : ℕ) : Type _ := ↥(riemannianClosedBallOf (g (φ n)) (o (φ n)) R)
  let μs (n : ℕ) := riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) R hR
  let fc (n : ℕ) (x : X n) := f (φ n) x - f (φ n) (o (φ n))
  have hedist (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso (n : ℕ) : Isometry (e n) := by
    intro x y
    exact (he n x y).trans (hedist (φ n) x y).symm
  have hfl (n : ℕ) : LipschitzWith K (fc n) := by
    intro x y
    have hb := enorm_sub_le_edist_mul_of_ball_gradient_bound (g (φ n)) (hg (φ n))
      (o (φ n)) hR.le hρ (hf (φ n)) (hK (φ n)) y.property x.property
    have heq : fc n x - fc n y = f (φ n) x - f (φ n) y := by dsimp [fc]; ring
    rw [edist_eq_enorm_sub, heq, mul_comm]
    exact hb.trans_eq (by rw [← hedist, edist_comm]; rfl)
  have hfb (n : ℕ) (x : X n) : |fc n x| ≤ K * R := by
    have ho : o (φ n) ∈ riemannianClosedBallOf (g (φ n)) (o (φ n)) R := by
      change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]
      exact bot_le
    have hb := enorm_sub_le_edist_mul_of_ball_gradient_bound (g (φ n)) (hg (φ n))
      (o (φ n)) hR.le hρ (hf (φ n)) (hK (φ n)) ho x.property
    have hfinal := hb.trans (mul_le_mul' x.property le_rfl)
    rw [← ofReal_norm, Real.norm_eq_abs] at hfinal
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg hR.le)).mp
    convert hfinal using 1
    rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_comm]
  obtain ⟨ψ, hψ, F, hF, hFb, happ, hmean, hsq⟩ :=
    MeasureTheory.exists_lipschitz_limit_subseq_with_integrals μs e heiso hν fc hfl
      (mul_nonneg K.coe_nonneg hR.le) hfb
  refine ⟨φ ∘ ψ, hφ.comp hψ, Z, mZ, cZ, (fun n => e (ψ n)),
    (fun n => he (ψ n)), L, ν, F, hL.comp hψ.tendsto_atTop,
    hν.comp hψ.tendsto_atTop, hνL, hF, hFb, happ, ?_, ?_⟩
  · apply hmean.congr
    intro n
    exact integral_riemannianBallProbability (g (φ (ψ n))) (hg (φ (ψ n)))
      (o (φ (ψ n))) R hR (fun x => f (φ (ψ n)) x - f (φ (ψ n)) (o (φ (ψ n))))
  · apply hsq.congr
    intro n
    exact integral_riemannianBallProbability (g (φ (ψ n))) (hg (φ (ψ n)))
      (o (φ (ψ n))) R hR (fun x => (f (φ (ψ n)) x - f (φ (ψ n)) (o (φ (ψ n)))) ^ 2)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
