/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallGradientPairingL2
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2SharpFamily

/-! Actual mixed gradients admit simultaneous scalar weak limits with sharp energy bounds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual mixed gradients of a smooth recovery sequence have one scalar
weak L2 subsequence for every direction in a countable family. The source
energy upper bound and gradient bounds tending to one give the sharp limit
bound. This does not identify these scalar limits as geometric derivatives. -/
theorem exists_mixed_gradient_weak_limits_of_energy_bound
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) {ι : Type*} [Countable ι]
    (q : ∀ i, ι → M i → ℝ) (v : ∀ i, M i → ℝ)
    (hq : ∀ i α, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (q i α)
      (riemannianBallOf (g i) (o i) (2 * R)))
    (hv : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i)
      (riemannianBallOf (g i) (o i) (2 * R)))
    {B : ℕ → ι → ℝ}
    (hB : ∀ i α x, x ∈ riemannianClosedBallOf (g i) (o i) R →
      normGradSqFun (g i) (q i α) x ≤ B i α)
    (hBone : ∀ α, Tendsto (fun i => B i α) atTop (𝓝 1))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) R, Z))
    {ν : ProbabilityMeasure Z} {A : ℝ} (hA : 0 ≤ A) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ((∫ x in riemannianBallOf (g i) (o i) R, normGradSqFun (g i) (v i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R)) ≤ A + ε) →
    ∃ (σ : ℕ → ℕ) (w : ι → Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧
      (∀ α, ‖w α‖ ^ 2 ≤ A) ∧
      ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
        ∫ x : riemannianClosedBallOf (g (σ i)) (o (σ i)) R,
          (g (σ i)).inner x (gradFun (g (σ i)) (q (σ i) α) x)
            (gradFun (g (σ i)) (v (σ i)) x) * T (e (σ i) x)
          ∂(riemannianBallProbability (g (σ i)) (hg (σ i)) (o (σ i)) R hR : Measure _))
        atTop (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hμ henergy
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) R hR
  let energy (i : ℕ) := (∫ x in riemannianBallOf (g i) (o i) R,
    normGradSqFun (g i) (v i) x ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R)
  have hex (i : ℕ) (α : ι) := exists_ball_gradient_pairing_l2_norm_sq_le
    (g i) (hg i) (o i) hR (hq i α) (hv i) (hB i α)
  choose c hc hcn using hex
  have hbound (α : ι) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ‖c i α‖ ≤ Real.sqrt A + ε := by
    have hgap : A < (Real.sqrt A + ε) ^ 2 := by
      nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg A]
    obtain ⟨D, hAD, hD⟩ := exists_between hgap
    have hBD : Tendsto (fun i => B i α * D) atTop (𝓝 D) := by
      simpa only [one_mul] using (hBone α).mul_const D
    filter_upwards [henergy (D - A) (sub_pos.mpr hAD),
      (hBone α).eventually (lt_mem_nhds zero_lt_one),
      hBD.eventually (gt_mem_nhds hD)] with i hi hBi hDi
    have heD : energy i ≤ D := by dsimp only [energy]; linarith
    have hh := (hcn i α).trans (mul_le_mul_of_nonneg_left heD hBi.le)
    nlinarith [Real.sqrt_nonneg A, norm_nonneg (c i α)]
  obtain ⟨σ, w, hσ, hw, ht⟩ :=
    exists_weak_l2_family_subsequence_of_eventual_norm_bounds μs e hμ c
      (fun _ => Real.sqrt_nonneg A) hbound
  refine ⟨σ, w, hσ, ?_, ?_⟩
  · intro α
    simpa only [Real.sq_sqrt hA] using pow_le_pow_left₀ (norm_nonneg (w α)) (hw α) 2
  · intro α T
    apply (ht α T).congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    filter_upwards [hc (σ i) α] with x hx
    rw [hx]
end DifferentialGeometry
