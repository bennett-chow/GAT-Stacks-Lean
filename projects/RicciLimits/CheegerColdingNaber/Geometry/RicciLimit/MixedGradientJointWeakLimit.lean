/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallMixedGradientJointL2
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2JointCompactness

/-! Actual mixed gradients retain sharp joint energy under weak convergence. -/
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

/-- An eventual sharp operator bound on the actual coordinate map gives
simultaneous mixed-gradient weak limits whose joint L2 energy is bounded by
the normalized source recovery energy, without a coordinate-count factor. -/
theorem exists_mixed_gradient_weak_limits_with_joint_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) {k : ℕ}
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k)) (v : ∀ i, M i → ℝ)
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) (2 * R)))
    (hv : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i)
      (riemannianBallOf (g i) (o i) (2 * R)))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) R, Z))
    {ν : ProbabilityMeasure Z} {A : ℝ} (hA : 0 ≤ A) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    letI : ∀ i, RiemannianBundle (TangentSpace I : M i → Type _) :=
      fun i => ⟨(g i).toRiemannianMetric⟩
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (g i) (o i) R,
      ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (q i) x)‖ ≤ 1 + ε) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ((∫ x in riemannianBallOf (g i) (o i) R, normGradSqFun (g i) (v i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R)) ≤ A + ε) →
    ∃ (σ : ℕ → ℕ) (w : Fin k → Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧
      (∑ α, ‖w α‖ ^ 2 ≤ A) ∧
      ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
        ∫ x : riemannianClosedBallOf (g (σ i)) (o (σ i)) R,
          (g (σ i)).inner x (gradFun (g (σ i)) (fun y => q (σ i) y α) x)
            (gradFun (g (σ i)) (v (σ i)) x) * T (e (σ i) x)
          ∂(riemannianBallProbability (g (σ i)) (hg (σ i)) (o (σ i)) R hR : Measure _))
        atTop (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, RiemannianBundle (TangentSpace I : M i → Type _) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  dsimp only
  intro hop hμ henergy
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) R hR
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) (2 * R) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  have hqc (i : ℕ) (α : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => q i y α)
      (riemannianBallOf (g i) (o i) (2 * R)) :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn (hq i)
  let T (i : ℕ) (α : Fin k) : C(K i, ℝ) := ⟨_,
    ((contMDiffOn_inner_gradFun (g i) (hU i) (hqc i α) (hv i)).continuousOn.mono
      (hKU i)).domRestrict⟩
  let c (i : ℕ) (α : Fin k) : Lp ℝ 2 (μs i : Measure (K i)) :=
    ContinuousMap.toLp 2 (μs i : Measure (K i)) ℝ (T i α)
  have hc (i : ℕ) (α : Fin k) : c i α =ᵐ[(μs i : Measure (K i))]
      fun x : K i => (g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (v i) x) :=
    ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (K i)) (𝕜 := ℝ) (T i α)
  have hbound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∑ α, ‖c i α‖ ^ 2 ≤ A + ε := by
    have ht : Tendsto (fun δ : ℝ => (1 + δ) ^ 2 * (A + δ))
        (𝓝[>] 0) (𝓝 A) := by
      have hh : Continuous (fun δ : ℝ => (1 + δ) ^ 2 * (A + δ)) := by fun_prop
      simpa only [add_zero, one_pow, one_mul] using
        (hh.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδbound⟩ :=
      (hpos.and (ht.eventually (gt_mem_nhds (by linarith : A < A + ε)))).exists
    filter_upwards [hop δ hδ, henergy δ hδ] with i hi hei
    obtain ⟨d, hd, hdn⟩ := exists_ball_mixed_gradient_joint_l2_bound
      (g i) (hg i) (o i) hR (q i) (v i) (hq i) (hv i) hi
    have hcd : c i = d := funext fun α => Lp.ext ((hc i α).trans (hd α).symm)
    rw [hcd]
    exact (hdn.trans (mul_le_mul_of_nonneg_left hei (sq_nonneg (1 + δ)))).trans hδbound.le
  obtain ⟨σ, w, hσ, hw, ht⟩ := exists_weak_l2_family_subsequence_of_joint_energy
    μs e hμ c hA hbound
  refine ⟨σ, w, hσ, hw, ?_⟩
  intro α S
  apply (ht α S).congr'
  apply Eventually.of_forall
  intro i
  apply integral_congr_ae
  filter_upwards [hc (σ i) α] with x hx
  rw [hx]
end DifferentialGeometry
