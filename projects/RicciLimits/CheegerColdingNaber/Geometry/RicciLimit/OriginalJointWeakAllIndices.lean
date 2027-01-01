/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalJointWeakGreen
import CheegerColdingNaber.MeasureTheory.VaryingDeterminingCoordinateTests

/-! Separating limit coordinates give all-index convergence of actual mixed gradients. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- If the limiting coordinates are injective on a compact set carrying the
limit measure, original harmonic data give mixed-gradient convergence along all
source indices, with joint energy and every coordinate Green identity. -/
theorem exists_original_joint_weak_coefficients_all_indices
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)))
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k)) (v : ∀ i, M i → ℝ)
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hvc : ∀ i, HasCompactSupport (v i))
    (hvs : ∀ i, tsupport (v i) ⊆ riemannianBallOf (g i) (o i) 1)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) 1, Z))
    {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - F (e i x)‖ < ε)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ)
    {ν : ProbabilityMeasure Z} {A : ℝ} (hA : 0 ≤ A)
    {K₀ : Set Z} (hK₀ : IsCompact K₀) (hνK₀ : ∀ᵐ z ∂(ν : Measure Z), z ∈ K₀)
    (hinj : Set.InjOn F K₀) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i α β, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 2,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map
      (e i)) atTop (𝓝 ν) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ((∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (v i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) 1)) ≤ A + ε) →
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) 1
      zero_lt_one : Measure _),
    (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) 1 => v i x) →
    (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
    (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    ∃ w : Fin k → Lp ℝ 2 (ν : Measure Z),
      (∑ α, ‖w α‖ ^ 2 ≤ A) ∧
      (∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
        ∫ x : riemannianClosedBallOf (g i) (o i) 1,
          (g i).inner x (gradFun (g i) (fun y => q i y α) x)
            (gradFun (g i) (v i) x) * T (e i x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1
            zero_lt_one : Measure _)) atTop (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z)))) ∧
      ∀ α, ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
        (∫ z, w α z * ψ (F z) ∂(ν : Measure Z)) =
          -(∫ y, f y * fderiv ℝ ψ (F (j y)) (EuclideanSpace.single α 1) ∂μ) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, RiemannianBundle (TangentSpace I : M i → Type _) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  dsimp only
  intro hGi hG hμ henergy b hb hbNorm hbTests
  obtain ⟨σ, w, _, hw, _, hgreen⟩ :=
    exists_original_joint_weak_coefficients_with_coordinate_green M g hg o hn k
      δ hδ hδzero hRic q v hq hharm hv hvc hvs e hF hclose μ j f hA
      hGi hG hμ henergy b hb hbNorm hbTests
  refine ⟨w, hw, ?_, hgreen⟩
  have hop := eventually_original_vector_operator_le_one_add M g hg o hn k
    δ hδ hδzero hRic q hq hharm hGi hG
  have hunit := tendsto_original_unit_gram_errors M g hg o δ hδzero hRic q hGi hG
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) 1
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) 1)
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 2) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) 2 := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (zero_le_one : (0 : ℝ) ≤ 1) |>.mpr (by norm_num))
  have hqc (i : ℕ) (α : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => q i y α)
      (riemannianBallOf (g i) (o i) 2) :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn (hq i)
  let T (i : ℕ) (α : Fin k) : C(K i, ℝ) := ⟨_,
    ((contMDiffOn_inner_gradFun (g i) (hU i) (hqc i α) (hv i).contMDiffOn).continuousOn.mono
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
      (g i) (hg i) (o i) zero_lt_one (q i) (v i) (by simpa only [mul_one] using hq i)
        (by simpa only [mul_one] using (hv i).contMDiffOn) hi
    have hcd : c i = d := funext fun α => Lp.ext ((hc i α).trans (hd α).symm)
    rw [hcd]
    exact (hdn.trans (mul_le_mul_of_nonneg_left hei (sq_nonneg (1 + δ)))).trans hδbound.le
  intro α S
  have hcNorm : ∀ᶠ i in atTop, ‖c i α‖ ≤ Real.sqrt (A + 1) := by
    filter_upwards [hbound 1 zero_lt_one] with i hi
    have hs : ‖c i α‖ ^ 2 ≤ ∑ β, ‖c i β‖ ^ 2 :=
      Finset.single_le_sum (fun β _ => sq_nonneg ‖c i β‖) (Finset.mem_univ α)
    have hh := Real.sq_sqrt (by linarith : 0 ≤ A + 1)
    nlinarith [norm_nonneg (c i α), Real.sqrt_nonneg (A + 1)]
  let Q (i : ℕ) : C(K i, EuclideanSpace ℝ (Fin k)) :=
    ⟨fun x => q i x, ((hq i).continuousOn.mono (hKU i)).domRestrict⟩
  have hcoord (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
      Tendsto (fun i => ∫ x : K i, c i α x * ψ (Q i x) ∂(μs i : Measure (K i)))
        atTop (𝓝 (∫ z, w α z * ψ (F z) ∂(ν : Measure Z))) := by
    have hh := tendsto_harmonic_euclidean_weight_pairing_of_scalar_tests
      M g hg o zero_lt_one (fun i y => q i y α) v q
      (by simpa only [mul_one] using fun i => hqc i α)
      (by simpa only [mul_one] using hq)
      (fun i x hx => hharm i α x (hKU i
        (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal 1 from hx).le))
      hv hvc hvs (fun i => e i) (fun i => (e i).continuous) hF hclose
      μ j f (fun β => if α = β then 1 else 0) (hunit α) b hb hbNorm
      (fun T hT => hbTests ⟨T, hT⟩) ψ hψ
    have hactual : Tendsto (fun i => ∫ x : K i, ψ (q i x) *
        (g i).inner x (gradFun (g i) (fun y => q i y α) x) (gradFun (g i) (v i) x)
          ∂(μs i : Measure (K i))) atTop
        (𝓝 (∫ z, w α z * ψ (F z) ∂(ν : Measure Z))) := by
      rw [hgreen α ψ hψ]
      simpa using! hh
    apply hactual.congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    filter_upwards [hc i α] with x hx
    change ψ (q i x) * _ = c i α x * ψ (q i x)
    rw [hx, mul_comm]
  have ht := tendsto_scalar_tests_of_determining_coordinate_tests
    μs e hμ hK₀ hνK₀ Q ⟨F, hF⟩ hinj
    (by simpa only [ContinuousMap.coe_mk] using! hclose) (fun i => c i α) (w α) hcNorm hcoord S
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  apply integral_congr_ae
  filter_upwards [hc i α] with x hx
  rw [hx]
end DifferentialGeometry
