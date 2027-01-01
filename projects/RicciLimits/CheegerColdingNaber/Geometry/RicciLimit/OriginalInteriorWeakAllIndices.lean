/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalInteriorRelaxedEnergyRecovery
import CheegerColdingNaber.Geometry.RicciLimit.OriginalJointWeakAllIndices
import CheegerColdingNaber.Geometry.RicciLimit.OriginalInteriorGramError
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicTestInputs

/-! Separating limit coordinates give unique all-index coefficients for original recovery. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original B8 data and separating coordinates on the compact limit construct
interior smooth relaxed recovery whose actual mixed-gradient tests converge
along all indices to a unique joint Green coefficient family. -/
theorem exists_original_b8_interior_recovery_with_unique_all_index_coefficients
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {r b₀ : ℝ}
    (hr : 0 ≤ r) (hrb : r < b₀) (hb₀ : b₀ < 1)
    {k : ℕ} (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i)
      (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) 8 →
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i)
        (fun y => q i y α) x = 0)
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    {Q₀ : Z → EuclideanSpace ℝ (Fin k)} (hQ₀ : Continuous Q₀)
    (hinj : Set.InjOn Q₀ (L : Set Z))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - Q₀ (e i x)‖ < ε) :
    let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
    (∀ i α β, IntegrableOn (fun x =>
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∀ f gmin : Lp ℝ 2 μ, IsMinimalRelaxedSlope μ f gmin →
    (∀ᵐ (y : L) ∂μ, r < dist p (y : Z) → f y = 0) →
    ∃ (a : ℕ → Lp ℝ 2 μ) (F : ℕ → Z → ℝ) (K : ℕ → ℝ≥0),
      (∀ m, LipschitzWith (K m) (F m)) ∧
      (∀ m, a m =ᵐ[μ] fun x => F m (x : Z)) ∧ Tendsto a atTop (𝓝 f) ∧
      ∃ u : ∀ i, M i → ℝ,
        (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
        (∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) b₀) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          (∫ x in riemannianBallOf (g i) (o i) 1, Geometry.Operator.normGradSqFun (g i) (u i) x
            ∂riemannianVolumeMeasure I (M i) (g i)) /
            (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) ≤
              ‖gmin‖ ^ 2 + η) ∧
        ∃ b : ∀ i, Lp ℝ 2
          (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _),
          (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)]
            fun x : riemannianClosedBallOf (g i) (o i) 1 => u i x) ∧
          Tendsto (fun i => ‖b i‖) atTop (𝓝 ‖f‖) ∧
          (∀ Htest : Z → ℝ, Continuous Htest →
            Tendsto (fun i => ∫ x, b i x * Htest (e i x)
              ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
              atTop (𝓝 (∫ y : L, f y * Htest (y : Z) ∂μ))) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
          (∫⁻ x : riemannianClosedBallOf (g i) (o i) 1,
            ‖u i x - F m (e i x)‖ₑ ^ 2
              ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)) ≤
                ENNReal.ofReal ε) ∧
        ∃ w : Fin k → Lp ℝ 2 (ν : Measure Z),
          (∑ α, ‖w α‖ ^ 2 ≤ ‖gmin‖ ^ 2) ∧
          (∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
            ∫ x : riemannianClosedBallOf (g i) (o i) 1,
              (g i).inner x
                (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
                (Geometry.Operator.gradFun (g i) (u i) x) * T (e i x)
              ∂(riemannianBallProbability (g i) (hg i) (o i) 1
                zero_lt_one : Measure _)) atTop
                  (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z)))) ∧
          (∀ α, ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
            (∫ z, w α z * ψ (Q₀ z) ∂(ν : Measure Z)) =
              -(∫ y : L, f y * fderiv ℝ ψ (Q₀ (y : Z))
                (EuclideanSpace.single α 1) ∂μ)) ∧
          ∀ w' : Fin k → Lp ℝ 2 (ν : Measure Z),
            (∀ α, ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
              (∫ z, w' α z * ψ (Q₀ z) ∂(ν : Measure Z)) =
                -(∫ y : L, f y * fderiv ℝ ψ (Q₀ (y : Z))
                  (EuclideanSpace.single α 1) ∂μ)) → w' = w := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hν hp f gmin hmin hfzero
  have hqi (i : ℕ) (α : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => q i y α)
      (riemannianBallOf (g i) (o i) 8) :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
      |>.comp_contMDiffOn (hq i)
  have hRic3 := (original_harmonic_gram_interior_test_inputs M g hg o hn κ hκzero hRic
    (fun i α y => q i y α) hqi hharm hGi hG).1
  obtain ⟨a, F, K, hF, hFa, ha, u, hu, huc, hus, henergy, b, hbRep, hbNorm, hbTests, hd⟩ :=
    exists_local_ricci_interior_relaxed_energy_recovery M g hg o hn zero_lt_one hr hrb hb₀
      (by simpa only [mul_one] using hRic3) e he L hL ν hνL p hν hp f gmin hmin hfzero
  refine ⟨a, F, K, hF, hFa, ha, u, hu, huc, hus, henergy,
    b, hbRep, hbNorm, hbTests, hd, ?_⟩
  obtain ⟨δ, hδ, hδzero, hRic2, hGi2, hG2⟩ :=
    exists_original_b8_interior_gram_error_sequence M g hg o hn κ hκ hκzero hRic q hGi hG
  have hsub (i : ℕ) : riemannianBallOf (g i) (o i) 2 ⊆
      riemannianBallOf (g i) (o i) 8 := fun x hx =>
    hx.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) ≤ 8))
  have hecont (i : ℕ) : Continuous (e i) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    exact (show Isometry (e i) from he i).continuous
  have hs (i : ℕ) : tsupport (u i) ⊆ riemannianBallOf (g i) (o i) 1 := by
    intro x hx
    exact (hus i hx).trans_le (ENNReal.ofReal_le_ofReal hb₀.le)
  have hbound : ∀ᶠ i in atTop, ‖b i‖ ≤ ‖f‖ + 1 :=
    (hbNorm.eventually (gt_mem_nhds (by linarith : ‖f‖ < ‖f‖ + 1))).mono
      fun _ hi => hi.le
  have hνK : ∀ᵐ z ∂(ν : Measure Z), z ∈ (L : Set Z) :=
    (mem_ae_iff_prob_eq_one L.isCompact.measurableSet).mpr hνL
  obtain ⟨w, hw, ht, hgreen⟩ :=
    exists_original_joint_weak_coefficients_all_indices M g hg o hn k
      δ hδ hδzero hRic2 q u (fun i => (hq i).mono (hsub i))
      (fun i α x hx => hharm i α x (hsub i hx)) hu huc hs
      (fun i => ⟨e i, hecont i⟩) hQ₀ hclose
      ((ν : Measure Z).comap (Subtype.val : L → Z)) (Subtype.val : L → Z) f
      (ν := ν) (sq_nonneg ‖gmin‖) L.isCompact hνK hinj
      hGi2 hG2 hν henergy b hbRep ⟨‖f‖ + 1, hbound⟩ (fun T => hbTests T T.continuous)
  refine ⟨w, hw, ht, hgreen, ?_⟩
  intro w' hw'
  funext α
  apply Lp.eq_of_integral_mul_smooth_coordinates_eq_on (ν : Measure Z)
    L.isCompact hνK Q₀ hQ₀.continuousOn hinj
  intro ψ hψ
  exact (hw' α ψ hψ).trans (hgreen α ψ hψ).symm
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
