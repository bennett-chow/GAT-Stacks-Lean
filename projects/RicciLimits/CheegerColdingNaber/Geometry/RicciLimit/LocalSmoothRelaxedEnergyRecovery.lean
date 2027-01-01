/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalRelaxedEnergyRecovery
import CheegerColdingNaber.Analysis.Sobolev.SmoothBallEnergyApproximation
import CheegerColdingNaber.MeasureTheory.MeanSquarePerturbation

/-! Smooth compact upper-energy recovery on the original manifolds. -/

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
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every actual minimal relaxed slope has smooth compactly supported
upper-energy recovery on the original manifolds, retaining strong realization
convergence, source L2 norm convergence and continuous scalar tests. -/
theorem exists_local_ricci_smooth_relaxed_energy_recovery
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∀ f gmin : Lp ℝ 2 μ, IsMinimalRelaxedSlope μ f gmin →
    ∃ (a : ℕ → Lp ℝ 2 μ) (F : ℕ → Z → ℝ) (K : ℕ → ℝ≥0),
      (∀ m, LipschitzWith (K m) (F m)) ∧
      (∀ m, a m =ᵐ[μ] fun x => F m (x : Z)) ∧ Tendsto a atTop (𝓝 f) ∧
      ∃ u : ∀ i, M i → ℝ,
        (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          (∫ x in riemannianBallOf (g i) (o i) R, Geometry.Operator.normGradSqFun (g i) (u i) x
            ∂riemannianVolumeMeasure I (M i) (g i)) /
            (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) ≤
              ‖gmin‖ ^ 2 + η) ∧
        ∃ b : ∀ i, Lp ℝ 2
          (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _),
          (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
            fun x : riemannianClosedBallOf (g i) (o i) R => u i x) ∧
          Tendsto (fun i => ‖b i‖) atTop (𝓝 ‖f‖) ∧
          (∀ Htest : Z → ℝ, Continuous Htest →
            Tendsto (fun i => ∫ x, b i x * Htest (e i x)
              ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
              atTop (𝓝 (∫ y : L, f y * Htest (y : Z) ∂μ))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
          (∫⁻ x : riemannianClosedBallOf (g i) (o i) R,
            ‖u i x - F m (e i x)‖ₑ ^ 2
              ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) ≤
                ENNReal.ofReal ε := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp f gmin hmin
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  obtain ⟨a, F, K, hF, hFa, ha, u, C, hLip, henergy, b, hbRep, hbNorm, hbTests, hdouble⟩ :=
    exists_local_ricci_relaxed_energy_recovery M g hg o hR hRic e he L hL ν hνL p
      hν hp f gmin hmin
  let δ (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hδ (i : ℕ) : 0 < δ i := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmooth (i : ℕ) := exists_smooth_ball_energy_replacement
    (g i) (hg i) (o i) hR (hLip i) (hδ i)
  choose V hV hVc herror hVenergy using hsmooth
  have hupper : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      (∫ x in riemannianBallOf (g i) (o i) R, Geometry.Operator.normGradSqFun (g i) (V i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) ≤
          ‖gmin‖ ^ 2 + η := by
    intro η hη
    filter_upwards [henergy (η / 2) (by positivity),
      hδlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))] with i hi hd
    exact (hVenergy i).trans (by linarith)
  have hperturb : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫⁻ x : riemannianClosedBallOf (g i) (o i) R, ‖V i x - u i x‖ₑ ^ 2
        ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) ≤
          ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hδlim.eventually (gt_mem_nhds hε)] with i hi
    exact (herror i).trans (ENNReal.ofReal_le_ofReal hi.le)
  have hmeas (i : ℕ) : AEMeasurable
      (fun x : riemannianClosedBallOf (g i) (o i) R => V i x - u i x)
      (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) :=
    (((hV i).continuous.sub (intrinsic_lip_cont (g i) (hLip i))).comp
      continuous_subtype_val).measurable.aemeasurable
  have hVdouble := mean_square_approximation_of_lintegral_error
    (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
    (fun i (x : riemannianClosedBallOf (g i) (o i) R) => u i x)
    (fun i (x : riemannianClosedBallOf (g i) (o i) R) => V i x)
    (fun m i (x : riemannianClosedBallOf (g i) (o i) R) => F m (e i x))
    hmeas hperturb hdouble
  have hmem (i : ℕ) : MemLp (fun x : riemannianClosedBallOf (g i) (o i) R => V i x) 2
      (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) := by
    let : CompactSpace (riemannianClosedBallOf (g i) (o i) R) :=
      isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
    exact ContinuousMap.memLp _ ℝ
      (⟨_, (hV i).continuous.comp continuous_subtype_val⟩ :
        C(riemannianClosedBallOf (g i) (o i) R, ℝ))
  let d (i : ℕ) := (hmem i).toLp _
  have hdRep (i : ℕ) : d i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) R => V i x := (hmem i).coeFn_toLp
  have hdDouble : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖d i x - F m (e i x)‖ₑ ^ 2
        ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) ≤
          ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hVdouble ε hε] with m hm
    filter_upwards [hm] with i hi
    convert hi using 1
    apply lintegral_congr_ae
    filter_upwards [hdRep i] with x hx
    rw [hx]
  have hemb : MeasurableEmbedding (Subtype.val : L → Z) :=
    MeasurableEmbedding.subtype_coe L.isCompact.measurableSet
  have hmap : μ.map (Subtype.val : L → Z) = (ν : Measure Z) := by
    calc
      μ.map (Subtype.val : L → Z) = (ν : Measure Z).restrict
          (range (Subtype.val : L → Z)) := hemb.map_comap _
      _ = (ν : Measure Z) := by
        rw [Subtype.range_coe]
        exact Measure.restrict_eq_self_of_ae_mem
          ((mem_ae_iff_prob_eq_one L.isCompact.measurableSet).mpr hνL)
  have hemeas (i : ℕ) : AEMeasurable (e i)
      (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    have hi : Isometry (e i) := he i
    exact hi.continuous.measurable.aemeasurable
  have hdNorm := tendsto_norm_of_mean_square_realization
    (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR) μ e hemeas
    (Subtype.val : L → Z) hemb.measurable.aemeasurable ν hmap hν F
    (fun m => (hF m).continuous) a f hFa ha d hdDouble
  have hdTests (Htest : Z → ℝ) (hHtest : Continuous Htest) :=
    tendsto_integral_mul_continuous_of_mean_square_realization
      (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR) μ e hemeas
      (Subtype.val : L → Z) hemb.measurable.aemeasurable ν hmap hν F
      (fun m => (hF m).continuous) a f hFa ha d hdDouble Htest hHtest
  exact ⟨a, F, K, hF, hFa, ha, V, hV, hVc, hupper, d, hdRep, hdNorm, hdTests, hVdouble⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
