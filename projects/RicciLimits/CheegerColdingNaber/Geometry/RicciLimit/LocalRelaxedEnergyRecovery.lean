/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecoverySequence
import CheegerColdingNaber.Analysis.Sobolev.MinimalSlopeRecovery
import CheegerColdingNaber.MeasureTheory.DiagonalEnergyRecovery
import CheegerColdingNaber.MeasureTheory.VaryingL2ContinuousTests

/-! Upper-energy recovery of actual relaxed-domain functions on the original manifolds. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every minimal relaxed slope on the actual measured limit has upper-energy
recovery on the original manifolds, with explicit double mean-square realization
convergence to the same L2 class and no discarded source indices. -/
theorem exists_local_ricci_relaxed_energy_recovery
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
      ∃ (u : ∀ i, M i → ℝ) (C : ℕ → ℝ≥0),
        (∀ i x y, edist (u i x) (u i y) ≤
          (C i : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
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
  have hemb : MeasurableEmbedding (Subtype.val : L → Z) :=
    MeasurableEmbedding.subtype_coe L.isCompact.measurableSet
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : L → Z) = (L : Set Z) from Subtype.range_coe]
    exact (mem_ae_iff_prob_eq_one L.isCompact.measurableSet).mpr hνL)
  have hmap : μ.map (Subtype.val : L → Z) = (ν : Measure Z) := by
    calc
      μ.map (Subtype.val : L → Z) = (ν : Measure Z).restrict
          (range (Subtype.val : L → Z)) := hemb.map_comap _
      _ = (ν : Measure Z) := by
        rw [Subtype.range_coe]
        exact Measure.restrict_eq_self_of_ae_mem
          ((mem_ae_iff_prob_eq_one L.isCompact.measurableSet).mpr hνL)
  obtain ⟨a, c, V, K, hV, hVa, hcRep, ha, hc, henergyV⟩ := hmin.exists_lipschitz_recovery
  have hext (m : ℕ) : ∃ F : Z → ℝ, LipschitzWith (K m) F ∧
      F ∘ (Subtype.val : L → Z) = V m := by
    let V₀ := Function.extend (Subtype.val : L → Z) (V m) (fun _ => 0)
    have hV₀ (x : L) : V₀ x = V m x := Subtype.val_injective.extend_apply _ _ x
    have hlocal : LipschitzOnWith (K m) V₀ (L : Set Z) := by
      intro x hx y hy
      simpa only [hV₀ ⟨x, hx⟩, hV₀ ⟨y, hy⟩, Subtype.edist_eq] using hV m ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨F, hF, hVF⟩ := hlocal.extend_real
    refine ⟨F, hF, ?_⟩
    funext x
    exact (hVF x.property).symm.trans (hV₀ x)
  choose F hF hFV using hext
  let energy (i : ℕ) (u : M i → ℝ) :=
    (∫ x in riemannianBallOf (g i) (o i) R, Geometry.Operator.normGradSqFun (g i) u x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R)
  have hsource (m : ℕ) := exists_local_ricci_pointwise_energy_recovery_sequence
    M g hg o hR hRic e he L hL ν hνL p (F m) (hF m) hν hp
  choose u C hClim hLip happ henergy using hsource
  have hFa (m : ℕ) : a m =ᵐ[μ] fun x => F m (x : Z) := by
    simpa only [← hFV m, Function.comp_def] using (hVa m).symm
  have hEm : Tendsto (fun m => ∫ x : L,
      (pointwiseLipschitz (F m ∘ (Subtype.val : L → Z)) x).toReal ^ 2 ∂μ)
      atTop (𝓝 (‖gmin‖ ^ 2)) := by simpa only [hFV] using henergyV
  have hemeas (i : ℕ) : AEMeasurable (e i)
      (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    have hi : Isometry (e i) := he i
    exact hi.continuous.measurable.aemeasurable
  obtain ⟨k, hk, hbound, hdouble⟩ := exists_diagonal_energy_recovery
    (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR) μ e hemeas
    (Subtype.val : L → Z) hemb.measurable.aemeasurable ν hmap hν F
    (fun m => (hF m).continuous) a f hFa ha (fun m i x => u m i x) happ
    (fun m i => energy i (u m i))
    (fun m => ∫ x : L, (pointwiseLipschitz (F m ∘ (Subtype.val : L → Z)) x).toReal ^ 2 ∂μ)
    (‖gmin‖ ^ 2) henergy hEm
  have huMem (i : ℕ) : MemLp (fun x : riemannianClosedBallOf (g i) (o i) R => u (k i) i x) 2
      (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    let : CompactSpace (riemannianClosedBallOf (g i) (o i) R) :=
      isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
    have hLipu : LipschitzWith (C (k i) i) (u (k i) i) := hLip (k i) i
    exact ContinuousMap.memLp _ ℝ
      (⟨_, hLipu.continuous.comp continuous_subtype_val⟩ :
        C(riemannianClosedBallOf (g i) (o i) R, ℝ))
  let b (i : ℕ) := (huMem i).toLp _
  have hbRep (i : ℕ) : b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) R => u (k i) i x := (huMem i).coeFn_toLp
  have hbDouble : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖b i x - F m (e i x)‖ₑ ^ 2
        ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) ≤
          ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hdouble ε hε] with m hm
    filter_upwards [hm] with i hi
    convert hi using 1
    apply lintegral_congr_ae
    filter_upwards [hbRep i] with x hx
    rw [hx]
  have hbNorm : Tendsto (fun i => ‖b i‖) atTop (𝓝 ‖f‖) :=
    tendsto_norm_of_mean_square_realization
      (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR) μ e hemeas
      (Subtype.val : L → Z) hemb.measurable.aemeasurable ν hmap hν F
      (fun m => (hF m).continuous) a f hFa ha b hbDouble
  have hbTests (Htest : Z → ℝ) (hHtest : Continuous Htest) :=
    tendsto_integral_mul_continuous_of_mean_square_realization
      (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR) μ e hemeas
      (Subtype.val : L → Z) hemb.measurable.aemeasurable ν hmap hν F
      (fun m => (hF m).continuous) a f hFa ha b hbDouble Htest hHtest
  exact ⟨a, F, K, hF, hFa, ha, fun i => u (k i) i, fun i => C (k i) i,
    fun i => hLip (k i) i, hbound, b, hbRep, hbNorm, hbTests, hdouble⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
