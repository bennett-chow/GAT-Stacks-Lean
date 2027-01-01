/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalSmoothRelaxedEnergyRecovery
import CheegerColdingNaber.Analysis.Integration.CutoffBallAverageEnergy
import CheegerColdingNaber.Analysis.Elliptic.ScaledRicciCutoffGap
import CheegerColdingNaber.MeasureTheory.VaryingL2Collar
import CheegerColdingNaber.MeasureTheory.L2CutoffError

/-! Smooth relaxed recovery supported inside the original controlled ball. -/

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

/-- An interior-supported relaxed-domain function has smooth recovery supported
strictly inside the original controlled balls, with the exact upper-energy bound and
strong measured realization. All original source indices are retained. -/
theorem exists_local_ricci_interior_relaxed_energy_recovery
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {R r b₀ : ℝ} (hR : 0 < R)
    (hr : 0 ≤ r) (hrb : r < b₀) (hb₀ : b₀ < R)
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
    let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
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
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp f gmin hmin hfzero
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  let μs (i : ℕ) := riemannianBallProbability (g i) (hg i) (o i) R hR
  let ps (i : ℕ) := e i ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  obtain ⟨a, F, K, hF, hFa, ha, u, hu, huc, henergy, b, hbRep, hbNorm, hbTests, hdouble⟩ :=
    exists_local_ricci_smooth_relaxed_energy_recovery M g hg o hR hRic
      e he L hL ν hνL p hν hp f gmin hmin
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
  have hemeas (i : ℕ) : Measurable (e i) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    have hi : Isometry (e i) := he i
    exact hi.continuous.measurable
  let s := (r + b₀) / 2
  have hrs : r < s := by dsimp only [s]; linarith
  have hsb : s < b₀ := by dsimp only [s]; linarith
  have hs : 0 < s := hr.trans_lt hrs
  have hball (i : ℕ) (x : riemannianClosedBallOf (g i) (o i) R) :
      dist (ps i) (e i x) < s ↔ (x : M i) ∈ riemannianBallOf (g i) (o i) s := by
    change _ ↔ riemannianEDistOf (g i) (o i) (x : M i) < ENNReal.ofReal s
    rw [← he i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩ x, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hs).symm
  let S (i : ℕ) : Set (riemannianClosedBallOf (g i) (o i) R) :=
    Subtype.val ⁻¹' (riemannianBallOf (g i) (o i) s)ᶜ
  have hS (i : ℕ) : MeasurableSet (S i) :=
    ((isOpen_lt (continuous_riemannianEDist (g i) (o i))
      continuous_const).measurableSet.compl).preimage measurable_subtype_coe
  have hSeq (i : ℕ) : S i = {x | s ≤ dist (ps i) (e i x)} := by
    ext x
    change (¬(x : M i) ∈ riemannianBallOf (g i) (o i) s) ↔ _
    rw [← hball]
    exact not_lt
  have hbDouble : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖b i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure _)) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hdouble ε hε] with m hm
    filter_upwards [hm] with i hi
    convert hi using 1
    apply lintegral_congr_ae
    filter_upwards [hbRep i] with x hx
    rw [hx]
  have hmass : Tendsto (fun i => ∫ x in S i, (b i x) ^ 2 ∂(μs i : Measure _))
      atTop (𝓝 0) := by
    simpa only [hSeq] using
      tendsto_collar_integral_sq_zero_of_mean_square_realization μs μ e hemeas
        (Subtype.val : L → Z) hemb.measurable.aemeasurable ν hmap hν F
        (fun m => (hF m).continuous) a f hFa ha b hbDouble p ps hp hrs hfzero
  have hmassEq (i : ℕ) :
      (∫ x in S i, (b i x) ^ 2 ∂(μs i : Measure _)) =
        ∫ x in S i, (u i x) ^ 2 ∂(μs i : Measure _) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (hbRep i)] with x hx
    rw [hx]
  let C := Analysis.ricciCutoffGapBound (Module.finrank ℝ E) / (b₀ - s) ^ 2
  let Good (i : ℕ) := ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (2 * R))
    (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R ^ 2)
  have hgood : ∀ᶠ i in atTop, Good i := by
    filter_upwards [hRic R⁻¹ (inv_pos.mpr hR)] with i hi
    intro x hx v
    have hx3 : x ∈ riemannianBallOf (g i) (o i) (3 * R) :=
      (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (2 * R) from hx).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith))
    convert hi x hx3 v using 1
    ring
  have hcut (i : ℕ) : ∃ χ : M i → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianBallOf (g i) (o i) b₀ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (Good i → EqOn χ (fun _ => 1) (riemannianBallOf (g i) (o i) s) ∧
        ∀ x, Geometry.Operator.normGradSqFun (g i) χ x ≤ C) := by
    by_cases hi : Good i
    · obtain ⟨χ, hχ, hχc, hχs, hχ01, hχone, hχg, _⟩ :=
        exists_smooth_ricci_cutoff_between_radii_at_scale (g i) (hg i) hn (o i) hR hs.le hsb
          (by linarith) hi
      refine ⟨χ, hχ, hχc, ?_, hχ01, fun _ => ⟨?_, hχg⟩⟩
      · intro x hx
        exact (hχs hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hs.trans hsb)).mpr
          (by linarith))
      · intro x hx
        exact hχone (show riemannianEDistOf (g i) (o i) x ≤ ENNReal.ofReal s from hx.le)
    · refine ⟨0, contMDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
      · simp only [tsupport_zero, empty_subset]
      · intro x
        exact ⟨le_rfl, zero_le_one⟩
      · exact fun h => (hi h).elim
  choose χ hχ hχc hχs hχ01 hχgood using hcut
  let V (i : ℕ) (x : M i) := χ i x * u i x
  have hV (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (V i) := (hχ i).mul (hu i)
  have hVc (i : ℕ) : HasCompactSupport (V i) := (hχc i).mul_right
  have hVs (i : ℕ) : tsupport (V i) ⊆ riemannianBallOf (g i) (o i) b₀ :=
    tsupport_mul_subset_left.trans (hχs i)
  have hmem (i : ℕ) : MemLp
      (fun x : riemannianClosedBallOf (g i) (o i) R => V i x) 2 (μs i : Measure _) := by
    let : CompactSpace (riemannianClosedBallOf (g i) (o i) R) :=
      isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
    exact ContinuousMap.memLp _ ℝ
      (⟨_, (hV i).continuous.comp continuous_subtype_val⟩ :
        C(riemannianClosedBallOf (g i) (o i) R, ℝ))
  let d (i : ℕ) := (hmem i).toLp _
  have hdRep (i : ℕ) : d i =ᵐ[(μs i : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) R => V i x := (hmem i).coeFn_toLp
  have hnormSq : Tendsto (fun i => ‖d i - b i‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) ?_ hmass
    filter_upwards [hgood] with i hi
    apply Lp.norm_cutoff_sub_sq_le_collar (b i) (d i) (χ := fun x => χ i (x : M i)) (hS i)
    · filter_upwards [hdRep i, hbRep i] with x hx hb
      change d i x = χ i x * u i x at hx
      simpa only [hb] using hx
    · exact Eventually.of_forall fun x => hχ01 i x
    · apply Eventually.of_forall
      intro x hx
      apply (hχgood i hi).1
      exact not_not.mp hx
  have hperturb : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫⁻ x : riemannianClosedBallOf (g i) (o i) R, ‖V i x - u i x‖ₑ ^ 2
        ∂(μs i : Measure _)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hnormSq.eventually (gt_mem_nhds hε)] with i hi
    have heq : (∫⁻ x : riemannianClosedBallOf (g i) (o i) R,
        ‖V i x - u i x‖ₑ ^ 2 ∂(μs i : Measure _)) =
        ENNReal.ofReal (‖d i - b i‖ ^ 2) := by
      rw [Lp.ofReal_norm_sub_sq_eq_lintegral]
      apply lintegral_congr_ae
      filter_upwards [hdRep i, hbRep i] with x hx hb
      rw [hx, hb]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal hi.le
  have hVdouble := mean_square_approximation_of_lintegral_error
    (fun i => (μs i : Measure _))
    (fun i (x : riemannianClosedBallOf (g i) (o i) R) => u i x)
    (fun i (x : riemannianClosedBallOf (g i) (o i) R) => V i x)
    (fun m i (x : riemannianClosedBallOf (g i) (o i) R) => F m (e i x))
    (fun i => (((hV i).continuous.sub (hu i).continuous).comp
      continuous_subtype_val).measurable.aemeasurable) hperturb hdouble
  have hdDouble : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖d i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure _)) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [hVdouble ε hε] with m hm
    filter_upwards [hm] with i hi
    convert hi using 1
    apply lintegral_congr_ae
    filter_upwards [hdRep i] with x hx
    rw [hx]
  have hdNorm := tendsto_norm_of_mean_square_realization μs μ e
    (fun i => (hemeas i).aemeasurable) (Subtype.val : L → Z) hemb.measurable.aemeasurable
    ν hmap hν F (fun m => (hF m).continuous) a f hFa ha d hdDouble
  have hdTests (Htest : Z → ℝ) (hHtest : Continuous Htest) :=
    tendsto_integral_mul_continuous_of_mean_square_realization μs μ e
      (fun i => (hemeas i).aemeasurable) (Subtype.val : L → Z) hemb.measurable.aemeasurable
      ν hmap hν F (fun m => (hF m).continuous) a f hFa ha d hdDouble Htest hHtest
  refine ⟨a, F, K, hF, hFa, ha, V, hV, hVc, hVs, ?_, d, hdRep, hdNorm, hdTests, hVdouble⟩
  intro η hη
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpoly : Tendsto (fun n => (1 + δ n) * (‖gmin‖ ^ 2 + δ n))
      atTop (𝓝 (‖gmin‖ ^ 2)) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hδlim).mul
        ((tendsto_const_nhds (x := ‖gmin‖ ^ 2)).add hδlim)
  obtain ⟨n, hnclose⟩ := (hpoly.eventually (gt_mem_nhds
    (show ‖gmin‖ ^ 2 < ‖gmin‖ ^ 2 + η / 2 by linarith))).exists
  have hcost : Tendsto (fun i => (1 + (δ n)⁻¹) * C *
      ∫ x in S i, (b i x) ^ 2 ∂(μs i : Measure _)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmass.const_mul ((1 + (δ n)⁻¹) * C)
  filter_upwards [hgood, henergy (δ n) (hδ n),
    hcost.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity))] with i hi hEi hCi
  have hbnd := average_normGradSq_cutoff_mul_le_collar_l2 (g i) (hg i) (o i) hR
    (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const)
    (hu i) (huc i) (hχ i) (hχc i) (fun x _ => hχ01 i x) (hχgood i hi).1 (hδ n)
    (fun x _ => (hχgood i hi).2 x)
  change _ ≤ (1 + δ n) * _ + (1 + (δ n)⁻¹) * C *
    ∫ x in S i, (u i x) ^ 2 ∂(μs i : Measure _) at hbnd
  rw [← hmassEq i] at hbnd
  have hscale := mul_le_mul_of_nonneg_left hEi
    (show 0 ≤ 1 + δ n by positivity)
  exact hbnd.trans (by linarith)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
