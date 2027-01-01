/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.PointedCompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.IsometryTransport

/-! Actual unit-normalized measured convergence on a prescribed proper pointed limit.
The same source maps retain all radii, overlap controls, null spheres and sharp
Bishop--Gromov comparison at every center. No uniqueness of the measure is claimed.
Source: CC I(1.5), Theorems1.6 and1.10; BBI Theorem8.1.7. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry BonnetMyers _root_.Metric
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal _root_.Topology
private theorem map_weighted_probability_comp
    {A Z Y : Type*} [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace Y]
    (P : ProbabilityMeasure A) (w : ℝ≥0) (f : A → Z) (e : Z → Y)
    (hf : Measurable f) (he : Measurable e) :
    (w • (P.map f).toFiniteMeasure).map e = w • (P.map (e ∘ f)).toFiniteMeasure := by
  rw [FiniteMeasure.map_smul _ he.aemeasurable]
  congr 1
  apply FiniteMeasure.toMeasure_injective
  exact Measure.map_map he hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual normalized source measures and the same approximation maps can be
constructed on a prescribed proper pointed limit. -/
theorem exists_normalized_riemannian_exhaustion_on_limit_with_comparison_family
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (Q : Set ℝ) (hQ : ∀ q' ∈ Q, 0 ≤ q')
    (hRicQ : ∀ q' ∈ Q, ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q' ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y)
    (hlim :
      let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
      let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball p 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball p (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = p) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall p (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball p (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
          (∀ m, Tendsto (ε m) atTop (𝓝 0)) ∧
          (∀ m n x, dist (F m n x) (F (m + 1) n (Set.inclusion
            (show riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) ⊆
              riemannianClosedBallOf (g (φ n)) (o (φ n)) (R (m + 1)) from
              fun _ hx => hx.trans
                (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m)))) x)) ≤ ε m n) ∧
          (∀ m, Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) (R m)) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) (R m)
                (zero_lt_one.trans (hR m))).map (F m n)).toFiniteMeasure)
            atTop (𝓝 (νR m))) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m), Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) r) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr).map
                (F m n ∘ Set.inclusion (show
                  riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
                    riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
                    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))).toFiniteMeasure)
            atTop (𝓝 ((νR m).restrict (ball p r)))) ∧
          (∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m),
            let : Nonempty Y := ⟨p⟩
            let P : ℕ → ProbabilityMeasure Y := fun n =>
              (riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr).map
                (F m n ∘ Set.inclusion (show
                  riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
                    riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
                    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))
            let w : ℕ → ℝ≥0 := fun n =>
              (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) r) /
                riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                  (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal
            Tendsto w atTop (𝓝 (((νR m).restrict (ball p r)).mass)) ∧
              Tendsto P atTop (𝓝 (((νR m).restrict (ball p r)).normalize))) ∧
          (∀ q' ∈ Q, ∀ z : Y, ∀ r s : ℝ, 0 < r → r ≤ s →
            ν (closedBall z s) ≤
              ENNReal.ofReal (hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) s /
                hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) r) * ν (closedBall z r)) := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ, hφ, Z, mZ, pZ, hex⟩ := exists_normalized_riemannian_exhaustion_with_comparison_family
    M g hg o hq R hR hmono hRtop hRic Q hQ hRicQ
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨b, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim, hFb,
    hdist, hdense, hεlim, hε, hweak, hsmall, hsphere, _, hcomp⟩ := hex
  let : IsLocallyFiniteMeasure ν := hloc
  have hZ := tendstoPointedGromovHausdorff_of_riemannian_exhaustion
    (fun n => M (φ n)) (fun n => g (φ n)) (fun n => o (φ n)) b R
    (fun m => (zero_lt_one.trans (hR m)).le) hRtop F hFo δ hδlim hdist hdense
  obtain ⟨e, he⟩ := hZ.exists_isometryEquiv (hlim.comp hφ.tendsto_atTop)
  let μ : Measure Y := ν.map e
  let μR : ℕ → FiniteMeasure Y := fun m => (νR m).map e
  let G := fun m n => e ∘ F m n
  have hμloc : IsLocallyFiniteMeasure μ := Measure.isLocallyFinite_map_isometryEquiv e ν
  have hμsupp : μ.support = univ := Measure.support_map_isometryEquiv_eq_univ e ν hs
  have hμunit : μ (ball p 1) = 1 := by
    dsimp [μ]
    rw [← he, Measure.map_apply e.continuous.measurable measurableSet_ball,
      e.isometry.preimage_ball]
    exact hu
  have hμrest (m : ℕ) : (μR m : Measure Y) = μ.restrict (ball p (R m)) := by
    dsimp [μR, μ]
    rw [hr m,
      Measure.restrict_map e.continuous.measurable measurableSet_ball, ← he,
      e.isometry.preimage_ball]
  have hweakG (m : ℕ) := FiniteMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ (hweak m) e.continuous
  have hsmallG (m : ℕ) (r : ℝ) (hrpos : 0 < r) (hrR : r < R m) :=
    FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hsmall m r hrpos hrR) e.continuous
  have hsphereY (z : Y) (r : ℝ) (hrpos : 0 < r) : μ (sphere z r) = 0 := by
    dsimp [μ]
    rw [Measure.map_apply e.continuous.measurable isClosed_sphere.measurableSet, e.preimage_sphere]
    exact hsphere (e.symm z) r hrpos
  have hcompY (q' : ℝ) (hq' : q' ∈ Q) (z : Y) (r s : ℝ) (hrpos : 0 < r) (hrs : r ≤ s) :
      μ (closedBall z s) ≤
        ENNReal.ofReal (hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) s /
          hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) r) * μ (closedBall z r) := by
    dsimp [μ]
    rw [Measure.map_apply e.continuous.measurable measurableSet_closedBall,
      Measure.map_apply e.continuous.measurable measurableSet_closedBall,
      e.preimage_closedBall, e.preimage_closedBall]
    exact hcomp q' hq' (e.symm z) r s hrpos hrs
  have hsmallG' : ∀ m r (hrpos : 0 < r) (hrR : r < R m), Tendsto (fun n =>
      (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
        (riemannianBallOf (g (φ n)) (o (φ n)) r) /
        riemannianVolumeMeasure I (M (φ n)) (g (φ n))
          (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
        ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hrpos).map
          (G m n ∘ Set.inclusion (show
            riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
              riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
              fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))).toFiniteMeasure)
      atTop (𝓝 ((μR m).restrict (ball p r))) := by
    intro m r hrpos hrR
    have hh := hsmallG m r hrpos hrR
    rw [FiniteMeasure.map_restrict_ball_isometryEquiv, he] at hh
    apply hh.congr
    intro n
    exact map_weighted_probability_comp _ _ _ e
      ((hFm m n).comp (continuous_inclusion _).measurable) e.continuous.measurable
  refine ⟨φ, hφ, μ, μR, G, δ, ε, hμloc, hμsupp, hμunit, hμrest,
    (fun m n => e.continuous.measurable.comp (hFm m n)),
    (fun m n => by dsimp [G]; rw [hFo, he]), hδp, hδlim, ?_, ?_, ?_, hεlim, ?_, ?_,
    hsmallG', hsphereY, ?_, hcompY⟩
  · intro m n x
    change dist (e (F m n x)) p ≤ R m
    rw [← he, e.dist_eq]
    exact hFb m n x
  · intro m n x y
    simpa only [G, Function.comp_apply, e.dist_eq] using hdist m n x y
  · intro m n z hz
    have hz' : e.symm z ∈ ball b (R m) := by
      change dist (e.symm z) b < R m
      rw [← e.dist_eq, e.apply_symm_apply, he]
      exact hz
    obtain ⟨x, hx⟩ := hdense m n (e.symm z) hz'
    refine ⟨x, ?_⟩
    change dist (e (F m n x)) z ≤ 2 * δ m n
    rw [← e.apply_symm_apply z, e.dist_eq]
    exact hx
  · intro m n x
    simpa only [G, Function.comp_apply, e.dist_eq] using hε m n x
  · intro m
    apply (hweakG m).congr
    intro n
    exact map_weighted_probability_comp _ _ _ e (hFm m n) e.continuous.measurable
  · intro m r hrpos hrR
    let : Nonempty Y := ⟨p⟩
    apply ProbabilityMeasure.tendsto_of_smul_toFiniteMeasure_tendsto _ _
      (hsmallG' m r hrpos hrR)
    apply ((μR m).restrict_nonzero_iff (ball p r)).mpr
    intro hzero
    have hpos : 0 < μ (ball p r) :=
      (Measure.mem_support_iff_forall p).mp (by rw [hμsupp]; trivial) _
        (ball_mem_nhds _ hrpos)
    have hz : (μR m : Measure Y) (ball p r) = 0 := by
      rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hzero, ENNReal.coe_zero]
    rw [hμrest, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball hrR.le)] at hz
    exact hpos.ne' hz
/-- The prescribed fixed-comparison API, retained as a projection. -/
theorem exists_normalized_riemannian_exhaustion_on_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y)
    (hlim :
      let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
      let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball p 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball p (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = p) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall p (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball p (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
          (∀ m, Tendsto (ε m) atTop (𝓝 0)) ∧
          (∀ m n x, dist (F m n x) (F (m + 1) n (Set.inclusion
            (show riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) ⊆
              riemannianClosedBallOf (g (φ n)) (o (φ n)) (R (m + 1)) from
              fun _ hx => hx.trans
                (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m)))) x)) ≤ ε m n) ∧
          (∀ m, Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) (R m)) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) (R m)
                (zero_lt_one.trans (hR m))).map (F m n)).toFiniteMeasure)
            atTop (𝓝 (νR m))) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m), Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) r) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr).map
                (F m n ∘ Set.inclusion (show
                  riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
                    riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
                    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))).toFiniteMeasure)
            atTop (𝓝 ((νR m).restrict (ball p r)))) ∧
          (∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m),
            let : Nonempty Y := ⟨p⟩
            let P : ℕ → ProbabilityMeasure Y := fun n =>
              (riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr).map
                (F m n ∘ Set.inclusion (show
                  riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
                    riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
                    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))
            let w : ℕ → ℝ≥0 := fun n =>
              (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) r) /
                riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                  (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal
            Tendsto w atTop (𝓝 (((νR m).restrict (ball p r)).mass)) ∧
              Tendsto P atTop (𝓝 (((νR m).restrict (ball p r)).normalize))) ∧
          (∀ z : Y, ∀ r s : ℝ, 0 < r → r ≤ s →
            ν (closedBall z s) ≤
              ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
                hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) * ν (closedBall z r)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ, hφ, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim,
    hFb, hdist, hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm, hcomp⟩ :=
    exists_normalized_riemannian_exhaustion_on_limit_with_comparison_family
      M g hg o hq R hR hmono hRtop hRic {q}
      (by intro q' hq'; have heq := Set.mem_singleton_iff.mp hq'; subst q'; exact hq)
      (by
        intro q' hq'
        have heq := Set.mem_singleton_iff.mp hq'
        subst q'
        exact Eventually.of_forall hRic) p hlim
  exact ⟨φ, hφ, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim,
    hFb, hdist, hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm, hcomp q (by simp)⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
