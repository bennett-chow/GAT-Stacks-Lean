/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.CountableRicciMeasured
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.PointedMeasuredExhaustion
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ExhaustionSphere
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ProbabilityWeightLimit
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Metric.PointedConvergence

import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.WeightedRicciLimit
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ExhaustionComparison

/-! Actual Ricci-lower-bounded manifolds yield one proper pointed measured exhaustion.
All source volumes use the common unit-ball denominator. The measurable maps preserve
basepoints and simultaneously control distance errors, density, overlap and weak limits.
Every center satisfies sharp hyperbolic ball comparison.
Every smaller positive radius retains its actual volume ratio and canonical probability
limit through the same maps. All positive-radius spheres in the global limit are null.
Source: Cheeger–Colding I, (1.5), Theorems 1.6 and 1.10. -/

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

theorem exists_normalized_riemannian_exhaustion_with_comparison_family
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
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q' ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
        let : MeasurableSpace Y := borel Y
        let : BorelSpace Y := ⟨rfl⟩
        ∃ (b : Y) (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball b 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball b (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = b) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall b (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball b (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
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
            atTop (𝓝 ((νR m).restrict (ball b r)))) ∧
          (∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m),
            let : Nonempty Y := ⟨b⟩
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
            Tendsto w atTop (𝓝 (((νR m).restrict (ball b r)).mass)) ∧
              Tendsto P atTop (𝓝 (((νR m).restrict (ball b r)).normalize))) ∧
          (∀ q' ∈ Q, ∀ z : Y, ∀ r s : ℝ, 0 < r → r ≤ s →
            ν (closedBall z s) ≤
              ENNReal.ofReal (hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) s /
                hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) r) * ν (closedBall z r)) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨φ, hφ, Z, mZ, cZ, hex⟩ :=
    exists_countable_unit_normalized_riemannianBall_subseq M g hg o hq R hR hmono hRic
  let : ∀ m, MeasurableSpace (Z m) := fun m => borel (Z m)
  let : ∀ m, BorelSpace (Z m) := fun _ => ⟨rfl⟩
  obtain ⟨e, L, j, p, μ, he, hj, hjp, hL, hp, hgraph, hμ,
    hsupp, hunit, _, hsphere, hbound, hcap, hcompat⟩ := hex
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let X (m n : ℕ) : Type _ := ↥(riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m))
  let : ∀ m n, CompactSpace (X m n) :=
    fun m n => isCompact_iff_compactSpace.mp ((hg (φ n)).closedEBall_isCompact (o (φ n)) (R m))
  let oi (m n : ℕ) : X m n := ⟨o (φ n), by
    change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
    rw [riemannianEDistOf_self]; exact bot_le⟩
  let : ∀ m n, Nonempty (X m n) := fun m n => ⟨oi m n⟩
  let inc (m n : ℕ) : X m n → X (m + 1) n := Set.inclusion
    (fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m))))
  have hi (m n : ℕ) : Isometry (inc m n) := fun _ _ => rfl
  have hed (n : ℕ) (x y : M n) : edist x y = riemannianEDistOf (g n) x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso (m n : ℕ) : Isometry (e m n) :=
    fun x y => (he m n x y).trans (hed (φ n) x y).symm
  let w (m n : ℕ) : ℝ≥0 :=
    (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
      (riemannianBallOf (g (φ n)) (o (φ n)) (R m)) /
      riemannianVolumeMeasure I (M (φ n)) (g (φ n))
        (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal
  let σ (m n : ℕ) : FiniteMeasure (X m n) := w m n •
    (riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) (R m)
      (zero_lt_one.trans (hR m))).toFiniteMeasure
  have hσ (m : ℕ) : Tendsto (fun n => (σ m n).map (e m n)) atTop (𝓝 (μ m)) := by
    convert hμ m using 1
    funext n
    rw [FiniteMeasure.map_smul _ (heiso m n).continuous.measurable.aemeasurable]
    rfl
  obtain ⟨Y, mY, pY, hY⟩ := Metric.exists_pointed_measured_exhaustion_with_restrictions
    X Z inc hi e heiso
    L j hj p hjp oi hp hL hgraph R hmono.monotone hRtop (hR 0).le σ μ hσ hsupp
    (hunit 0) hbound hcap hcompat
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨k, b, ν, F, δ, ε, hk, _, hkp, _, hcapY, _, hloc, hs, hu, hr,
    hFm, hFo, hδp, hδlim, hFb, hdist, hdense, hεlim, hε, hweak, hweakrest⟩ := hY
  have hglobalsphere := Measure.sphere_eq_zero_of_compact_exhaustion Z L
    (fun m => (μ m : Measure (Z m))) p R hRtop k hk b hkp hcapY ν
    (fun m => (hsupp m).subset) hr (fun m z r hz hzr => hsphere m z z.property r hz hzr)
  have hlocalcomp (q' : ℝ) (hq' : q' ∈ Q) (m : ℕ) (z : L m) (r s : ℝ) (hrpos : 0 < r) (hrs : r ≤ s)
      (hmargin : dist (z : Z m) (p m : Z m) + s < R m) :
      (μ m : Measure (Z m)) (closedBall (z : Z m) s) ≤
        ENNReal.ofReal (hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) s /
          hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) r) *
          (μ m : Measure (Z m)) (closedBall (z : Z m) r) := by
    have hne : μ m ≠ 0 := by
      intro hzero
      have hh := hunit m
      rw [hzero] at hh
      norm_num at hh
    exact weighted_measured_riemannian_limit_closedBall_ratio_of_eventually_ricci
      (fun n => M (φ n)) (fun n => g (φ n)) (fun n => hg (φ n)) (fun n => o (φ n))
      (hQ q' hq') (zero_lt_one.trans (hR m))
      (hφ.tendsto_atTop.eventually (hRicQ q' hq')) (e m) (he m) (L m) (hL m)
      (μ m) (w m) hne (p m) z z.property hrpos hrs hmargin (hμ m) (hp m)
  have hglobalcomp (q' : ℝ) (hq' : q' ∈ Q) := Measure.closedBall_ratio_of_compact_exhaustion Z L
    (fun m => (μ m : Measure (Z m))) p R hRtop k hk b hkp hcapY ν
    (fun m => (hsupp m).subset) hr
    (fun r s => ENNReal.ofReal (hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) s /
      hyperbolicRadialVolume q' (Module.finrank ℝ E - 1) r)) (hlocalcomp q' hq')
  let νR (m : ℕ) := ((μ m).comap (Subtype.val : L m → Z m)).map (k m)
  have hsmallweak : ∀ m r (hr : 0 < r) (hrR : r < R m),
      Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) r) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr).map
                (F m n ∘ Set.inclusion (show
                  riemannianClosedBallOf (g (φ n)) (o (φ n)) r ⊆
                    riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) from
                    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le)))).toFiniteMeasure)
            atTop (𝓝 ((νR m).restrict (ball b r))) := by
    intro m r hr hrR
    have hs : (μ m : Measure (Z m)) (sphere (p m : Z m) r) = 0 :=
      hsphere m (p m) (p m).property r hr (by simpa only [dist_self, zero_add] using hrR)
    apply (hweakrest m r hs).congr
    intro n
    let P := riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) r hr
    let a : ℝ≥0 := (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
      (riemannianBallOf (g (φ n)) (o (φ n)) r) /
      riemannianVolumeMeasure I (M (φ n)) (g (φ n))
        (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal
    let incR : riemannianClosedBallOf (g (φ n)) (o (φ n)) r → X m n :=
      Set.inclusion (fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hrR.le))
    have hinc : Measurable incR := (continuous_inclusion _).measurable
    have hid (τ : FiniteMeasure (X m n)) : τ.map id = τ := by
      apply FiniteMeasure.toMeasure_injective
      exact Measure.map_id
    have hsmall : (a • P.toFiniteMeasure).map incR =
        (σ m n).restrict (ball (oi m n) r) := by
      have hh := map_unit_normalized_riemannianBallProbability_restrict
        (g (φ n)) (hg (φ n)) (o (φ n)) hr hrR.le
        (Z := X m n) id (fun x y => hed (φ n) x y)
      change (a • P.toFiniteMeasure).map incR =
        ((σ m n).map id).restrict (ball (oi m n) r) at hh
      simpa only [hid] using hh
    change ((σ m n).restrict (ball (oi m n) r)).map (F m n) =
      a • (P.map (F m n ∘ incR)).toFiniteMeasure
    rw [← hsmall]
    have hmap : ((a • P.toFiniteMeasure).map incR).map (F m n) =
        (a • P.toFiniteMeasure).map (F m n ∘ incR) := by
      apply FiniteMeasure.toMeasure_injective
      exact Measure.map_map (hFm m n) hinc
    rw [hmap, FiniteMeasure.map_smul _ ((hFm m n).comp hinc).aemeasurable]
    rfl
  refine ⟨φ, hφ, Y, mY, pY, b, ν, νR, F, δ, ε, hloc, hs, hu,
    (fun m => (hr m).symm), hFm, hFo, hδp, hδlim, hFb, ?_, hdense, hεlim, hε, ?_,
    hsmallweak, hglobalsphere, ?_, hglobalcomp⟩
  · intro m n x y
    have hd : dist x y =
        (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal := by
      rw [dist_edist]
      congr 1
    rw [← hd]
    exact hdist m n x y
  · intro m
    apply (hweak m).congr
    intro n
    dsimp only [σ]
    rw [FiniteMeasure.map_smul _ (hFm m n).aemeasurable]
    rfl
  · intro m r hrpos hrR
    let : Nonempty Y := ⟨b⟩
    apply ProbabilityMeasure.tendsto_of_smul_toFiniteMeasure_tendsto _ _
      (hsmallweak m r hrpos hrR)
    apply ((νR m).restrict_nonzero_iff (ball b r)).mpr
    intro hzero
    have hpos : 0 < ν (ball b r) :=
      (Measure.mem_support_iff_forall b).mp (by rw [hs]; trivial) _ (ball_mem_nhds _ hrpos)
    have hz : (νR m : Measure Y) (ball b r) = 0 := by
      rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hzero, ENNReal.coe_zero]
    change (((μ m : Measure (Z m)).comap (Subtype.val : L m → Z m)).map (k m))
      (ball b r) = 0 at hz
    rw [← hr m, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball hrR.le)] at hz
    exact hpos.ne' hz

/-- The fixed-comparison API, retained as an exact-signature projection. -/
theorem exists_normalized_riemannian_exhaustion_with_comparison
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
        let : MeasurableSpace Y := borel Y
        let : BorelSpace Y := ⟨rfl⟩
        ∃ (b : Y) (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball b 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball b (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = b) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall b (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball b (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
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
            atTop (𝓝 ((νR m).restrict (ball b r)))) ∧
          (∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m),
            let : Nonempty Y := ⟨b⟩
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
            Tendsto w atTop (𝓝 (((νR m).restrict (ball b r)).mass)) ∧
              Tendsto P atTop (𝓝 (((νR m).restrict (ball b r)).normalize))) ∧
          (∀ z : Y, ∀ r s : ℝ, 0 < r → r ≤ s →
            ν (closedBall z s) ≤
              ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
                hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) * ν (closedBall z r)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨φ, hφ, Y, mY, pY, hY⟩ := exists_normalized_riemannian_exhaustion_with_comparison_family
    M g hg o hq R hR hmono hRtop hRic {q}
    (by intro q' hq'; have heq := Set.mem_singleton_iff.mp hq'; subst q'; exact hq)
    (by
      intro q' hq'
      have heq := Set.mem_singleton_iff.mp hq'
      subst q'
      exact Eventually.of_forall hRic)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨b, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim, hFb, hdist,
    hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm, hcomp⟩ := hY
  exact ⟨φ, hφ, Y, mY, pY, b, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim,
    hFb, hdist, hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm, hcomp q (by simp)⟩

/-- The all-radius normalization API, retained as a projection. -/
theorem exists_normalized_riemannian_exhaustion
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
        let : MeasurableSpace Y := borel Y
        let : BorelSpace Y := ⟨rfl⟩
        ∃ (b : Y) (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball b 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball b (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = b) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall b (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball b (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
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
            atTop (𝓝 ((νR m).restrict (ball b r)))) ∧
          (∀ z : Y, ∀ r : ℝ, 0 < r → ν (sphere z r) = 0) ∧
          (∀ m r (hr : 0 < r) (hrR : r < R m),
            let : Nonempty Y := ⟨b⟩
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
            Tendsto w atTop (𝓝 (((νR m).restrict (ball b r)).mass)) ∧
              Tendsto P atTop (𝓝 (((νR m).restrict (ball b r)).normalize))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨φ, hφ, Y, mY, pY, hY⟩ := exists_normalized_riemannian_exhaustion_with_comparison
    M g hg o hq R hR hmono hRtop hRic
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨b, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim, hFb, hdist,
    hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm, _⟩ := hY
  exact ⟨φ, hφ, Y, mY, pY, b, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim,
    hFb, hdist, hdense, hεlim, hε, hweak, hsmall, hsphere, hnorm⟩

/-- The original cofinal-radius API, retained as a projection. -/
theorem exists_pointed_measured_riemannian_exhaustion
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y),
        let : MeasurableSpace Y := borel Y
        let : BorelSpace Y := ⟨rfl⟩
        ∃ (b : Y) (ν : Measure Y) (νR : ℕ → FiniteMeasure Y)
          (F : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Y)
          (δ ε : ℕ → ℕ → ℝ),
          IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball b 1) = 1 ∧
          (∀ m, (νR m : Measure Y) = ν.restrict (ball b (R m))) ∧
          (∀ m n, Measurable (F m n)) ∧
          (∀ m n, F m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩ = b) ∧
          (∀ m n, 0 < δ m n) ∧ (∀ m, Tendsto (δ m) atTop (𝓝 0)) ∧
          (∀ m n x, F m n x ∈ closedBall b (R m)) ∧
          (∀ m n x y, |dist (F m n x) (F m n y) -
            (riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))).toReal| ≤
              2 * δ m n) ∧
          (∀ m n z, z ∈ ball b (R m) → ∃ x, dist (F m n x) z ≤ 2 * δ m n) ∧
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
            atTop (𝓝 (νR m))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨φ, hφ, Y, mY, pY, hY⟩ := exists_normalized_riemannian_exhaustion
    M g hg o hq R hR hmono hRtop hRic
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨b, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim, hFb, hdist,
    hdense, hεlim, hε, hweak, _, _, _⟩ := hY
  exact ⟨φ, hφ, Y, mY, pY, b, ν, νR, F, δ, ε, hloc, hs, hu, hr, hFm, hFo, hδp, hδlim,
    hFb, hdist, hdense, hεlim, hε, hweak⟩

/-- Proper pointed compactness for the specified Riemannian metrics. -/
theorem exists_pointed_riemannian_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRtop : Tendsto R atTop atTop)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
    let : ∀ i, PseudoMetricSpace (M i) := fun i => SmoothRiemannianMetric.toPseudoMetricSpace (g i)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (b : Y),
        Metric.TendstoPointedGromovHausdorff (fun n => M (φ n)) (fun n => o (φ n)) b := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => SmoothRiemannianMetric.toPseudoMetricSpace (g i)
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨φ, hφ, Y, mY, pY, hex⟩ := exists_pointed_measured_riemannian_exhaustion
    M g hg o hq R hR hmono hRtop hRic
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨b, _, _, F, δ, _, _, _, _, _, _, hbase, _, hδ, _, hdist, hdense, _, _, _⟩ := hex
  exact ⟨φ, hφ, Y, mY, pY, b,
    tendstoPointedGromovHausdorff_of_riemannian_exhaustion (fun n => M (φ n))
      (fun n => g (φ n)) (fun n => o (φ n)) b R
      (fun m => (zero_lt_one.trans (hR m)).le) hRtop F hbase δ hδ hdist hdense⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
