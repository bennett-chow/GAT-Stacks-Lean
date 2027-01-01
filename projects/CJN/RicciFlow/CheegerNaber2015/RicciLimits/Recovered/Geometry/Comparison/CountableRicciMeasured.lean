/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Measure.NestedBallMap
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.HausdorffRestriction
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.HausdorffBallCapture
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.CountableRicciRealization
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.UnitNormalizedMeasure
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.CountableCompatible

/-! One countable family of actual unit-normalized Ricci-ball limits.
The original adjacent inclusions determine compatible isometries and basepoints;
normalization is performed on that same subsequence without further extraction.
This is a compact-family step toward CC I, Theorems 1.6 and 1.10. -/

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

/-- One extraction has unit normalization, compatible maps and measures, and interior capture. -/
theorem exists_countable_unit_normalized_riemannianBall_subseq
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 1 < R m) (hmono : StrictMono R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : ℕ → Type) (_ : ∀ m, MetricSpace (Z m)) (_ : ∀ m, CompactSpace (Z m)),
        let : ∀ m, MeasurableSpace (Z m) := fun m => borel (Z m)
        let : ∀ m, BorelSpace (Z m) := fun _ => ⟨rfl⟩
        ∃ (e : ∀ m n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Z m)
          (L : ∀ m, TopologicalSpace.NonemptyCompacts (Z m))
          (j : ∀ m, L m → L (m + 1)) (p : ∀ m, L m) (μ : ∀ m, FiniteMeasure (Z m)),
          (∀ m n x y, edist (e m n x) (e m n y) =
            riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))) ∧
          (∀ m, Isometry (j m)) ∧ (∀ m, j m (p m) = p (m + 1)) ∧
          (∀ m, Tendsto (fun n => hausdorffDist (range (e m n)) (L m : Set (Z m)))
            atTop (𝓝 0)) ∧
          (∀ m, Tendsto (fun n => e m n ⟨o (φ n), by
            change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal (R m)
            rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 (p m : Z m))) ∧
          (∀ m, Tendsto (fun n => hausdorffDist
            (range fun x => (e m n x, e (m + 1) n (Set.inclusion
              (show riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) ⊆
                riemannianClosedBallOf (g (φ n)) (o (φ n)) (R (m + 1)) from
                fun _ hx => hx.trans
                  (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m)))) x)))
            (range fun x : L m => ((x : Z m), (j m x : Z (m + 1))))) atTop (𝓝 0)) ∧
          (∀ m, Tendsto (fun n =>
            (riemannianVolumeMeasure I (M (φ n)) (g (φ n))
              (riemannianBallOf (g (φ n)) (o (φ n)) (R m)) /
              riemannianVolumeMeasure I (M (φ n)) (g (φ n))
                (riemannianBallOf (g (φ n)) (o (φ n)) 1)).toNNReal •
              ((riemannianBallProbability (g (φ n)) (hg (φ n)) (o (φ n)) (R m)
                (zero_lt_one.trans (hR m))).map (e m n)).toFiniteMeasure)
            atTop (𝓝 (μ m))) ∧
          (∀ m, (μ m : Measure (Z m)).support = (L m : Set (Z m))) ∧
          (∀ m, μ m (ball (p m : Z m) 1) = 1) ∧
          (∀ m, μ m (ball (p m : Z m) (R m)) = (μ m).mass) ∧
          (∀ m z, z ∈ (L m : Set (Z m)) → ∀ r : ℝ, 0 < r →
            dist z (p m : Z m) + r < R m → (μ m : Measure (Z m)) (sphere z r) = 0) ∧
          (∀ m, (L m : Set (Z m)) ⊆ closedBall (p m : Z m) (R m)) ∧
          (∀ m, ball (p (m + 1) : Z (m + 1)) (R m) ∩ (L (m + 1) : Set (Z (m + 1))) ⊆
            range (fun x : L m => (j m x : Z (m + 1)))) ∧
          (∀ m, ((μ m).comap (Subtype.val : L m → Z m)).map
            (fun x => (j m x : Z (m + 1))) =
              (μ (m + 1)).restrict (ball (p (m + 1) : Z (m + 1)) (R m))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨ψ, hψ, hex⟩ := exists_countable_riemannianBall_realizations_subseq
    M g hg o hq R (fun m => (zero_lt_one.trans (hR m)).le) hRic
  choose Z mZ cZ e he L hL using hex
  let : ∀ m, MetricSpace (Z m) := mZ
  let : ∀ m, CompactSpace (Z m) := cZ
  let : ∀ m, MeasurableSpace (Z m) := fun m => borel (Z m)
  let : ∀ m, BorelSpace (Z m) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let X (m n : ℕ) : Type _ := ↥(riemannianClosedBallOf (g (ψ n)) (o (ψ n)) (R m))
  let : ∀ m n, CompactSpace (X m n) :=
    fun m n => isCompact_iff_compactSpace.mp ((hg (ψ n)).closedEBall_isCompact (o (ψ n)) (R m))
  let oi (m n : ℕ) : X m n := ⟨o (ψ n), by
    change riemannianEDistOf (g (ψ n)) (o (ψ n)) (o (ψ n)) ≤ ENNReal.ofReal (R m)
    rw [riemannianEDistOf_self]; exact bot_le⟩
  let : ∀ m n, Nonempty (X m n) := fun m n => ⟨oi m n⟩
  let inc (m n : ℕ) : X m n → X (m + 1) n := Set.inclusion
    (fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hmono.monotone (Nat.le_succ m))))
  have hi (m n : ℕ) : Isometry (inc m n) := fun _ _ => rfl
  have hed (n : ℕ) (x y : M n) : edist x y = riemannianEDistOf (g n) x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso (m n : ℕ) : Isometry (e m n) :=
    fun x y => (he m n x y).trans (hed (ψ n) x y).symm
  let σ (m n : ℕ) : ProbabilityMeasure (X m n) :=
    riemannianBallProbability (g (ψ n)) (hg (ψ n)) (o (ψ n)) (R m)
      (zero_lt_one.trans (hR m))
  obtain ⟨χ, hχ, j, ν, p, hj, hgraph, hν, _, hp, hjp, _⟩ :=
    exists_countable_compatible_measured_subseq X Z inc hi e heiso L hL oi
      (fun _ _ => rfl) σ
  let μ (m : ℕ) : FiniteMeasure (Z m) :=
    (ν m (closedBall (p m : Z m) 1))⁻¹ • (ν m).toFiniteMeasure
  have hnorm (m : ℕ) := unit_normalized_limit_of_riemannianBall_realization
    (fun n => M (ψ (χ n))) (fun n => g (ψ (χ n))) (fun n => hg (ψ (χ n)))
    (fun n => o (ψ (χ n))) hq (hR m) (fun n => hRic (ψ (χ n)))
    (fun n => e m (χ n)) (fun n => he m (χ n)) (L m) (ν m) (p m)
    ((hL m).comp hχ.tendsto_atTop) (hν m) (hp m)
  let w (m n : ℕ) : ℝ≥0 :=
    (riemannianVolumeMeasure I (M (ψ (χ n))) (g (ψ (χ n)))
      (riemannianBallOf (g (ψ (χ n))) (o (ψ (χ n))) (R m)) /
      riemannianVolumeMeasure I (M (ψ (χ n))) (g (ψ (χ n)))
        (riemannianBallOf (g (ψ (χ n))) (o (ψ (χ n))) 1)).toNNReal
  let ρ (m n : ℕ) : FiniteMeasure (X m (χ n)) := w m n • (σ m (χ n)).toFiniteMeasure
  have hmapped (m n : ℕ) : (ρ m n).map (e m (χ n)) =
      w m n • ((σ m (χ n)).map (e m (χ n))).toFiniteMeasure := by
    rw [show ρ m n = w m n • (σ m (χ n)).toFiniteMeasure from rfl,
      FiniteMeasure.map_smul _ (heiso m (χ n)).continuous.measurable.aemeasurable]
    rfl
  have hρ (m : ℕ) : Tendsto (fun n => (ρ m n).map (e m (χ n))) atTop (𝓝 (μ m)) := by
    simpa only [hmapped] using (hnorm m).1
  have hcompat (m : ℕ) : ((μ m).comap (Subtype.val : L m → Z m)).map
      (fun x => (j m x : Z (m + 1))) =
        (μ (m + 1)).restrict (ball (p (m + 1) : Z (m + 1)) (R m)) := by
    apply FiniteMeasure.map_comap_eq_restrict_of_compact_graphs
      (fun n => X m (χ n)) (fun n => e m (χ n))
      (fun n => e (m + 1) (χ n) ∘ inc m (χ n))
      (fun n => (heiso m (χ n)).continuous)
      (fun n => ((heiso (m + 1) (χ n)).comp (hi m (χ n))).continuous)
      (L m) (fun x => (j m x : Z (m + 1)))
      (continuous_subtype_val.comp (hj m).continuous) (ρ m)
      (fun n => (ρ (m + 1) n).map (e (m + 1) (χ n))) (μ m) (μ (m + 1))
      (hρ m) (hρ (m + 1)) (hgraph m) (hp (m + 1)) tendsto_const_nhds
    · exact (hnorm (m + 1)).2.2.2.2 (p (m + 1)) (p (m + 1)).property (R m)
        (zero_lt_one.trans (hR m))
        (by simpa only [dist_self, zero_add] using hmono (Nat.lt_succ_self m))
    · exact Eventually.of_forall fun n => map_unit_normalized_riemannianBallProbability_restrict
        (g (ψ (χ n))) (hg (ψ (χ n))) (o (ψ (χ n))) (zero_lt_one.trans (hR m))
        (hmono.monotone (Nat.le_succ m)) (e (m + 1) (χ n)) (he (m + 1) (χ n))
  have hbound (m : ℕ) : (L m : Set (Z m)) ⊆ closedBall (p m : Z m) (R m) := by
    intro z hz
    obtain ⟨x, hx⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist
      (fun n => X m (χ n)) (fun n => ⟨e m (χ n), (heiso m (χ n)).continuous⟩)
      ((hL m).comp hχ.tendsto_atTop) hz
    apply le_of_tendsto (hx.dist (hp m))
    exact Eventually.of_forall fun n => by
      change dist (e m (χ n) (x n)) (e m (χ n) (oi m (χ n))) ≤ R m
      rw [(heiso m (χ n)).dist_eq]
      apply (edist_le_ofReal (zero_lt_one.trans (hR m)).le).mp
      change edist (x n : M (ψ (χ n))) (o (ψ (χ n))) ≤ ENNReal.ofReal (R m)
      rw [hed, riemannianEDistOf_comm]
      exact (x n).property
  have hcapture (m : ℕ) :
      ball (p (m + 1) : Z (m + 1)) (R m) ∩ (L (m + 1) : Set (Z (m + 1))) ⊆
        range (fun x : L m => (j m x : Z (m + 1))) := by
    apply ball_inter_subset_range_of_compact_graphs
      (fun n => X m (χ n)) (fun n => X (m + 1) (χ n))
      (fun n => inc m (χ n)) (fun n => (hi m (χ n)).continuous)
      (fun n => e m (χ n)) (fun n => (heiso m (χ n)).continuous)
      (fun n => e (m + 1) (χ n)) (fun n => heiso (m + 1) (χ n))
      (L m) (L (m + 1)) (fun x => (j m x : Z (m + 1)))
      (continuous_subtype_val.comp (hj m).continuous) (hgraph m)
      ((hL (m + 1)).comp hχ.tendsto_atTop) (fun n => oi (m + 1) (χ n))
      (p (m + 1)) (hp (m + 1)) (R m)
    intro n y hy
    have hy' : (y : M (ψ (χ n))) ∈ riemannianClosedBallOf (g (ψ (χ n)))
        (o (ψ (χ n))) (R m) := by
      change riemannianEDistOf (g (ψ (χ n))) (o (ψ (χ n))) y ≤ ENNReal.ofReal (R m)
      rw [← hed, edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (show dist (y : M (ψ (χ n))) (o (ψ (χ n))) ≤ R m from hy.le)
    exact ⟨⟨y, hy'⟩, rfl⟩
  exact ⟨ψ ∘ χ, hψ.comp hχ, Z, mZ, cZ, (fun m n => e m (χ n)), L, j, p, μ,
    (fun m n => he m (χ n)), hj, hjp, (fun m => (hL m).comp hχ.tendsto_atTop), hp,
    hgraph, (fun m => (hnorm m).1), (fun m => (hnorm m).2.1),
    (fun m => (hnorm m).2.2.1), (fun m => (hnorm m).2.2.2.1),
    (fun m => (hnorm m).2.2.2.2), hbound, hcapture, hcompat⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
