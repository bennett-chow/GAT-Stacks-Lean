/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalMeasuredGeometry
import CheegerColdingNaber.MeasureTheory.AmbientSampledEnergyCover
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredSupport
import CheegerColdingNaber.Geometry.Comparison.RicciBallInterior
import CheegerColdingNaber.Geometry.Comparison.RicciBallLimitDoubling
import CheegerColdingNaber.MeasureTheory.CompactMeasureTransport

/-! Sampled coefficient-energy covers on the actual local Ricci limit.
Intrinsic doubling and sharp interior comparison are derived from the source geometry. -/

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

theorem exists_sampled_energy_cover_of_local_ricci_limit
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
    {Z : Type v} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    (F K : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A (F ∘ (Subtype.val : L → Z)))
    (hKm : Measurable (K ∘ (Subtype.val : L → Z))) {G : Set L} (hG : MeasurableSet G)
    (hK : ∀ x ∈ G, 0 ≤ K (x : Z)) (hKI : Integrable (fun x => K x ^ 2) (ν : Measure Z))
    (hlocal : ∀ x ∈ G, ∃ r : ℝ, 0 < r ∧ ∀ y : L,
      dist x y < r → |F (x : Z) - F (y : Z)| ≤ K (x : Z) * dist x y)
    {t ε : ℝ} (ht : t < R) (hε : 0 < ε)
    (hGmargin : ∀ x ∈ G, dist (x : Z) p ≤ t) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∃ β : ℝ, 0 < β ∧
      ∀ ξ χ : ℝ≥0, 0 < ξ → 0 < χ → ∀ ψ Rmax : ℝ, 0 < ψ → 0 < Rmax →
      ∀ r : ℕ → ℝ≥0, (∀ m, 0 < r m) → Tendsto (fun m => (r m : ℝ)) atTop (𝓝 0) →
      ∃ m : ℕ, (r m : ℝ) < Rmax ∧
        ∃ (J : Type v) (_ : Fintype J) (z : J → Z) (s R : J → ℝ),
          (∀ j, z j ∈ (Subtype.val : L → Z) '' G) ∧
          (∀ j, β * r m / 2 < s j ∧ 0 < s j ∧ s j < R j ∧ R j ≤ r m ∧
            (ν : Measure Z) (sphere (z j) (s j)) = 0) ∧
          (∀ j, ∀ x ∈ (L : Set Z) ∩ closedBall (z j) (R j),
            ∀ y ∈ (L : Set Z) ∩ closedBall (z j) (R j),
            (ξ : ℝ) * R j < dist x y →
              |F x - F y| ≤ min (A : ℝ) (K (z j) + χ) * dist x y) ∧
          (∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (s j),
            ∀ y ∈ closedBall (z k) (s k), min (s j) (s k) ≤ dist x y) ∧
          (ν : Measure Z) ((Subtype.val : L → Z) '' G \ ⋃ j, ball (z j) (s j)) < ENNReal.ofReal ε ∧
          (∑ j, min (A : ℝ) (K (z j) + χ) ^ 2 * (ν : Measure Z).real (ball (z j) (s j))) ≤
            (∫ x, K x ^ 2 ∂(ν : Measure Z)) +
              (ψ * (6 / β) ^ Module.finrank ℝ E + (2 * A * χ + (χ : ℝ) ^ 2)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  have hmap : μ.map Subtype.val = (ν : Measure Z) := by
    calc
      _ = (ν : Measure Z).restrict (L : Set Z) :=
        map_comap_subtype_coe (s := (L : Set Z)) L.isCompact.measurableSet (ν : Measure Z)
      _ = (ν : Measure Z) := by
        apply Measure.restrict_eq_self_of_ae_mem
        rw [ae_iff]
        change (ν : Measure Z) (L : Set Z)ᶜ = 0
        rw [measure_compl L.isCompact.measurableSet (measure_ne_top _ _),
          measure_univ, hνL, tsub_self]
  have hball (z : L) (r : ℝ) : μ (closedBall z r) = (ν : Measure Z) (closedBall (z : Z) r) := by
    have h := congrArg (fun ρ : Measure Z => ρ (closedBall (z : Z) r)) hmap
    rw [Measure.map_apply measurable_subtype_coe measurableSet_closedBall] at h
    exact h
  have htotal : μ.real univ = 1 := by
    have h := congrArg (fun ρ : Measure Z => ρ univ) hmap
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      show (ν : Measure Z) univ = 1 from measure_univ] at h
    rw [Measure.real, h, ENNReal.toReal_one]
  obtain ⟨_, _, hdouble, hcomp⟩ := local_measured_riemannianBall_geometry
    M g hg o hR hRic e he L hL ν hνL p hν hp
  let : IsUnifLocDoublingMeasure μ := hdouble
  have hemb : Isometry (Subtype.val : L → Z) := isometry_subtype_coe
  have hKI' : Integrable (fun x : L => K (x : Z) ^ 2) μ := by
    have hKIMap : Integrable (fun x : Z => K x ^ 2) (μ.map Subtype.val) := by
      rw [hmap]
      exact hKI
    exact hemb.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hKIMap
  have hGb : TotallyBounded G := (isCompact_univ : IsCompact (univ : Set L)).totallyBounded.subset
    (subset_univ G)
  have hpow (z : L) (hz : z ∈ G) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < R - t) :
      μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ Module.finrank ℝ E) * μ (closedBall z a) := by
    rw [hball, hball]
    exact hcomp z z.property a b ha hab (by linarith [hGmargin z hz])
  have hcover := exists_ambient_sampled_energy_cover hemb μ F K hF hKm hG hGb hK hKI'
    hlocal (Module.finrank ℝ E) (sub_pos.mpr ht) hε hpow
  have hint : (∫ x : L, K (x : Z) ^ 2 ∂μ) = ∫ x, K x ^ 2 ∂(ν : Measure Z) := by
    rw [← hmap, hemb.isClosedEmbedding.integral_map]
  have hrange : range (Subtype.val : L → Z) = (L : Set Z) := Subtype.range_coe
  simpa only [hmap, hrange, hint, htotal, mul_one] using hcover

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
