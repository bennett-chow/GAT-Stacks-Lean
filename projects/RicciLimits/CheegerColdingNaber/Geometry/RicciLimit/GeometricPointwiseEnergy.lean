/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.GeometricSampledEnergy
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import CheegerColdingNaber.Geometry.RicciLimit.LocalMeasuredGeometry
import CheegerColdingNaber.MeasureTheory.AmbientSampledEnergyCover
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredSupport
import CheegerColdingNaber.Geometry.Comparison.RicciBallInterior
import CheegerColdingNaber.Geometry.Comparison.RicciBallLimitDoubling
import CheegerColdingNaber.MeasureTheory.CompactMeasureTransport

/-! Sampled energy covers using the actual intrinsic pointwise upper slope.
All geometric prerequisites are derived from the original local Ricci realization. -/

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

theorem exists_pointwise_energy_cover_of_local_ricci_limit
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
    (F : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A (F ∘ (Subtype.val : L → Z)))
    {δ : ℝ} (hδ : 0 < δ) {G : Set L} (hG : MeasurableSet G)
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
        ∃ (J : Type v) (_ : Fintype J) (z : J → L) (s R : J → ℝ),
          (∀ j, z j ∈ G) ∧
          (∀ j, β * r m / 2 < s j ∧ 0 < s j ∧ s j < R j ∧ R j ≤ r m ∧
            (ν : Measure Z) (sphere ((z j : L) : Z) (s j)) = 0) ∧
          (∀ j, ∀ x ∈ (L : Set Z) ∩ closedBall ((z j : L) : Z) (R j),
            ∀ y ∈ (L : Set Z) ∩ closedBall ((z j : L) : Z) (R j),
            (ξ : ℝ) * R j < dist x y →
              |F x - F y| ≤ min (A : ℝ)
                ((pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) (z j)).toReal + δ + χ) *
                  dist x y) ∧
          (∀ j k, j ≠ k → ∀ x ∈ closedBall ((z j : L) : Z) (s j),
            ∀ y ∈ closedBall ((z k : L) : Z) (s k), min (s j) (s k) ≤ dist x y) ∧
          (ν : Measure Z) ((Subtype.val : L → Z) '' G \ ⋃ j, ball ((z j : L) : Z) (s j)) <
            ENNReal.ofReal ε ∧
          (∑ j, min (A : ℝ)
            ((pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) (z j)).toReal + δ + χ) ^ 2 *
              (ν : Measure Z).real (ball ((z j : L) : Z) (s j))) ≤
            (∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
              ∂((ν : Measure Z).comap Subtype.val)) +
              ((2 * A * δ + δ ^ 2) + ψ * (6 / β) ^ Module.finrank ℝ E +
                (2 * A * χ + (χ : ℝ) ^ 2)) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  let σ := fun x : L => (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal
  have hemb : Isometry (Subtype.val : L → Z) := isometry_subtype_coe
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
  have htotal : μ.real univ = 1 := by
    have h := congrArg (fun ρ : Measure Z => ρ univ) hmap
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      show (ν : Measure Z) univ = 1 from measure_univ] at h
    rw [Measure.real, h, ENNReal.toReal_one]
  obtain ⟨hKm, hK0, hlocal, _, hKI, henergy⟩ := hF.pointwiseLipschitz_perturbed_energy μ hδ
  let K : Z → ℝ := Function.extend (Subtype.val : L → Z) (fun x => σ x + δ) (fun _ => 0)
  have hK (x : L) : K (x : Z) = σ x + δ := Subtype.val_injective.extend_apply _ _ x
  have hKeq : K ∘ (Subtype.val : L → Z) = fun x => σ x + δ := funext hK
  have hKmeas : Measurable (K ∘ (Subtype.val : L → Z)) := by rw [hKeq]; exact hKm
  have hKint : Integrable (fun x => K x ^ 2) (ν : Measure Z) := by
    rw [← hmap]
    apply hemb.isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
    change Integrable (fun x : L => K (x : Z) ^ 2) μ
    simpa only [hK, σ] using hKI
  have hint : (∫ x, K x ^ 2 ∂(ν : Measure Z)) = ∫ x, (σ x + δ) ^ 2 ∂μ := by
    rw [← hmap, hemb.isClosedEmbedding.integral_map]
    simp only [hK]
  have henergy' : (∫ x, K x ^ 2 ∂(ν : Measure Z)) ≤
      (∫ x, σ x ^ 2 ∂μ) + (2 * A * δ + δ ^ 2) := by
    rw [hint]
    simpa only [htotal, mul_one] using henergy
  obtain ⟨β, hβ, hcover⟩ := exists_sampled_energy_cover_of_local_ricci_limit
    M g hg o hR hRic e he L hL ν hνL p F K hF hKmeas hG
    (fun x _ => by rw [hK]; exact hK0 x) hKint
    (fun x _ => by simpa only [Function.comp_apply, hK, σ] using hlocal x) ht hε hGmargin hν hp
  refine ⟨β, hβ, ?_⟩
  intro ξ χ hξ hχ ψ Rmax hψ hRmax r hr hrzero
  obtain ⟨m, hm, J, hJ, z, s, Rj, hz, hs, hc, hgap, hmass, hcost⟩ :=
    hcover ξ χ hξ hχ ψ Rmax hψ hRmax r hr hrzero
  let : Fintype J := hJ
  choose w hw hwz using hz
  have hzw : z = fun j => (w j : Z) := funext (fun j => (hwz j).symm)
  subst z
  simp only [hK] at hc hcost
  refine ⟨m, hm, J, inferInstance, w, s, Rj, hw, hs, hc, hgap, hmass, ?_⟩
  exact hcost.trans (by linarith [henergy'])

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
