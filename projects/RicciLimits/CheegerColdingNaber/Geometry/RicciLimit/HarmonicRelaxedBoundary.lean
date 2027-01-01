/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedBoundaryPerturbation
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicPointwiseBoundary
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecoverySequence
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicBoundaryTransplant
import CheegerColdingNaber.Geometry.Metric.RealizationUniformCollar
import CheegerColdingNaber.Geometry.RicciLimit.RealizationEnergyEnvelopeLimit

/-! Relaxed energy lower bounds for actual original harmonic limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every L2 competitor agreeing almost everywhere with the original harmonic
limit outside a strictly inner ball has relaxed squared energy at least one.
The competitor need not be continuous or Lipschitz. -/
theorem one_le_relaxed_energy_of_original_harmonic_boundary
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O))
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    {F : Z → ℝ} {A : ℝ≥0} (hF : LipschitzWith A F)
    (hFS : LipschitzOnWith 1 F (S : Set Z))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - F (e i x)| < ε)
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    ∀ f v : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
      ∀ r : ℝ, r < 1 →
      (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
        r ≤ dist (z : Z) O → f z = F z) →
      IsRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f v →
      1 ≤ ∫ z : S, v z ^ 2 ∂((ν : Measure Z).comap Subtype.val) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG f v r hr hrep hrel
  let μ := (ν : Measure Z).comap (Subtype.val : S → Z)
  have hemb : MeasurableEmbedding (Subtype.val : S → Z) :=
    MeasurableEmbedding.subtype_coe S.isCompact.measurableSet
  have haeS : ∀ᵐ z ∂(ν : Measure Z), z ∈ (S : Set Z) :=
    (mem_ae_iff_prob_eq_one S.isCompact.measurableSet).mpr hνS
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : S → Z) = (S : Set Z) from Subtype.range_coe]
    exact haeS)
  have hFI : LipschitzWith 1 (F ∘ (Subtype.val : S → Z)) := by
    intro x y
    exact hFS x.property y.property
  let oi (i : ℕ) : riemannianClosedBallOf (g i) (o i) 1 := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
    rw [riemannianEDistOf_self]; exact bot_le⟩
  have hOS : O ∈ (S : Set Z) := by
    have hzero : Tendsto (fun i => Metric.infDist (e i (oi i)) (S : Set Z))
        atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => Metric.infDist_nonneg)
        (fun i => Metric.infDist_le_hausdorffDist_of_mem (mem_range_self (oi i)) ?_) hHaus
      exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨e i (oi i), mem_range_self _⟩ S.nonempty
        ((isCompact_univ : IsCompact (univ : Set Z)).isBounded.subset (subset_univ _))
        S.isCompact.isBounded
    exact (S.isCompact.isClosed.mem_iff_infDist_zero S.nonempty).mpr
      (tendsto_nhds_unique
        ((Metric.continuous_infDist_pt (S : Set Z)).continuousAt.tendsto.comp hcenter) hzero)
  let p : S := ⟨O, hOS⟩
  have hRicLocal : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * 1))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro q hq
    filter_upwards [hκzero.eventually (gt_mem_nhds (sq_pos_of_pos hq))] with i hi
    intro x hx w
    have hc : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)) ≤
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) := by
      have hd : (0 : ℝ) ≤ (Module.finrank ℝ E - 1 : ℕ) := Nat.cast_nonneg _
      nlinarith
    exact (mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg (g i) x w)).trans
      (hRic i x (by simpa only [mul_one] using hx) w)
  obtain ⟨_, hball, _, _⟩ := local_measured_riemannianBall_geometry
    M g hg o (by norm_num : (0 : ℝ) < 1) hRicLocal e he S hHaus ν hνS O hν hcenter
  have hmap : μ.map (Subtype.val : S → Z) = (ν : Measure Z) := by
    have hh := hemb.map_comap (ν : Measure Z)
    rw [Subtype.range_coe] at hh
    exact hh.trans (Measure.restrict_eq_self_of_ae_mem haeS)
  have hmass : μ (Metric.ball p 1) = 1 := by
    rw [← hmap, Measure.map_apply measurable_subtype_coe measurableSet_ball] at hball
    exact hball
  apply le_energy_relaxedSlope_of_ae_boundary_lower_bound μ p (by norm_num)
    hmass hFI hr _ hrep hrel
  intro V C hV s _ hs hag
  let V₀ : Z → ℝ := Function.extend (Subtype.val : S → Z) V (fun _ => 0)
  have hV₀ (x : S) : V₀ x = V x := Subtype.val_injective.extend_apply _ _ x
  have hlocal : LipschitzOnWith C V₀ (S : Set Z) := by
    intro x hx y hy
    have hh := hV ⟨x, hx⟩ ⟨y, hy⟩
    simpa only [← hV₀ ⟨x, hx⟩, ← hV₀ ⟨y, hy⟩, Subtype.edist_eq] using hh
  obtain ⟨G, hGext, hVG⟩ := hlocal.extend_real
  have hGV : G ∘ (Subtype.val : S → Z) = V := by
    funext x
    exact (hVG x.property).symm.trans (hV₀ x)
  have hagG : ∀ z ∈ (S : Set Z), s ≤ dist O z → G z = F z := by
    intro z hz hdist
    have hh := hag ⟨z, hz⟩ (by simpa only [Subtype.dist_eq, p, dist_comm] using hdist)
    change V ⟨z, hz⟩ = F z at hh
    exact (congrFun hGV ⟨z, hz⟩).trans hh
  have hh := one_le_limit_integral_pointwise_lipschitz_boundary
    M g hg o hn κ hκ hκzero hRic u hu hharm e he S O hcenter hHaus hGext hF
    hs hagG hclose ν hνS hν hGi hG
  simpa only [hGV] using hh
end DifferentialGeometry
