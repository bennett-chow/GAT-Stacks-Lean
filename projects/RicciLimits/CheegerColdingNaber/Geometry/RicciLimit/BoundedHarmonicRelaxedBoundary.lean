/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicBoundaryEnergyUpper
import CheegerColdingNaber.Analysis.Sobolev.RelaxedLipschitzBoundary
import CheegerColdingNaber.Geometry.RicciLimit.LocalMeasuredGeometry
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicRelaxedBoundary

/-! Boundary comparison against canonical relaxed competitors without unit normalization. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- An actual source-energy limit of a gradient-bounded harmonic sequence is
bounded by every canonical relaxed competitor in its limit boundary class.
The reference limit may have any Lipschitz constant. Neither vanishing Gram
errors nor identification of its own relaxed energy is assumed. -/
theorem limit_harmonic_energy_le_relaxed_boundary_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 1))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 1 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (g i) (o i) 1,
      normGradSqFun (g i) (u i) x ≤ L)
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
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - F (e i x)| < ε)
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) (E₀ : ℝ) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i =>
      (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (u i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1))
      atTop (𝓝 E₀) →
    ∀ f v : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
      ∀ r : ℝ, r < 1 →
      (∀ᵐ z : S ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
        r ≤ dist (z : Z) O → f z = F z) →
      IsRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f v →
      E₀ ≤ ∫ z : S, v z ^ 2 ∂((ν : Measure Z).comap Subtype.val) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν henergy f v r hr hrep hrel
  let μ := (ν : Measure Z).comap (Subtype.val : S → Z)
  have hemb : MeasurableEmbedding (Subtype.val : S → Z) :=
    MeasurableEmbedding.subtype_coe S.isCompact.measurableSet
  have haeS : ∀ᵐ z ∂(ν : Measure Z), z ∈ (S : Set Z) :=
    (mem_ae_iff_prob_eq_one S.isCompact.measurableSet).mpr hνS
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : S → Z) = (S : Set Z) from Subtype.range_coe]
    exact haeS)
  have hFI : LipschitzWith A (F ∘ (Subtype.val : S → Z)) := by
    intro x y
    exact hF x y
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
    simpa only [mul_one] using hRic
  obtain ⟨_, hball, _, _⟩ := local_measured_riemannianBall_geometry
    M g hg o (by norm_num : (0 : ℝ) < 1) hRicLocal e he S hHaus ν hνS O hν hcenter
  have hmap : μ.map (Subtype.val : S → Z) = (ν : Measure Z) := by
    have hh := hemb.map_comap (ν : Measure Z)
    rw [Subtype.range_coe] at hh
    exact hh.trans (Measure.restrict_eq_self_of_ae_mem haeS)
  have hmass : μ (Metric.ball p 1) = 1 := by
    rw [← hmap, Measure.map_apply measurable_subtype_coe measurableSet_ball] at hball
    exact hball
  apply le_energy_relaxedSlope_of_lipschitz_boundary_lower_bound μ p (by norm_num)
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
  have hupper := eventually_harmonic_energy_le_limit_boundary_pointwise_energy
    M g hg o hn hRic u hu hharm hL hgrad e he S O hcenter hHaus hGext hF
    hs hagG hclose ν hνS hν
  have hh : E₀ ≤ ∫ z : S,
      (Metric.pointwiseLipschitz (G ∘ (Subtype.val : S → Z)) z).toReal ^ 2
        ∂((ν : Measure Z).comap Subtype.val) := by
    apply le_of_forall_pos_le_add
    intro a ha
    exact le_of_tendsto henergy (hupper a ha)
  simpa only [hGV] using hh
end DifferentialGeometry
