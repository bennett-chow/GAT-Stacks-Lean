/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularComparisonCore
import RicciFlow.VolumeDichotomy.RegularComparisonProbes
import RicciFlow.VolumeDichotomy.WorldlinePartialMap

/-! # Metric and scalar comparison on entire compact regular balls -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
  [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable {g : SmoothRiemannianMetric (𝓡 d) D} {p : D} {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
  {ν : ℕ → Measure N} {m : Set D → ℝ}

/-- A single smooth comparison chart on a large regular compact ball supplies
ambient partial maps, distortion and uniform scalar error, together with a
physical distance bound on the image of the smaller closed ball. -/
theorem RegularSliceComparison.exists_ball_maps (c : RegularSliceComparison g p G ν m)
    {A B ε : ℝ} (hA : 0 < A) (hAB : A < B) (hε : 0 < ε)
    (hB : IsCompact (riemannianClosedBallOf g p B))
    (hdom : riemannianClosedBallOf g p B ⊆ c.domain) :
    ∃ e : ℕ → PartialDiffeomorph (𝓡 d) 𝓘(ℝ, E) D N ∞,
      (∀ i, (e i).source = (c.domain : Set D) ∧ ∀ x : c.domain, (e i) x.val = c.embed i x) ∧
      ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf g p A,
        riemannianEDistOf (G (c.seq i)) (c.embed i ⟨p,c.contains⟩) (e i x) ≤ ENNReal.ofReal (3*A) ∧
        |metricScalarAt (G (c.seq i)) (e i x) - metricScalarAt g x| < ε ∧
        ∀ v : TangentSpace (𝓡 d) x, let w := mfderiv (𝓡 d) 𝓘(ℝ, E) (e i) x v
          g.inner x v v ≤ 2 * (G (c.seq i)).inner (e i x) w w ∧
            (G (c.seq i)).inner (e i x) w w ≤ 2 * g.inner x v v := by
  let p' : c.domain := ⟨p,c.contains⟩
  let : SecondCountableTopology D :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) D
  let : LocallyCompactSpace c.domain :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) c.domain
  let : SigmaCompactSpace c.domain := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C := (Subtype.val : c.domain → D) ⁻¹' riemannianClosedBallOf g p B
  have hC : IsCompact C := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hB (fun y hy => ⟨⟨y,hdom hy⟩,rfl⟩)
  choose e he _ hval using fun i => worldline_exists_partialDiffeomorph_of_open_carrier
    c.domain p' (c.embed i) (c.localDiffeo i) (c.injective i)
  have hder (i : ℕ) (x : c.domain) := worldline_partialDiffeomorph_mfderiv_open_carrier
    c.domain (c.embed i) (e i) (he i).ge (hval i) x
  have hscalar := (c.metric C hC 2).tendstoUniformlyOn_metricScalarAt hC
  refine ⟨e,fun i => ⟨he i,hval i⟩,?_⟩
  filter_upwards [(c.metric C hC 0).eventually_quadratic_bounds hC (by norm_num : (0:ℝ)<1/2),
    Metric.tendstoUniformlyOn_iff.mp hscalar ε hε] with i hi hs
  have hmet (x : c.domain) (hx : x ∈ C) (v : TangentSpace (𝓡 d) x) :
      let w := mfderiv (𝓡 d) 𝓘(ℝ, E) (c.embed i) x v
      g.inner x.val v v ≤ 2 * (G (c.seq i)).inner (c.embed i x) w w ∧
        (G (c.seq i)).inner (c.embed i x) w w ≤ 2*g.inner x.val v v := by
    obtain ⟨hl,hu⟩ := hi x hx v
    rw [localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner] at hl hu
    dsimp only
    constructor <;> linarith [metric_inner_self_nonneg g x.val v]
  have him := image_closedBall_subset_ball_of_metric_upper_on_opens (G (c.seq i)) g c.domain
    (c.embed i) (c.localDiffeo i) (c.injective i) p' hA hAB (by norm_num : (0:ℝ)<2)
    (by norm_num : (2:ℝ)<3) hdom (fun x hx v => by
      have h := (hmet x hx v).2
      linarith [metric_inner_self_nonneg g x.val v])
  intro x hx
  have hxB := hx.trans (ENNReal.ofReal_le_ofReal hAB.le)
  let x' : c.domain := ⟨x,hdom hxB⟩
  have hs' := hs x' hxB
  rw [metricScalarAt_restrictOpen,metricScalarAt_localPull] at hs'
  rw [show e i x = c.embed i x' from hval i x']
  refine ⟨(him ⟨x',hx,rfl⟩).le,?_,?_⟩
  · simpa only [Real.dist_eq,abs_sub_comm] using hs'
  intro v
  rw [show mfderiv (𝓡 d) 𝓘(ℝ, E) (e i) x = _ from hder i x']
  exact hmet x' hxB v

end RicciFlow.VolumeDichotomy
