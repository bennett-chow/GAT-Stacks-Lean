/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.LocalQuotient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularSoliton

/-! # The regular-locus inclusion locally preserves the intrinsic distance -/
noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}
  (g : RiemannianMetric A)

/-- The whole regular chart has the intrinsic metric of its open window. -/
theorem chartEDist_eq_regularWindow (p : A.regularOpen) (u v : (A.chart p.val).Domain) :
    g.chartEDist p.val u v = riemannianEDistOf (g.regularMetric.restrictOpen (A.regularWindow p))
      (A.windowDiffeomorph p u) (A.windowDiffeomorph p v) := by
  let U := A.regularWindow p
  let D := A.windowDiffeomorph p
  let G := g.regularMetric.restrictOpen U
  have hproj : (Subtype.val : U → A.regularOpen) ∘ D = A.regularParam p := rfl
  have hD (z : (A.chart p.val).Domain) (a : V) :
      mfderiv model model D z a = mfderiv model model (A.regularParam p) z a := by
    rw [← hproj,DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
    rfl
  have hpull : Diffeomorph.pullbackMetricCross G D = g.lift p.val := by
    apply SmoothRiemannianMetric.ext_inner
    intro z a b
    rw [Diffeomorph.pullbackMetricCross_inner]
    change g.regularMetric.inner (A.regularParam p z) _ _ = _
    erw [hD z a,hD z b]
    exact g.regularMetric_param p z a b
  rw [chartEDist_eq,← hpull,edistOf_pullbackMetricCross]

/-- Every regular point has a neighborhood on which the genuine ambient orbifold
distance equals the unrestricted Riemannian distance of its smooth regular locus. -/
theorem exists_nhds_regularEDist_eq (p : A.regularOpen) :
    ∃ W ∈ 𝓝 p, ∀ x ∈ W, ∀ y ∈ W,
      g.lengthEDist x.val y.val = riemannianEDistOf g.regularMetric x y := by
  let c := A.chart p.val
  let U := A.regularWindow p
  let D := A.windowDiffeomorph p
  obtain ⟨N,hN,hq⟩ := g.exists_chartEDist_quotient_nhds p.val
  obtain ⟨T,hT,hres⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
    g.regularMetric U (D c.origin)
  let P := A.regularParam p
  have hPre : P ⁻¹' T ∈ 𝓝 c.origin := (A.isOpenEmbedding_regularParam p).continuous.continuousAt hT
  let W := P '' (N ∩ P ⁻¹' T)
  have hW : W ∈ 𝓝 p := by
    rw [← A.regularParam_origin p]
    exact (A.isOpenEmbedding_regularParam p).isOpenMap.image_mem_nhds (inter_mem hN hPre)
  refine ⟨W,hW,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  have hsub : Subsingleton c.group := p.property
  have he (a : c.group) : c.move a.val u = u := by
    rw [hsub.elim a 1]
    rfl
  have h := hq u hu.1 v hv.1
  change g.lengthEDist (c.project u) (c.project v) =
    ⨅ a : c.group, g.chartEDist p.val (c.move a.val u) v at h
  have hw := g.chartEDist_eq_regularWindow p u v
  exact (h.trans (by simp only [he,iInf_const])).trans
    (hw.trans (hres (D u) (D v) hu.2 hv.2))

end BryantOrbifold.RiemannianMetric
