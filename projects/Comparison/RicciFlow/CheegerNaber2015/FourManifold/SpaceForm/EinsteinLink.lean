/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.FiniteLinks
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetric
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarComparison

/-! # Smooth Einstein three-links in four-dimensional Ricci-flat cones -/

noncomputable section
open Set Manifold MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Riemannian Integral.Measure
universe u
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- In dimension three the normalized link equation Ric = 2g gives scalar curvature six
and sectional curvature one. The coefficient two is the Ricci-flat cone normalization. -/
theorem unit_curvature_of_link_einstein (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (hEin : ∀ x : M, ∀ v w : TangentSpace I x,
      ricciTensor g x v w = 2 * g.inner x v w) (x : M) :
    metricScalarAt g x = 6 ∧ ∀ v w : TangentSpace I x,
      metricRm04StandardAt g x v w w v = g.inner x v v * g.inner x w w -
        g.inner x v w * g.inner x v w := by
  obtain ⟨b,hb⟩ := exists_orthonormalBasisAt g x hdim
  have hs : metricScalarAt g x = 6 := by
    rw [PDE.RicciFlow.Perelman.CanonicalNeighborhood.metricScalarAt_eq_sum_ricciTensor_orthonormal
      (I := I) g b hb]
    change ∀ i j, g.inner x (b i) (b j) = delta3 i j at hb
    norm_num [hEin,hb,Fin.sum_univ_three,delta3]
  refine ⟨hs,fun v w => ?_⟩
  have he := metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein g x hdim
    (fun v w => by rw [metricRicciAt_apply_eq_ricciTensor,hEin,hs]; norm_num) v w
  simpa [hs] using he

/-- A uniform finite list of actual round models for all smooth closed connected Einstein
three-manifolds of normalized Ricci curvature two and volume at least v. The equivalences
are isometric diffeomorphisms for the supplied metrics. -/
theorem exists_finite_models_for_einstein_links {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,u} V₄ 3),
    ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M],
      Module.finrank ℝ E = 3 → ∀ g : SmoothRiemannianMetric I M,
      (∀ x : M, ∀ v w : TangentSpace I x, ricciTensor g x v w = 2*g.inner x v w) →
      v ≤ (riemannianVolumeMeasure I M g).real univ → ∃ D ∈ models,
        ∃ f : M ≃ₘ⟮I, 𝓡 3⟯ D.Q, Diffeomorph.pullbackMetricCross D.gQuot f = g := by
  obtain ⟨models,_,hm⟩ := exists_finite_round_link_metrics.{u} hv
  refine ⟨models,?_⟩
  intro M _ _ _ _ _ _ _ hdim g hEin hvol
  obtain ⟨D,e,he⟩ := PDE.RicciFlow.Perelman.KappaSolutions.exists_roundSphereQuotient_metric
    inferInstance inferInstance inferInstance
    hdim g 1 zero_lt_one (fun x v w => by
      simpa only [one_mul] using (unit_curvature_of_link_einstein g hdim hEin x).2 v w)
  have hg : Diffeomorph.pullbackMetricCross D.gQuot e = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner,he,one_mul]
  have hvD : v ≤ (riemannianVolumeMeasure (𝓡 3) D.Q D.gQuot).real univ := by
    let : MeasurableSpace D.Q := borel D.Q
    let : BorelSpace D.Q := ⟨rfl⟩
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    rw [← hg,measureReal_def,riemannianVolumeMeasure_pullback_cross,
      Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ,preimage_univ] at hvol
    exact hvol
  obtain ⟨F,hF,d,hd⟩ := hm D hvD
  refine ⟨F,hF,e.trans d,?_⟩
  rw [← Diffeomorph.pullbackMetricCross_trans,hd,hg]

end DifferentialGeometry.FourManifold
