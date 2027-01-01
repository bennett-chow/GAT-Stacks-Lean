import RicciFlow.CheegerNaber2015.FourManifold.RadialRegion.DistanceChart
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.RegionMetric
import RicciFlow.CheegerNaber2015.FourManifold.RadialRigidity.Flatness

/-! A single smooth flat metric carrying the marked squared distance on the punctured four-ball. -/
noncomputable section
open Set Manifold TopologicalSpace Metric Filter IsManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Geometry.Riemannian.VolumeComparison
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {Y : Type*} [MetricSpace Y]

/-- The complete marked ball with its center and outer boundary removed. -/
def puncturedFourBall (b : Y) : Opens Y :=
  ⟨{x | 0 < dist x b ∧ dist x b < 4},
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)⟩

/-- Squared ambient distance to the marked point, evaluated on its open punctured four-ball. -/
def radialPotential (b : Y) (x : puncturedFourBall b) : ℝ := dist x.val b ^ 2

/-- One smooth flat metric on the entire punctured metric region, with the original ambient
distance locally and the marked squared-distance equations everywhere. -/
structure SmoothRadialRegion (b : Y) where
  atlas : ChartedSpace E (puncturedFourBall b)
  manifold : letI := atlas; IsManifold (𝓡 4) ∞ (puncturedFourBall b)
  metric : letI := atlas; SmoothRiemannianMetric (𝓡 4) (puncturedFourBall b)
  localDistance : letI := atlas; ∀ x : puncturedFourBall b, ∃ V ∈ 𝓝 x,
    ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf metric z w = edist z w
  smooth : letI := atlas; ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (radialPotential b)
  ricci : letI := atlas; letI := manifold; ∀ x, ricciTensor metric x = 0
  laplacian_eq : letI := atlas; letI := manifold; ∀ x,
    laplacian (LeviCivita metric) metric (radialPotential b) x = 8
  gradient_eq : letI := atlas; ∀ x,
    normGradSqFun metric (radialPotential b) x = 4 * radialPotential b x
  hessian_eq : letI := atlas; letI := manifold; ∀ x,
    hessTensorAt metric (radialPotential b) x = (2 : ℝ) • metricTensor0S metric x
  flat : letI := atlas; letI := manifold; ∀ x, riemannOp (LeviCivita metric) x = 0

/-- Marked radial charts glue without altering the marked function or the underlying metric
topology, even though the punctured region itself need not be complete. -/
theorem nonempty_smoothRadialRegion_of_charts [ProperSpace Y] (b : Y)
    (A : ∀ x : puncturedFourBall b, RadialDistanceChart b x.val) :
    Nonempty (SmoothRadialRegion b) := by
  let U := puncturedFourBall b
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let D := fun x : U => (A x).toRiemannianModelChart.onOpen U x
  let C := riemannianModelChartedSpace D
  let := C
  let hm := riemannianModelChartedSpace_isManifold D
  let := hm
  obtain ⟨g,hpatch,hRic,hd⟩ := exists_ricciFlat_metric_with_patches D
    (fun x z hz => (A x).ricci z hz.1)
  let f := radialPotential b
  have H (x : U) := by
    let φ := (D x).parameterMap
    have hlocal := (D x).parameterMap_localDiffeomorph (chart_mem_maximalAtlas x)
    have H := radial_equations_on_isometric_patch g (A x).modelMetric (D x).domain φ hlocal
      (hpatch x) (A x).chart.open_target (fun z => (A x).chart.map_source z.property.2)
      (f := f) (u := (A x).potential) (fun z => by
        have hz : z.val.val ∈ (A x).chart.source := z.property.2
        have h := (A x).marked ((A x).chart z.val.val) ((A x).chart.map_source hz)
        rw [(A x).chart.left_inv hz] at h
        exact h.symm) (A x).smooth (A x).ricci (A x).laplacian_eq (A x).gradient_eq
    exact And.intro (H.1.contMDiffAt ((D x).domain.isOpen.mem_nhds (D x).mem_source))
      ((H.2 x (D x).mem_source).2)
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ f := fun x => (H x).1
  have hΔ := fun x => (H x).2.1
  have he := fun x => (H x).2.2
  have hR : ricciBoundedBelowOn g univ 0 := by
    intro x _ v
    rw [hRic x]
    simp
  refine ⟨⟨C,hm,g,hd,hs,hRic,hΔ,he,fun x => ?_,fun x => ?_⟩⟩
  · exact hessian_eq_twice_metric_of_radial_poisson g isOpen_univ hs.contMDiffOn hR
      (fun z _ => by rw [hΔ z]; norm_num) (fun z _ => he z) (mem_univ x)
  · exact riemannOp_eq_zero_of_radial_poisson g (by simp) hRic hs hΔ he
      (sq_pos_of_pos x.property.1)

end DifferentialGeometry.FourManifold
