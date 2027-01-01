/-
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Measure.RoundCylinderVolume
import DifferentialGeometry.Geometry.Measure.RoundCylinderBallVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderAxialDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CylinderReferenceModel
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-!
# Linear large-ball volume on the scalar-one round cylinder

A cylinder neck gives genuine cubic volume tests at small radii. At large
radii the exact coefficient of linear volume growth is twice the area of
a cross-section.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Book.CylinderVolume

private local instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp [ThreeSpace]⟩

/-- Riemannian ball volume in the scalar-one round product S²(√2) × ℝ. -/
def ball (p : Cylinder) (r : ℝ) : ℝ≥0∞ :=
  riemannianVolumeMeasure IC Cylinder (cylinderReference.metric 0)
    (riemannianBallOf (cylinderReference.metric 0) p r)

/-- Every radius has the linear upper bound from the containing axial slab.
All sufficiently large radii have the matching lower bound from the full
cross-sections reached by the ball. The end correction is independent of
both center and radius. -/
theorem cylinder_ball_between_slabs :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : Cylinder) (r : ℝ), 0 < r →
      ball p r ≤ ENNReal.ofReal (16*Real.pi*r) ∧
      (D ≤ r → ENNReal.ofReal (16*Real.pi*(r-D)) ≤ ball p r) := by
  obtain ⟨d,hd,comparison⟩ := exists_cylinderReference_axial_distance_error
  refine ⟨d+1,by linarith,?_⟩
  intro p r hr
  let g := cylinderReference.metric 0
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  have vol (b : ℝ) (hb : 0 ≤ b) :
      riemannianVolumeMeasure IC Cylinder g (univ ×ˢ Icc (p.2-b) (p.2+b)) =
        ENNReal.ofReal (16*Real.pi*b) := by
    dsimp only [g]
    rw [cylinderReference.metric_zero_eq_roundCylinder,
      Geometry.Measure.riemannianVolumeMeasure_roundCylinder_interval,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*Real.pi)]
    congr 1
    ring
  constructor
  · rw [← vol r hr.le]
    apply MeasureTheory.measure_mono
    intro y hy
    have height := cylinderReference.height_edist_le p y
    have hreal : |p.2-y.2| < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (height.trans_lt hy)
    obtain ⟨lo,hi⟩ := abs_lt.mp hreal
    exact ⟨mem_univ _,by constructor <;> linarith⟩
  · intro hdr
    rw [← vol (r-(d+1)) (by linarith)]
    apply MeasureTheory.measure_mono
    intro y hy
    have hy' : y.2 ∈ Icc (p.2-(r-(d+1))) (p.2+(r-(d+1))) := hy.2
    have span : |p.2-y.2| ≤ r-(d+1) := abs_le.mpr ⟨by linarith [hy'.2],by linarith [hy'.1]⟩
    have ev := (abs_le.mp (comparison cylinderReference p y)).2
    have dist : (riemannianEDistOf g p y).toReal < r := by dsimp only [g]; linarith
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p y)).mpr dist

/-- The leading coefficient is exact. Both statements apply to every choice
of centers, including marks that go to infinity down the cylinder. -/
theorem cylinder_linear_and_cubic_limits (p : ℝ → Cylinder) :
    Tendsto (fun r : ℝ => (ball (p r) r).toReal/r) atTop (𝓝 (16*Real.pi)) ∧
      Tendsto (fun r : ℝ => (ball (p r) r).toReal/r^3) atTop (𝓝 0) := by
  obtain ⟨D,hD,bounds⟩ := cylinder_ball_between_slabs
  have corridor : ∀ᶠ r : ℝ in atTop,
      16*Real.pi - 16*Real.pi*D/r ≤ (ball (p r) r).toReal/r ∧
        (ball (p r) r).toReal/r ≤ 16*Real.pi := by
    filter_upwards [eventually_ge_atTop D] with r hr
    have rpos := hD.trans_le hr
    obtain ⟨upper,lower⟩ := bounds (p r) r rpos
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
    have hi := ENNReal.toReal_le_of_le_ofReal (by positivity) upper
    have lo := ENNReal.toReal_mono hfin (lower hr)
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hr))] at lo
    constructor
    · apply (le_div_iff₀ rpos).mpr
      rw [sub_mul,div_mul_cancel₀ _ rpos.ne']
      linarith
    · exact (div_le_iff₀ rpos).mpr hi
  have dec : Tendsto (fun r : ℝ => 16*Real.pi*D/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun r : ℝ => (ball (p r) r).toReal/r) atTop (𝓝 (16*Real.pi)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
      (corridor.mono fun _ h => h.1) (corridor.mono fun _ h => h.2)
    simpa only [sub_zero] using (tendsto_const_nhds (x := 16*Real.pi)).sub dec
  refine ⟨hlim,?_⟩
  have h2 := (hlim.div_atTop tendsto_id).div_atTop tendsto_id
  apply h2.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [id_eq]
  field_simp [hr.ne']

end RicciFlow.Book.CylinderVolume
