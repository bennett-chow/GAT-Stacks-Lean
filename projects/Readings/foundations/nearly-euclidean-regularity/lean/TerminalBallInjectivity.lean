import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
import DifferentialGeometry.Geometry.Comparison.Volume.InteriorBallLowerBound
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Collapse.CurvatureScale

/-!
# Injectivity from one measured thick terminal ball
Standalone Ricci Flow Stacks Project companion, geometrization paper commit
bafefb7ce5ce7e40417641d67e6e95727b7bba1f, Lean 4.35.0-rc3.
-/

set_option autoImplicit false
noncomputable section

open Set TopologicalSpace Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Book.OriginalMark

universe u


section TerminalInjectivity

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Regard a closed surgery stage and its given smooth metric as a pointed
Riemannian manifold, including any components disjoint from the basepoint. -/
def pointedStage (P : OrientedThreeStage.{u}) (g : P.Metric) (p : P.Carrier) :
    PointedRiemannianManifold.{u} ThreeModel where
  M := P.Carrier
  basepoint := p
  metric := g

/-- A sectional lower bound, one measured volume and a full curvature bound
on the same terminal ball give injectivity on its inner quarter. The lower
radius is a fixed multiple of the measured radius at every one of these centers. -/
theorem injectivity_on_inner_quarter {w A : ℝ} (hw : 0 < w) (hA : 0 < A) :
    ∃ ι : ℝ, 0 < ι ∧ ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (p : P.Carrier)
      (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf g p r, SectionalBoundedBelowAt g y (-(r^2)⁻¹)) →
      ENNReal.ofReal (w*r^3) ≤ DifferentialGeometry.Geometry.Collapse.ballVolume g p r →
      (∀ y ∈ riemannianBallOf g p r, Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ A/r^2) →
      ∀ x ∈ riemannianBallOf g p (r/4), HasInjRadiusAt (pointedStage P g p) x (ι*r) := by
  let δ := min (1/8 : ℝ) (1/(1+A))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδeighth : δ ≤ 1/8 := min_le_left _ _
  have hδhalf : δ ≤ 1/2 := by linarith
  have hδA : δ^2*A ≤ 1 := by
    have hprod := (le_div_iff₀ (show 0 < 1+A by positivity)).mp
      (show δ ≤ 1/(1+A) from min_le_right _ _)
    calc δ^2*A = δ*(δ*A) := by ring
      _ ≤ δ*1 := mul_le_mul_of_nonneg_left (by linarith only [hprod,hδ]) hδ.le
      _ ≤ 1 := by linarith
  let κ := w*Real.exp (-3)/8^3
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨η,hη,localInj⟩ :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.local_metric_injectivity
      (I := ThreeModel) hκ
  refine ⟨η*δ, mul_pos hη hδ, ?_⟩
  intro P g p r hr sec volume curvature x hx
  have dim : Module.finrank ℝ ThreeSpace = 3 := by simp
  have ht := mul_pos hδ hr
  have ht' : δ*r ≤ r/2 := by linarith only [mul_le_mul_of_nonneg_right hδhalf hr.le]
  have complete := RiemannianMetricComplete.of_compact g
  have vol := VolumeComparison.riemannianBallOf_volume_lower_of_nearby_center
    g complete p x hr ht ht' hx sec (by simpa only [dim,DifferentialGeometry.Geometry.Collapse.ballVolume] using volume)
  have vol' : ENNReal.ofReal (κ*(δ*r)^Module.finrank ℝ ThreeSpace) ≤
      DifferentialGeometry.Geometry.Collapse.ballVolume g x (δ*r) := by
    norm_num only [dim, Nat.reduceSub, Nat.cast_ofNat, show -3*(2:ℝ)/2 = -3 by norm_num] at vol ⊢
    simpa only [DifferentialGeometry.Geometry.Collapse.ballVolume,κ, show (8:ℝ)^3 = 512 by norm_num] using vol
  have normOnFive : ∀ y ∈ riemannianBallOf g x (5*(δ*r)),
      (δ*r)^4 * normSq0S g y 4 (metricRm04At g y) ≤ 1 := by
    intro y hy
    have hy' : y ∈ riemannianBallOf g p r := by
      change riemannianEDistOf g p y < ENNReal.ofReal r
      calc riemannianEDistOf g p y ≤ riemannianEDistOf g p x + riemannianEDistOf g x y :=
          riemannianEDistOf_triangle g p x y
        _ < ENNReal.ofReal (r/4) + ENNReal.ofReal (5*(δ*r)) := ENNReal.add_lt_add hx hy
        _ ≤ ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right hδeighth hr.le,hr])
    have hnorm := curvature y hy'
    have hN := normSq0S_nonneg g y 4 (metricRm04At g y)
    have htest : (δ*r)^2*Real.sqrt (normSq0S g y 4 (metricRm04At g y)) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)).trans ?_
      rw [mul_pow]
      calc δ^2*r^2*(A/r^2) = δ^2*A := by field_simp
        _ ≤ 1 := hδA
    have hsquare := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) htest 2
    rw [mul_pow,Real.sq_sqrt hN] at hsquare
    convert hsquare using 1 <;> ring
  have norm y (hy : y ∈ riemannianBallOf g x (δ*r)) :=
    normOnFive y (riemannianBallOf_mono g x (by linarith only [ht] : δ*r ≤ 5*(δ*r)) hy)
  apply hasInjRadiusAt_of_expMap_injOn (pointedStage P g p) x (mul_pos (mul_pos hη hδ) hr)
  rw [mul_assoc]
  with_unfolding_all exact localInj P.Carrier g complete x (δ*r) ht norm vol'

end TerminalInjectivity

end RicciFlow.Book.OriginalMark
