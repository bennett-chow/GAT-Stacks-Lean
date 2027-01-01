/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.CenterLocalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryCenterLocalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldOverlap

/-!
# From stationary orbifold heat centers to an overlapping regular center family

The physical centers need only be regular for sufficiently large backward lags.
Nearby variance balls meet in an open ambient set, which contains a regular
point by density. Intrinsic and ambient distances agree at regular endpoints.
-/
open Set Filter Manifold Metric Bamler MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry BryantBlueprint BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantOrbifold
universe u
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{u} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {L : (X → ℝ) → X → ℝ}

/-- Stationary heat-kernel concentration supplies the overlaps from true marked
center convergence on the eventually regular centers of the original orbifold. -/
def overlapping_of_stationary_heat_center_limits (h : CylindricalModel g f)
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : X) {H : NNReal} (hH : 0 < H)
    (z : ∀ s, G.Slice (pastSliceTime t s))
    (hz : ∀ s, G.IsHCenter H (pastSliceTime t s) t s.property.le (e t x) (z s))
    (c : ℝ → A.regularOpen)
    (hc : ∀ᶠ i in atTop, (c i).val = physicalBackwardCenter e t z i) {k : ℝ}
    (hmarked : MarkedCenterLimits g.regularMetric c centerBackwardScale k) :
    OverlappingMarkedCenterLimits g.regularMetric where
  center := c
  scale := centerBackwardScale
  linkScale := k
  convergence := hmarked
  continuous_scale := continuous_centerBackwardScale
  overlap := by
    let : SecondCountableTopology X := (e t).isEmbedding.secondCountableTopology
    let : CompleteSpace X := h.complete
    let : ProperSpace X := properSpace_of_complete_chain_metric h.length
    let a := Real.sqrt (64*(H:ℝ))
    have hball (v : ℝ) (hv : (c v).val = physicalBackwardCenter e t z v) :
        centerBallIn e H t (centerBackwardTime t v) (z (centerBackwardTime t v)) =
        ball (c v).val (a / centerBackwardScale v) := by
      rw [centerBallIn_eq he]
      have hr : Real.sqrt (64*((H:ℝ) * ((t:ℝ) - (centerBackwardTime t v:ℝ)))) =
          a / centerBackwardScale v := by
        dsimp [centerBackwardTime,centerBackwardScale,a]
        rw [show (t:ℝ) - ((t:ℝ) - max 1 v) = max 1 v by ring, ← mul_assoc,
          Real.sqrt_mul (by positivity),div_inv_eq_mul]
      ext y
      change g.lengthEDist (physicalBackwardCenter e t z v) y < _ ↔ dist y (c v).val < _
      rw [← hv,← h.length,hr,edist_lt_ofReal,dist_comm]
    obtain ⟨T,hT⟩ := eventually_atTop.mp hc
    refine ⟨a,?_⟩
    filter_upwards [eventually_gt_atTop T] with i hi
    filter_upwards [(continuous_centerBackwardTime t).continuousAt.tendsto.eventually
      (BryantOrbifold.eventually_inter_centerBallIn he t x hH z hz (centerBackwardTime t i)),
      lt_mem_nhds hi] with j hj hjT
    rw [hball i (hT i hi.le),hball j (hT j hjT.le)] at hj
    obtain ⟨y,hy,hyreg⟩ := A.dense_regularOpen.inter_open_nonempty _
      (isOpen_ball.inter isOpen_ball) hj
    let u : A.regularOpen := ⟨y,hyreg⟩
    refine ⟨u,?_,?_⟩
    · rw [g.regularBall_eq_preimage h.length h.exists_arclength_segment]
      exact hy.1
    · rw [g.regularBall_eq_preimage h.length h.exists_arclength_segment]
      exact hy.2

/-- Ordinary smooth cylinder charts based at the ambient heat centers already
supply regular representatives of those centers for every sufficiently large lag. -/
def overlapping_of_stationary_marked_cylinders (h : CylindricalModel g f)
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A) (fun _ => L))
    (t : Iio (0 : ℝ)) (x : X) {H : NNReal} (hH : 0 < H)
    (z : ∀ s, G.Slice (pastSliceTime t s))
    (hz : ∀ s, G.IsHCenter H (pastSliceTime t s) t s.property.le (e t x) (z s))
    {k : ℝ} (hk : 0 < k)
    (hcharts : ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ D : MarkedRoundCylinderConvergence g.regularMetric,
        D.linkScale = k ∧
        (∀ n, (D.chart n (D.angle,0)).val = physicalBackwardCenter e t z (u (σ n))) ∧
        (∀ n, D.scale n = centerBackwardScale (u (σ n))) ∧ ∀ W : ℝ, 0 < W → D.GramOn W) :
    OverlappingMarkedCenterLimits g.regularMetric := by
  classical
  let Z := physicalBackwardCenter e t z
  have hreg : ∀ᶠ i in atTop, A.Regular (Z i) := by
    by_contra hn
    obtain ⟨u,hu,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    obtain ⟨σ,_,D,_,heq,_,_⟩ := hcharts u hu
    apply hbad (σ 0)
    change A.Regular (physicalBackwardCenter e t z _)
    rw [← heq 0]
    exact (D.chart 0 (D.angle,0)).property
  let i := hreg.exists.choose
  have hi : A.Regular (Z i) := hreg.exists.choose_spec
  let c := fun v => if hh : A.Regular (Z v) then (⟨Z v,hh⟩ : A.regularOpen) else ⟨Z i,hi⟩
  have hc (v : ℝ) (hv : A.Regular (Z v)) : (c v).val = Z v := by simp [c,hv]
  refine overlapping_of_stationary_heat_center_limits h he t x hH z hz c (hreg.mono hc) ⟨hk,?_⟩
  intro u hu
  obtain ⟨σ,hσ,D,hk',heq,hscale,hGram⟩ := hcharts u hu
  refine ⟨σ,hσ,D,hk',?_,hscale,hGram⟩
  intro n
  have hmem : A.Regular (Z (u (σ n))) := by
    change A.Regular (physicalBackwardCenter e t z _)
    rw [← heq n]
    exact (D.chart n (D.angle,0)).property
  exact Subtype.ext ((heq n).trans (hc _ hmem).symm)

end BryantOrbifold
