/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingRicciJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarReconstruction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ChartGeometry

/-! # Scalar curvature and the reciprocal normal speed in a moving chart -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

theorem polarOriginalScalar_germ (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R)
    {A : Two} {K : Set Cart}
    (P : PullbackGerm (normalMovingChart C R t hR) (scaleMetric R⁻¹ (inv_pos.mpr hR) g) A K)
    {x : Cart} (hx : x ∈ P.region) : polarOriginalScalar C R t =ᶠ[𝓝 x]
      (fun y => R⁻¹ * metricScalarAt P.metric y) := by
  filter_upwards [P.region.isOpen.mem_nhds hx] with y hy
  rw [P.scalar_eq hy,metricScalarAt_scaleMetric,inv_inv,← mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]
  rfl

theorem polarOriginalScalar_smoothAt (C : NormalEndChart g f) {R t : ℝ} {x : Cart}
    (hx : x ≠ 0) (hs : C.start < movingHeight R t (Real.log ‖x‖)) :
    ContDiffAt ℝ ∞ (polarOriginalScalar C R t) x := by
  have hp : logPolarMap R t x ∈ C.chart.source := by
    apply (C.source_iff _).mpr
    rwa [logPolarMap, norm_radialMap (norm_pos_iff.mpr hx) (C.start_pos.trans hs).le]
  exact ((metricScalar_smooth g).contMDiffAt.comp x
    (normalMovingMap_contMDiffAt C R t hx hp)).contDiffAt

private theorem reciprocal_family {ι D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {L : Filter ι} {p : ι → D} {U S : ι → D → ℝ} {c : ι → ℝ} {n : ℕ}
    (hU : MovingJetBound L p n U) (hsU : ∀ᶠ i in L, ContDiffAt ℝ ∞ (U i) (p i))
    (hc : Tendsto c L (𝓝 0)) (hS : Tendsto (fun i => S i (p i)) L (𝓝 0))
    (hsS : ∀ᶠ i in L, ContDiffAt ℝ ∞ (S i) (p i))
    (he : ∀ᶠ i in L, (fun x => c i * U i x) =ᶠ[𝓝 (p i)] S i) :
    MovingJetBound L p n (fun i x => (1 - S i x)⁻¹) := by
  have hconst : MovingJetBound L p n (fun i _ => c i) := MovingJetBound.const
    ⟨1,(hc.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℝ)‖ < 1))).mono fun _ hi => hi.le⟩
  have hconstS : ∀ᶠ i in L, ContDiffAt ℝ ∞ (fun _ : D => c i) (p i) :=
    .of_forall fun _ => contDiffAt_const
  have hprod : MovingJetBound L p n (fun i x => c i * U i x) :=
    MovingJetBound.mul hconst hU (hconstS.and hsU)
  have hfun {a : ℝ} (ha : a < 1) : ContDiffAt ℝ ∞ (fun s : ℝ => (1-s)⁻¹) a :=
    (contDiffAt_const.sub contDiffAt_id).inv (sub_pos.mpr ha).ne'
  apply MovingJetBound.comp_fixed (v := fun a : ℝ => (1 - a)⁻¹) (u := S) (y := 0)
    (hprod.congr he) hsS hS (hfun zero_lt_one)
  exact
    ((hS.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hi => hfun hi)

/-- Bounds on the scalar derivatives of local rescaled representatives imply bounds on
the normal speed and its derivatives in the same coordinates. -/
theorem moving_reciprocal_speed_jets (C : NormalEndChart g f)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) (hpos : ∀ i, 0 < R i)
    {A : ι → Two} {K : ι → Set Cart}
    (P : ∀ i, PullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
      (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (A i) (K i))
    (hp : ∀ i, y i ∈ (P i).region) {n : ℕ}
    (hs : MovingJetBound L y n (fun i => metricScalarAt (P i).metric)) :
    MovingJetBound L y n (fun i x => (1 - polarOriginalScalar C (R i) (t i) x)⁻¹) := by
  let S := fun i => polarOriginalScalar C (R i) (t i)
  have hzero : Tendsto (fun i => S i (y i)) L (𝓝 0) :=
    tendsto_moving_scalar_zero C hscalar hR ht hy hT hY
  have hsmooth (i) : ContDiffAt ℝ ∞ (S i) (y i) := by
    have hv := (normalMovingChart_source_iff C (hpos i)).mp ((P i).inside (hp i))
    exact polarOriginalScalar_smoothAt C hv.1 hv.2
  apply reciprocal_family (U := fun i => metricScalarAt (P i).metric) (S := S)
    (c := fun i => (R i)⁻¹) hs _ (tendsto_inv_atTop_zero.comp hR) hzero (.of_forall hsmooth)
  · exact .of_forall fun i => (polarOriginalScalar_germ C (hpos i) (P i) (hp i)).symm
  · exact .of_forall fun i => (metricScalar_smooth (P i).metric).contMDiffAt.contDiffAt

end BryantLaw
