/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarBlowdown

/-! # Joint convergence of the rescaled metric in log-polar coordinates

The base point, time and both test vectors may vary along the blow-down.
The limiting quadratic form is the pullback of the product of the line and
the round sphere of squared radius `4 * (1-t)` under `y ↦ (log ‖y‖, y/‖y‖)`.
-/

noncomputable section
open Manifold Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The line coordinate has differential `v ↦ ⟪y/‖y‖,v⟫/‖y‖`. The complementary
angular differential is the orthogonal projection divided by the same norm. -/
def logPolarCylinderGram (t : ℝ) (y v w : Euc 4) : ℝ :=
  let n := radialDirection y
  (4 * (1 - t) * ⟪NormalEndChart.angularPart n v, NormalEndChart.angularPart n w⟫_ℝ +
    ⟪n, v⟫_ℝ * ⟪n, w⟫_ℝ) / ‖y‖ ^ 2

/-- Continuous convergence to the round shrinking product at every nonzero point. -/
theorem tendsto_logPolarGram (C : NormalEndChart g f) (hround : C.UniformRoundLimit)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Euc 4 → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y v w : ι → Euc 4}
    {T : ℝ} {Y V W : Euc 4} (hr : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T))
    (hy : Tendsto y L (𝓝 Y)) (hv : Tendsto v L (𝓝 V)) (hw : Tendsto w L (𝓝 W))
    (hT : T < 1) (hY : Y ≠ 0) :
    Tendsto (fun i => logPolarGram C (R i) (t i) (y i) (v i) (w i)) L
      (𝓝 (logPolarCylinderGram T Y V W)) := by
  let n := fun i => radialDirection (y i)
  let N := radialDirection Y
  let s := fun i => movingHeight (R i) (t i) (Real.log ‖y i‖)
  have hN : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hnorm : ∀ᶠ i in L, 0 < ‖y i‖ := hy.norm.eventually (lt_mem_nhds (norm_pos_iff.mpr hY))
  have hn : Tendsto n L (𝓝 N) := (hy.norm.inv₀ hN).smul hy
  have hunit : ∀ᶠ i in L, ‖n i‖ = 1 :=
    hnorm.mono (fun _ h => NormalEndChart.norm_radialDirection h)
  have hlog := (Real.continuousAt_log hN).tendsto.comp hy.norm
  obtain ⟨hscale, hs⟩ := movingHeight_asymptotics hr ht hlog hT
  have hangle {a : ι → Euc 4} {A : Euc 4} (ha : Tendsto a L (𝓝 A)) :
      Tendsto (fun i => NormalEndChart.angularPart (n i) (a i)) L
        (𝓝 (NormalEndChart.angularPart N A)) :=
    ha.sub ((hn.inner ha).smul hn)
  have hav := hangle hv
  have haw := hangle hw
  have herr := angular_error_blowdown C hround hs hunit
    ((hav.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le)
    ((haw.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le)
  have hang := (herr.add (hav.inner haw))
  simp only [sub_add_cancel, zero_add] at hang
  have hP : Tendsto (fun i => logPolarMap (R i) (t i) (y i)) L
      (comap (norm : Euc 4 → ℝ) atTop) := by
    apply tendsto_comap_iff.mpr
    apply hs.congr'
    filter_upwards [hs.eventually_gt_atTop 0, hunit] with i hi hi'
    dsimp only [Function.comp_apply]
    rw [logPolarMap_eq, norm_smul, Real.norm_eq_abs]
    change s i = |s i| * ‖n i‖
    rw [abs_of_pos (show 0 < s i from hi), hi', mul_one]
  have hrad := radialGram_blowdown C hscalar hP
  have hblock := ((hscale.const_mul 4).mul hang).add
    ((hrad.mul (hn.inner hv)).mul (hn.inner hw))
  simp only [one_mul] at hblock
  apply (hblock.div (hy.norm.pow 2) (pow_ne_zero _ hN)).congr'
  filter_upwards [hr.eventually_gt_atTop 0, hs.eventually_gt_atTop C.start, hnorm]
    with i hi hi' hiy
  rw [logPolarGram_blocks C hi hiy hi']
  simp only [Pi.div_apply, Function.comp_apply]
  apply congrArg (fun x : ℝ => x / ‖y i‖ ^ 2)
  apply congrArg (fun x : ℝ => x + C.radialGram (logPolarMap (R i) (t i) (y i)) *
    ⟪n i, v i⟫_ℝ * ⟪n i, w i⟫_ℝ)
  change 4 * (s i / R i) * (C.angularForm (s i) (n i) (v i) (w i) / (4 * s i)) = _
  change _ = C.angularForm (s i) (n i) (v i) (w i) / R i
  have hp : 0 < s i := C.start_pos.trans hi'
  field_simp

end BryantLaw
