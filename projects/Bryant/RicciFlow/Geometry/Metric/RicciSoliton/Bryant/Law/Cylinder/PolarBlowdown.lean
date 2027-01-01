/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.BlowdownMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CartesianMixed

/-! # A single Euclidean coordinate domain for the blow-down

Write a point of punctured Euclidean four-space as `exp(z) θ`. The chart sends
it to the end point with angle `θ` and height `R(1-t)+sqrt(R) z`. A compact
interval in the axial variable times the entire angular sphere is a compact
Euclidean annulus. The spatial metric has no angular-axial cross term. -/

noncomputable section
open Manifold Bundle Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Coordinate map before applying the actual normal end parametrization. -/
def logPolarMap (R t : ℝ) : Euc 4 → Euc 4 :=
  radialMap (fun s => movingHeight R t (Real.log s))

theorem logPolarMap_eq (R t : ℝ) (y : Euc 4) :
    logPolarMap R t y = movingHeight R t (Real.log ‖y‖) • radialDirection y := by
  simp only [logPolarMap, radialMap, radialDirection, smul_smul, div_eq_mul_inv]

/-- The spatial differential, separating a round angular vector from its axial increment. -/
theorem logPolarMap_derivative (R t : ℝ) {y : Euc 4} (hy : 0 < ‖y‖) (v : Euc 4) :
    let n := radialDirection y
    let s := movingHeight R t (Real.log ‖y‖)
    fderiv ℝ (logPolarMap R t) y v =
      (s / ‖y‖) • NormalEndChart.angularPart n v + (√R / ‖y‖ * ⟪n,v⟫_ℝ) • n := by
  have hd : HasDerivAt (fun ρ => movingHeight R t (Real.log ρ)) (√R / ‖y‖) ‖y‖ := by
    apply (((Real.hasDerivAt_log hy.ne').const_mul (√R)).const_add (R*(1-t))).congr_deriv
    ring
  rw [logPolarMap, fderiv_radialMap_apply hy hd]
  simp only [radialAction,NormalEndChart.angularPart,smul_sub,smul_smul]
  module

/-- The intrinsic metric expressed on the fixed Euclidean punctured domain. -/
def logPolarGram (C : NormalEndChart g f) (R t : ℝ) (y v w : Euc 4) : ℝ :=
  C.gram (logPolarMap R t y) (fderiv ℝ (logPolarMap R t) y v)
    (fderiv ℝ (logPolarMap R t) y w) / R

/-- Complete block formula in moving coordinates, prior to taking any limit. -/
theorem logPolarGram_blocks (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R) {y : Euc 4}
    (hy : 0 < ‖y‖) (hs : C.start < movingHeight R t (Real.log ‖y‖)) (v w : Euc 4) :
    let n := radialDirection y
    let s := movingHeight R t (Real.log ‖y‖)
    logPolarGram C R t y v w =
      (C.angularForm s n v w / R +
        C.radialGram (logPolarMap R t y) * ⟪n,v⟫_ℝ * ⟪n,w⟫_ℝ) / ‖y‖^2 := by
  let n := radialDirection y
  let s := movingHeight R t (Real.log ‖y‖)
  let u := logPolarMap R t y
  have he : u = s • n := logPolarMap_eq ..
  have hn : ‖n‖ = 1 := NormalEndChart.norm_radialDirection hy
  have hp : u ∈ C.chart.source := he ▸ C.ray_mem hs hn
  have hdir : NormalEndChart.radialDirection u = n := by
    rw [he,NormalEndChart.radialDirection_ray (C.start_pos.trans hs) hn]
  have hinner (a : Euc 4) : C.gram u n a = C.radialGram u * ⟪n,a⟫_ℝ := by
    have h := C.radial_inner hp a
    change C.gram u (NormalEndChart.radialDirection u) a =
      _ * ⟪NormalEndChart.radialDirection u,a⟫_ℝ at h
    rwa [hdir,← C.radialGram_eq hp] at h
  let av := NormalEndChart.angularPart n v
  let aw := NormalEndChart.angularPart n w
  have hva : C.gram u av n = 0 := by
    rw [show C.gram u av n = C.gram u n av from g.symm _ _ _, hinner,
      NormalEndChart.inner_angularPart n v hn,mul_zero]
  have hwa : C.gram u n aw = 0 := by
    rw [hinner,NormalEndChart.inner_angularPart n w hn,mul_zero]
  have hnn : C.gram u n n = C.radialGram u := by
    change _ = C.gram u (NormalEndChart.radialDirection u) (NormalEndChart.radialDirection u)
    rw [hdir]
  have hang : C.angularForm s n v w = s^2 * C.gram u av aw := by
    rw [he]
    rfl
  dsimp only
  rw [logPolarGram,logPolarMap_derivative R t hy v,logPolarMap_derivative R t hy w]
  change C.gram u ((s/‖y‖) • av + (√R/‖y‖*⟪n,v⟫_ℝ) • n)
      ((s/‖y‖) • aw + (√R/‖y‖*⟪n,w⟫_ℝ) • n) / R =
    (C.angularForm s n v w / R + C.radialGram u * ⟪n,v⟫_ℝ * ⟪n,w⟫_ℝ) / ‖y‖^2
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,hva,hwa,hnn,mul_zero,add_zero,
    zero_add,hang]
  field_simp
  rw [Real.sq_sqrt hR.le]
  ring

end BryantLaw
