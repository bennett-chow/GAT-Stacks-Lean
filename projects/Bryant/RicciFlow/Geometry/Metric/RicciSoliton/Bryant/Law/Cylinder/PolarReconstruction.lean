/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarAngularJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarGramModel

/-! # Reconstructing the moving Gram from its angular and scalar parts -/

noncomputable section
open Filter Set Manifold
open scoped Topology Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Dir" => NormalEndChart.radialDirection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Logarithmic height and direction in the fixed punctured coordinate domain. -/
def logPolarParameter (y : Cart) : ℝ × Cart := (Real.log ‖y‖, Dir y)

/-- The point at logarithmic height `z` corresponding to an extended direction. -/
def pointFromLogPolar (q : ℝ × Cart) : Cart := Real.exp q.1 • Dir q.2

theorem logPolarParameter_smooth {y : Cart} (hy : y ≠ 0) : ContDiffAt ℝ ∞ logPolarParameter y := by
  have hn := contDiffAt_norm (n := ∞) ℝ hy
  exact ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hy)).comp y hn).prodMk
    ((hn.inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id)

theorem pointFromLogPolar_smooth {q : ℝ × Cart} (hy : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ pointFromLogPolar q := by
  have hd := ((contDiffAt_norm (n := ∞) ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
  exact (Real.contDiff_exp.contDiffAt.comp q contDiffAt_fst).smul (hd.comp q contDiffAt_snd)

theorem norm_pointFromLogPolar {q : ℝ × Cart} (hy : q.2 ≠ 0) :
    ‖pointFromLogPolar q‖ = Real.exp q.1 := by
  simp [pointFromLogPolar,norm_smul,NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hy)]

theorem direction_pointFromLogPolar {q : ℝ × Cart} (hy : q.2 ≠ 0) :
    Dir (pointFromLogPolar q) = Dir q.2 :=
  NormalEndChart.radialDirection_ray (Real.exp_pos _) (NormalEndChart.norm_radialDirection
    (norm_pos_iff.mpr hy))

theorem pointFromLogPolar_parameter {y : Cart} (hy : y ≠ 0) :
    pointFromLogPolar (logPolarParameter y) = y := by
  have h := NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hy)
  have hd : Dir (Dir y) = Dir y := by
    change ‖Dir y‖⁻¹ • Dir y = Dir y
    rw [h,inv_one,one_smul]
  change Real.exp (Real.log ‖y‖) • Dir (Dir y) = y
  rw [Real.exp_log (norm_pos_iff.mpr hy),hd]
  exact NormalEndChart.norm_smul_radialDirection (norm_pos_iff.mpr hy)

/-- Scalar curvature in the original metric at the moving coordinate point. -/
def polarOriginalScalar (C : NormalEndChart g f) (R t : ℝ) (y : Cart) : ℝ :=
  metricScalarAt g (C.chart (logPolarMap R t y))

theorem polarGramModel_reconstruct (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R)
    {y : Cart} (hy : y ≠ 0) (hs : C.start < movingHeight R t (Real.log ‖y‖)) (v w : Cart) :
    polarGramModel C R t y v w = (movingAngularForm C R t v w (logPolarParameter y) +
      (1 - polarOriginalScalar C R t y)⁻¹ * ⟪Dir y,v⟫_ℝ * ⟪Dir y,w⟫_ℝ) / ‖y‖^2 := by
  have hpos := norm_pos_iff.mpr hy
  have hn := NormalEndChart.norm_radialDirection hpos
  have hd : Dir (Dir y) = Dir y := by
    change ‖Dir y‖⁻¹ • Dir y = Dir y
    rw [hn,inv_one,one_smul]
  have hp : logPolarMap R t y ∈ C.chart.source := by
    apply (C.source_iff _).mpr
    rwa [logPolarMap,norm_radialMap hpos (C.start_pos.trans hs).le]
  rw [polarGramModel_apply,logPolarGram_blocks C hR hpos hs,C.radialGram_eq hp]
  dsimp only [movingAngularForm,logPolarParameter,polarOriginalScalar]
  rw [hd]
  rfl

theorem logPolarMap_at_polar {R t : ℝ} {q : ℝ × Cart} (hy : q.2 ≠ 0) :
    logPolarMap R t (pointFromLogPolar q) = movingHeight R t q.1 • Dir q.2 := by
  rw [logPolarMap_eq,norm_pointFromLogPolar hy,Real.log_exp]
  change _ • Dir (pointFromLogPolar q) = _
  rw [direction_pointFromLogPolar hy]

theorem logPolarMap_derivative_tangential {R t : ℝ} {q : ℝ × Cart} (hy : q.2 ≠ 0) (v : Cart) :
    let a := NormalEndChart.polarTangent q.2 v
    fderiv ℝ (logPolarMap R t) (pointFromLogPolar q) a =
      (movingHeight R t q.1 / Real.exp q.1) • a := by
  have hn := norm_pointFromLogPolar hy
  have hp : 0 < ‖pointFromLogPolar q‖ := hn ▸ Real.exp_pos _
  have hdir := direction_pointFromLogPolar hy
  let a := NormalEndChart.polarTangent q.2 v
  have horth : ⟪Dir q.2, a⟫_ℝ = 0 := NormalEndChart.inner_angularPart _ _
    (NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hy))
  dsimp only
  rw [logPolarMap_derivative R t hp]
  change _ • NormalEndChart.angularPart (Dir (pointFromLogPolar q)) a +
    (_ * ⟪Dir (pointFromLogPolar q),a⟫_ℝ) • Dir (pointFromLogPolar q) = _
  rw [hdir,horth,mul_zero,zero_smul,add_zero,hn,Real.log_exp]
  simp only [NormalEndChart.angularPart,horth,zero_smul,sub_zero]
  rfl

end BryantLaw
