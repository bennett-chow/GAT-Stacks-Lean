import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.Profile
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Quantitative scalar second-order chain rule for the actual shell-to-body comparison germ. -/
noncomputable section
open Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First and second Cartesian derivatives of an original scalar which agrees locally
with a bounded smooth test in a second system of coordinates. -/
theorem scalar_jet_bounds_of_coordinate_germ {G : E → E} {s f : E → ℝ} {x : E}
    (hG : ContDiffAt ℝ 2 G x) (hs : ContDiffAt ℝ 2 s (G x)) (he : f =ᶠ[𝓝 x] s ∘ G)
    {A B C D : ℝ} (hdG : ‖fderiv ℝ G x‖ ≤ A) (hddG : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ B)
    (hds : ‖fderiv ℝ s (G x)‖ ≤ C) (hdds : ‖fderiv ℝ (fderiv ℝ s) (G x)‖ ≤ D) :
    ‖fderiv ℝ f x‖ ≤ C*A ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C*B+D*A^2 := by
  let L := fderiv ℝ G
  let P := fderiv ℝ s
  let H := fderiv ℝ L x
  let R := fderiv ℝ P (G x)
  have h1 := hG.differentiableAt (by norm_num)
  have h2 := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hC := (norm_nonneg _).trans hds
  have hD := (norm_nonneg _).trans hdds
  have hA := (norm_nonneg _).trans hdG
  have hB := (norm_nonneg _).trans hddG
  have hfirst : fderiv ℝ f =ᶠ[𝓝 x] fun y => (P (G y)).comp (L y) := by
    filter_upwards [he.eventuallyEq_nhds,hG.eventually (by norm_num),
      h1.continuousAt (hs.eventually (by norm_num))] with y hy hGy hsy
    change ContDiffAt ℝ 2 s (G y) at hsy
    exact hy.fderiv_eq.trans
      (fderiv_comp y (hsy.differentiableAt (by norm_num)) (hGy.differentiableAt (by norm_num)))
  refine ⟨hfirst.self_of_nhds ▸ ((P (G x)).opNorm_comp_le (L x)).trans (by gcongr),?_⟩
  have second (v w : E) : fderiv ℝ (fderiv ℝ f) x v w =
      (P (G x)) (H v w) + R (L x v) (L x w) := by
    rw [hfirst.fderiv_eq,fderiv_clm_comp (c := fun y => P (G y)) (d := L) (h3.comp x h1) h2]
    rw [fderiv_fun_comp x h3 h1]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [second]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ C * (B*‖v‖*‖w‖) + D * (A*‖v‖) * (A*‖w‖) := by
      apply add_le_add
      · apply ((P (G x)).le_opNorm _).trans
        gcongr
        apply ((H v).le_opNorm w).trans
        gcongr
        exact (H.le_opNorm v).trans (mul_le_mul_of_nonneg_right hddG (norm_nonneg _))
      · apply ((R (L x v)).le_opNorm _).trans
        apply mul_le_mul _ ((L x).le_opNorm w |>.trans (by gcongr)) (norm_nonneg _) (by positivity)
        apply (R.le_opNorm _).trans
        gcongr
        exact ((L x).le_opNorm v).trans (by gcongr)
    _ = _ := by ring

/-- A direction with unit slope in the shell gives a uniformly transverse direction in
the harmonic body chart. The inverse Jacobian bound controls its length. -/
theorem unit_slope_of_coordinate_germ {G : E → E} {s f : E → ℝ} {x : E}
    (hG : DifferentiableAt ℝ G x) (hs : DifferentiableAt ℝ s (G x))
    (he : f =ᶠ[𝓝 x] s ∘ G) (hsur : Surjective (fderiv ℝ G x))
    (hinv : ∀ v, ‖v‖ ≤ 2 * ‖fderiv ℝ G x v‖) {w : E}
    (hw : ‖w‖ = 1) (hslope : fderiv ℝ s (G x) w = 1) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ fderiv ℝ f x v = 1 / 2 := by
  obtain ⟨q,hq⟩ := hsur w
  have hq' := hinv q
  rw [hq,hw,mul_one] at hq'
  refine ⟨(1 / 2:ℝ) • q,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2:ℝ))]
    linarith
  · rw [he.fderiv_eq,fderiv_comp x hs hG,map_smul,ContinuousLinearMap.comp_apply,hq,hslope]
    norm_num

end DifferentialGeometry.FourManifold
