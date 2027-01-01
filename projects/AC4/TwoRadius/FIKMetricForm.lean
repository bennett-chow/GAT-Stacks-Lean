import TwoRadius.FIKNormalPlane
import Mathlib.LinearAlgebra.BilinearForm.Properties

open scoped InnerProductSpace
noncomputable section
namespace TwoRadius.Orbit

namespace Hopf
private theorem re_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) :
    (⟪u,v⟫_ℂ).re=(⟪v,u⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) u v

theorem horizontal_symm (L : Base) (u v : L.submodule →ₗ[ℂ] L.submoduleᗮ) :
    horizontal L u v=horizontal L v u := by
  unfold horizontal; rw [re_symm]

theorem horizontal_self_pos (L : Base) {u : L.submodule →ₗ[ℂ] L.submoduleᗮ} (hu : u≠0) :
    0<horizontal L u u := by
  have gen : (⟨L.rep,by rw [L.submodule_eq]; exact Submodule.mem_span_singleton_self _⟩ : L.submodule)≠0 :=
    fun h => L.rep_nonzero (congrArg Subtype.val h)
  let e : L.submodule := ⟨L.rep,by rw [L.submodule_eq]; exact Submodule.mem_span_singleton_self _⟩
  have une : u e≠0 := by
    intro h; apply hu; apply LinearMap.ext; intro x
    obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one L.finrank_submodule gen x
    change u (c • e)=0
    rw [map_smul,h,smul_zero]
  rw [horizontal_in_frame L u u (e := e) gen]
  have heq : (⟪u e,u e⟫_ℂ).re=‖u e‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (u e)).symm
  rw [heq]; exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr une)) (sq_pos_of_pos (norm_pos_iff.mpr gen))
end Hopf

namespace FIK

theorem metric_symm (x : Hopf.Total) (u v : Hopf.Tangent x) :
    metric x u v=metric x v u := by
  unfold metric
  rw [Hopf.horizontal_symm x.1 u.1 v.1,Hopf.re_symm u.2 v.2]; ring

private theorem metric_add_right (x : Hopf.Total) (u v z : Hopf.Tangent x) :
    metric x u (v+z)=metric x u v+metric x u z := by
  unfold metric Hopf.horizontal
  simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,inner_add_right,Complex.add_re]
  ring

private theorem metric_smul_right (x : Hopf.Total) (u v : Hopf.Tangent x) (c : ℝ) :
    metric x u (c • v)=c*metric x u v := by
  unfold metric Hopf.horizontal
  simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,inner_smul_right_eq_smul,
    Complex.smul_re,smul_eq_mul]
  rw [inner_smul_right_eq_smul x.2 v.2 c,inner_smul_right_eq_smul u.2 v.2 c]
  simp only [Complex.smul_re,smul_eq_mul]; ring

/-- The field of pairings takes values in genuine real bilinear forms. -/
def metricForm (x : Hopf.Total) : LinearMap.BilinForm ℝ (Hopf.Tangent x) :=
  LinearMap.mk₂ ℝ (metric x)
    (fun a b c => by rw [metric_symm,metric_add_right,metric_symm x c a,metric_symm x c b])
    (fun c a b => by rw [metric_symm,metric_smul_right,metric_symm x b a]; rfl)
    (metric_add_right x) (fun c u v => metric_smul_right x u v c)

@[simp] theorem metricForm_apply (x : Hopf.Total) (u v : Hopf.Tangent x) :
    metricForm x u v=metric x u v := rfl

theorem metricForm_symm (x : Hopf.Total) : (metricForm x).IsSymm := ⟨metric_symm x⟩

private theorem moment_pos {s : ℝ} (hs : 0<s) : 0<momentAt s := by
  obtain ⟨r,rfl⟩ := arc_surjective s
  have hr : 0<r := arc_strict.lt_iff_lt.mp (by simpa only [arc_zero] using hs)
  rw [momentAt_arc]; exact sq_pos_of_pos hr

/-- Positive definiteness on every connection-split tangent space, including
the tangent space over each point of the singular sphere. -/
theorem metricForm_pos (x : Hopf.Total) {u : Hopf.Tangent x} (hu : u≠0) :
    0<metricForm x u u := by
  change 0<metric x u u
  rw [metric_in_polar_frame]; unfold Hopf.orbitMetric
  have mt : 0≤momentAt ‖x.2‖ := sq_nonneg _
  have hp : 0<4*(1+momentAt ‖x.2‖/2) := by positivity
  have re_self : (⟪u.2,u.2⟫_ℂ).re=‖u.2‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.2).symm
  have vert {q : ℝ} (hq : 0<q) (hw : x.2≠0) (hv : u.2≠0) :
      0<((⟪x.2,u.2⟫_ℂ).re/‖x.2‖)^2+q*((⟪x.2,u.2⟫_ℂ).im/‖x.2‖^2)^2 := by
    have pair := Hopf.polar_pairing x.1 x.2 u.2 u.2 hw
    rw [re_self] at pair
    have p : 0<‖x.2‖^2*‖u.2‖^2 := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))
    by_cases h : (⟪x.2,u.2⟫_ℂ).re=0
    · have hi : (⟪x.2,u.2⟫_ℂ).im≠0 := by intro hh; rw [h,hh] at pair; linarith
      rw [h,zero_div,zero_pow (by decide : (2:ℕ)≠0),zero_add]
      exact mul_pos hq (sq_pos_of_ne_zero (div_ne_zero hi (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero h (norm_ne_zero_iff.mpr hw))) (by positivity)
  by_cases hv : u.2=0
  · have h : u.1≠0 := fun z => hu (Prod.ext z hv)
    simpa [hv] using mul_pos hp (Hopf.horizontal_self_pos x.1 h)
  · have hh : 0≤Hopf.horizontal x.1 u.1 u.1 := by
      by_cases h : u.1=0
      · simp [Hopf.horizontal,h]
      · exact (Hopf.horizontal_self_pos x.1 h).le
    apply add_pos_of_nonneg_of_pos (mul_nonneg hp.le hh)
    by_cases hw : x.2=0
    · rw [ite_eq_left hw,re_self]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    · rw [ite_eq_right hw]; dsimp only; rw [original_profile mt]
      have mp := moment_pos (norm_pos_iff.mpr hw)
      have yp : 0<Y (momentAt ‖x.2‖) := by unfold Y; positivity
      convert vert yp hw hv using 1; ring

end FIK
end TwoRadius.Orbit
