import TwoRadius.FIKDistanceCoordinate
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! The normalized FIK metric in the unit-weight normal disk bundle, using
distance from the zero section as the fibre norm. The connection splitting
at a point of the tautological bundle is Hom(L,Lᗮ) ⊕ L. -/

open Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace TwoRadius.Orbit
namespace Hopf

abbrev C2 := EuclideanSpace ℂ (Fin 2)
abbrev Base := Projectivization ℂ C2
/-- Incidence pairs (L,v) with v a vector in the complex line L. -/
abbrev Total := (L : Base) × L.submodule
abbrev Tangent (x : Total) := (x.1.submodule →ₗ[ℂ] x.1.submoduleᗮ) × x.1.submodule

private def generator (L : Base) : L.submodule :=
  ⟨L.rep, by rw [L.submodule_eq]; exact Submodule.mem_span_singleton_self _⟩

/-- Fubini–Study pairing in the convention of holomorphic sectional curvature
four. A horizontal vector is a linear map from the line to its complement. -/
def horizontal (L : Base) (u v : L.submodule →ₗ[ℂ] L.submoduleᗮ) : ℝ :=
  (⟪u (generator L), v (generator L)⟫_ℂ).re / ‖L.rep‖^2

private theorem generator_ne (L : Base) : generator L≠0 :=
  fun h => L.rep_nonzero (congrArg Subtype.val h)

/-- Multiplying the vector spanning a projective line by any nonzero
complex scalar leaves the horizontal pairing unchanged. -/
theorem horizontal_in_frame (L : Base) (u v : L.submodule →ₗ[ℂ] L.submoduleᗮ)
    {e : L.submodule} (he : e≠0) :
    horizontal L u v=(⟪u e,v e⟫_ℂ).re / ‖e‖^2 := by
  obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one L.finrank_submodule (generator_ne L) e
  have hc : c≠0 := fun h => he (by rw [h,zero_smul])
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',norm_smul]
  change _=(((‖c‖:ℂ)^2)*_).re / (‖c‖*‖L.rep‖)^2
  rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
  unfold horizontal; field_simp [(norm_ne_zero_iff.mpr hc),(norm_ne_zero_iff.mpr L.rep_nonzero)]

/-- Polar decomposition of the Euclidean metric in a single Hermitian line. -/
theorem polar_pairing (L : Base) (w u v : L.submodule) (hw : w≠0) :
    (⟪w,u⟫_ℂ).re*(⟪w,v⟫_ℂ).re+(⟪w,u⟫_ℂ).im*(⟪w,v⟫_ℂ).im =
      ‖w‖^2*(⟪u,v⟫_ℂ).re := by
  obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one L.finrank_submodule hw u
  obtain ⟨d,rfl⟩ := exists_smul_eq_of_finrank_eq_one L.finrank_submodule hw v
  rw [inner_smul_right w w c,inner_smul_right w w d,inner_smul_left w (d • w) c,inner_smul_right w w d,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w]
  set z := ((‖w‖:ℝ):ℂ)^2
  have hz : z=((‖w‖^2:ℝ):ℂ) := (Complex.ofReal_pow ..).symm
  change (c*z).re*(d*z).re+(c*z).im*(d*z).im=‖w‖^2*((starRingEnd ℂ c)*(d*z)).re
  rw [hz]
  simp only [
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

abbrev Tensor := (x : Total) → Tangent x → Tangent x → ℝ

/-- Pairing in the connection splitting, in geodesic normal coordinates.
Away from the bolt the real and imaginary parts give ds and the Hopf
connection respectively. At the bolt the normal plane has its Euclidean metric. -/
def orbitMetric (horizontalSq circleSq : ℝ → ℝ) : Tensor := fun x u v =>
  let s := ‖x.2‖
  let hu := ⟪x.2, u.2⟫_ℂ
  let hv := ⟪x.2, v.2⟫_ℂ
  horizontalSq s * horizontal x.1 u.1 v.1 +
    if x.2 = 0 then (⟪u.2, v.2⟫_ℂ).re else
      (hu.re/s)*(hv.re/s) + circleSq s*(hu.im/s^2)*(hv.im/s^2)

def metric (g : Profile) : Tensor := orbitMetric (fun s => g.a s ^ 2) (fun s => g.b s ^ 2)
def potential (g : Profile) (x : Total) : ℝ := g.e ‖x.2‖+2

theorem orbitMetric_congr {h₁ h₂ v₁ v₂ : ℝ → ℝ}
    (hh : ∀ s, 0≤s → h₁ s=h₂ s) (hv : ∀ s, 0≤s → v₁ s=v₂ s) :
    orbitMetric h₁ v₁=orbitMetric h₂ v₂ := by
  funext x u v
  simp only [orbitMetric,hh _ (norm_nonneg _),hv _ (norm_nonneg _)]

end Hopf

namespace FIK
/-- The FIK metric of equations (19), (36) in the arclength gauge.
The published horizontal coefficient is φ, the circle coefficient is
φ_r=F(φ,μ), and the real metric is scaled by four. -/
def metric : Hopf.Tensor := fun x u v =>
  let s := ‖x.2‖
  let φ := 1+momentAt s/2
  let angularScale := if x.2=0 then 1 else 4*solitonPolynomial φ (Real.sqrt 2)/s^2
  4*φ*Hopf.horizontal x.1 u.1 v.1 + angularScale*(⟪u.2,v.2⟫_ℂ).re +
    (1-angularScale)*((⟪x.2,u.2⟫_ℂ).re/s)*((⟪x.2,v.2⟫_ℂ).re/s)

theorem metric_in_polar_frame : metric=Hopf.orbitMetric
    (fun s => 4*(1+momentAt s/2))
    (fun s => 4*solitonPolynomial (1+momentAt s/2) (Real.sqrt 2)) := by
  funext x u v
  by_cases hw : x.2=0
  · simp [metric,Hopf.orbitMetric,hw]
  · have hs := norm_ne_zero_iff.mpr hw
    have pair := Hopf.polar_pairing x.1 x.2 u.2 v.2 hw
    simp only [metric,Hopf.orbitMetric,ite_eq_right hw]
    set q := 4*solitonPolynomial (1+momentAt ‖x.2‖/2) (Real.sqrt 2)
    field_simp [hs]
    linear_combination (norm := ring_nf) -(2*q)*pair

def potential (x : Hopf.Total) := 2+(momentAt ‖x.2‖-2)/Real.sqrt 2

theorem metric_at_bolt (L : Hopf.Base) (u v : Hopf.Tangent ⟨L,0⟩) :
    metric ⟨L,0⟩ u v=4*Hopf.horizontal L u.1 v.1+(⟪u.2,v.2⟫_ℂ).re := by
  simp [metric,momentAt_zero]

end FIK

namespace SignedBolt
variable {g : Profile} {A B : ℝ} (bolt : SignedBolt g 1) (o : Equations g) (ac : ConicalEnd g A B)
    (k : ∀ s, 0<s → g.a s*deriv g.a s=g.b s) (a0 : g.a 0^2=4)
include bolt o ac k a0

theorem fik_metric_and_potential : Hopf.metric g=FIK.metric ∧ Hopf.potential g=FIK.potential := by
  have model {s : ℝ} (hs : 0≤s) := bolt.moment_eq_model o ac k a0 hs
  obtain ⟨Yeq,peq,_⟩ := bolt.explicit_profile o ac k a0
  constructor
  · rw [FIK.metric_in_polar_frame]; apply Hopf.orbitMetric_congr
    · intro s hs
      rw [← model hs]; unfold Profile.moment; ring
    · intro s hs
      rw [Yeq s hs,model hs]; exact (FIK.original_profile (t := FIK.momentAt s) (sq_nonneg _)).symm
  · funext x
    unfold Hopf.potential FIK.potential
    rw [peq _ (norm_nonneg _),model (norm_nonneg _)]; ring

/-- The squared horizontal radius and the vertical radius of the link both
equal 1/√2 in the coframe of the paper. -/
theorem fik_link : A=Real.sqrt (1/Real.sqrt 2) ∧ B=1/Real.sqrt 2 := by
  have hsq := Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have hs := Real.sqrt_pos.mpr (show 0<(2:ℝ) by norm_num)
  have speed := (bolt.explicit_profile o ac k a0).2.2
  have hlim := ac.b_linear.div_const (Real.sqrt 2)
  have hb : 1/2=B/Real.sqrt 2 := tendsto_nhds_unique ac.potential_rate (hlim.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
    rw [speed s h.le]; ring))
  have hB : B=1/Real.sqrt 2 := by
    apply (eq_div_iff hs.ne').mpr
    have eq := (eq_div_iff hs.ne').mp hb
    nlinarith [congrArg (· * Real.sqrt 2) eq]
  have ab : A*A=B := tendsto_nhds_unique (ac.a_linear.mul ac.a_rate) (ac.b_linear.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
    rw [← k s h]; ring))
  exact ⟨by rw [← hB,← ab,Real.sqrt_mul_self (ac.short_positive.trans ac.short_axis).le],hB⟩

end SignedBolt
end TwoRadius.Orbit
