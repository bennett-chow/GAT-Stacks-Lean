import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Coordinates
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! Uniqueness of the genuine radial dilation germs across all buffered annuli. -/
noncomputable section
open Set Manifold Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Operator
variable {Y : Type*} [MetricSpace Y] {b : Y} {S : SmoothRadialRegion b}
  {a c A C l h : ℝ}

/-- Two radial cutoff flows agree on a whole shell overlap. Both follow the same uncut
smooth gradient field there, and each fixes the genuine unit level at time zero. -/
theorem RadialDilation.flow_log_eq_of_common_interval
    (D : RadialDilation S (a ^ 2) (c ^ 2)) (F : RadialDilation S (A ^ 2) (C ^ 2))
    (ha : 0 < a) (hA : 0 < A) (hl : 0 < l) (hl₁ : l < 1) (hh₁ : 1 < h)
    (H : Ioo l h ⊆ Ioo a c) (H' : Ioo l h ⊆ Ioo A C)
    {r : ℝ} (hr : r ∈ Ioo l h) (z : radialUnitLink b) :
    D.flow (Real.log r) z.val = F.flow (Real.log r) z.val := by
  let := S.atlas
  let := S.manifold
  let X := (1 / 2 : ℝ) • gradFun S.metric (radialPotential b)
  have hs := (gradFun_contMDiff_total S.metric S.smooth).const_smul_section (a := (1 / 2 : ℝ))
  have hzero : 0 ∈ Ioo (Real.log l) (Real.log h) := ⟨Real.log_neg hl hl₁,Real.log_pos hh₁⟩
  have hγ {u v : ℝ} (B : RadialDilation S (u ^ 2) (v ^ 2)) (hu : 0 < u)
      (hh : Ioo l h ⊆ Ioo u v) : IsMIntegralCurveOn (fun s => B.flow s z.val) X
        (Ioo (Real.log l) (Real.log h)) := by
    intro s hs'
    have he : Real.exp s ∈ Ioo l h := by
      have hl' := Real.exp_lt_exp.mpr hs'.1
      have hh' := Real.exp_lt_exp.mpr hs'.2
      rw [Real.exp_log hl] at hl'
      rw [Real.exp_log (zero_lt_one.trans hh₁)] at hh'
      exact ⟨hl',hh'⟩
    have hr' := hh he
    have h₁ := hh (show (1 : ℝ) ∈ Ioo l h from ⟨hl₁,hh₁⟩)
    have hband : Real.exp (2 * s) * radialPotential b z.val ∈ Icc (u ^ 2) (v ^ 2) := by
      rw [z.property,mul_one,two_mul,Real.exp_add]
      constructor <;> nlinarith [hr'.1,hr'.2]
    have hact := B.radial z.val s
      (by rw [z.property]; constructor <;> nlinarith [h₁.1,h₁.2]) hband
    exact (B.velocity z.val s (hact.symm ▸ hband)).hasMFDerivWithinAt
  have hh := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hzero
    (hs.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)) (hγ D ha H) (hγ F hA H')
    ((D.zero z.val).trans (F.zero z.val).symm)
  exact hh ⟨Real.log_lt_log hl hr.1,Real.log_lt_log (hl.trans hr.1) hr.2⟩

/-- In particular a fixed radius has one angular parameterization independently of the
choice of cutoff, as soon as both buffered open intervals contain it and the unit level. -/
theorem RadialDilation.flow_log_eq (D : RadialDilation S (a ^ 2) (c ^ 2))
    (F : RadialDilation S (A ^ 2) (C ^ 2)) (ha : 0 < a) (hA : 0 < A)
    (ha₁ : a < 1) (hc₁ : 1 < c) (hA₁ : A < 1) (hC₁ : 1 < C)
    {r : ℝ} (hr : r ∈ Ioo a c) (hr' : r ∈ Ioo A C) (z : radialUnitLink b) :
    D.flow (Real.log r) z.val = F.flow (Real.log r) z.val :=
  D.flow_log_eq_of_common_interval F ha hA (ha.trans_le (le_max_left a A))
    (max_lt ha₁ hA₁) (lt_min hc₁ hC₁)
    (Ioo_subset_Ioo (le_max_left ..) (min_le_left ..))
    (Ioo_subset_Ioo (le_max_right ..) (min_le_right ..))
    ⟨max_lt hr.1 hr'.1,lt_min hr.2 hr'.2⟩ z

end DifferentialGeometry.FourManifold
