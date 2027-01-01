/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceScalar
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeightedShell

/-! # Polynomially controlled smooth coefficients on a Cartesian exterior -/

noncomputable section
open Set Filter Topology
open scoped ContDiff InnerProductSpace
namespace BryantBlueprint

local notation "E" => Euc 4
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop

/-- The coefficient extends smoothly about every sufficiently remote point, with polynomial
bounds uniform on the exterior at every fixed Cartesian derivative order. -/
structure ExteriorPolynomial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) : Prop where
  smooth : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ u x
  jets : PolynomialJetGrowth u

namespace ExteriorPolynomial

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An eventual smoothness condition holds throughout a fixed open exterior. -/
theorem smoothOn_tail {u : E → F} (h : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ u x) :
    ∃ S : ℝ, ContDiffOn ℝ ∞ u {x | S < ‖x‖} := by
  obtain ⟨S, hS⟩ := eventually_on_exterior h
  exact ⟨S, fun x hx => (hS x hx).contDiffWithinAt⟩

/-- Simultaneous smoothness of finitely many exterior coefficients can be used on an open tail. -/
private theorem common_domain {u : E → F} {v : E → G} (hu : ExteriorPolynomial u)
    (hv : ExteriorPolynomial v) :
    ∃ U : Set E, IsOpen U ∧ U ∈ ∞₄ ∧ ContDiffOn ℝ ∞ u U ∧ ContDiffOn ℝ ∞ v U := by
  obtain ⟨S, hS⟩ := eventually_on_exterior (hu.smooth.and hv.smooth)
  exact ⟨{x | S < ‖x‖}, isOpen_lt continuous_const continuous_norm,
    tendsto_comap.eventually (eventually_gt_atTop _), fun x hx => (hS x hx).1.contDiffWithinAt,
    fun x hx => (hS x hx).2.contDiffWithinAt⟩

theorem const (w : F) : ExteriorPolynomial (fun _ : E => w) :=
  ⟨.of_forall fun _ => contDiffAt_const, polynomialJetGrowth_of_temperate (.const _)⟩

theorem id : ExteriorPolynomial (id : E → E) :=
  ⟨.of_forall fun _ => contDiffAt_id,
    polynomialJetGrowth_of_temperate Function.HasTemperateGrowth.id⟩

theorem norm : ExteriorPolynomial (norm : E → ℝ) :=
  ⟨(tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))).mono
    (fun _ hx => contDiffAt_norm ℝ (norm_pos_iff.mp hx)), polynomialJetGrowth_norm⟩

theorem radialDirection : ExteriorPolynomial NormalEndChart.radialDirection :=
  ⟨(tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))).mono (fun _ hx =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp hx)).inv hx.ne').smul contDiffAt_id),
    NormalEndChart.polynomialJetGrowth_radialDirection⟩

theorem sub {u v : E → F} (hu : ExteriorPolynomial u) (hv : ExteriorPolynomial v) :
    ExteriorPolynomial (fun x => u x - v x) := by
  obtain ⟨U, hU, hUt, h₁, h₂⟩ := common_domain hu hv
  exact ⟨(hu.smooth.and hv.smooth).mono (fun _ h => h.1.sub h.2),
    PolynomialJetGrowth.sub_on hU hUt h₁ h₂ hu.jets hv.jets⟩

theorem smul {u : E → ℝ} {v : E → F} (hu : ExteriorPolynomial u) (hv : ExteriorPolynomial v) :
    ExteriorPolynomial (fun x => u x • v x) := by
  obtain ⟨U, hU, hUt, h₁, h₂⟩ := common_domain hu hv
  exact ⟨(hu.smooth.and hv.smooth).mono (fun _ h => h.1.smul h.2),
    PolynomialJetGrowth.smul_on hU hUt h₁ h₂ hu.jets hv.jets⟩

theorem add {u v : E → F} (hu : ExteriorPolynomial u) (hv : ExteriorPolynomial v) :
    ExteriorPolynomial (fun x => u x + v x) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using hu.sub ((const (-1 : ℝ)).smul hv)

theorem mul {u v : E → ℝ} (hu : ExteriorPolynomial u) (hv : ExteriorPolynomial v) :
    ExteriorPolynomial (fun x => u x * v x) := hu.smul hv

theorem clm_apply {u : E → F →L[ℝ] G} {v : E → F} (hu : ExteriorPolynomial u)
    (hv : ExteriorPolynomial v) : ExteriorPolynomial (fun x => u x (v x)) := by
  obtain ⟨U, hU, hUt, h₁, h₂⟩ := common_domain hu hv
  exact ⟨(hu.smooth.and hv.smooth).mono (fun _ h => h.1.clm_apply h.2),
    PolynomialJetGrowth.clm_apply_on hU hUt h₁ h₂ hu.jets hv.jets⟩

theorem fderiv {u : E → F} (hu : ExteriorPolynomial u) :
    ExteriorPolynomial (fderiv ℝ u) :=
  ⟨hu.smooth.mono (fun _ h => h.fderiv_right (m := ∞) le_rfl), hu.jets.fderiv⟩

end ExteriorPolynomial
end BryantBlueprint
