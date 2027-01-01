/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Local
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Uniform normalized jets of radial affine reparameterizations on the unit sphere. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "Id" => ContinuousLinearMap.id ℝ V

/-- Extend the unit direction to a globally smooth function by cutting it off inside
the half-ball. Its first two derivatives have one finite bound on the unit sphere. -/
private theorem exists_smooth_direction : ∃ (U : V → V) (C : ℝ), 1 ≤ C ∧ ContDiff ℝ ∞ U ∧
    (∀ x, 1 / 2 ≤ ‖x‖ → U x = ‖x‖⁻¹ • x) ∧ ∀ x, ‖x‖ = 1 →
      ‖fderiv ℝ U x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ C := by
  let b : ContDiffBump (0 : V) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let U (x : V) := (1-b x) • (‖x‖⁻¹ • x)
  have hu : ContDiff ℝ ∞ U := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [b.eventuallyEq_one] with z hz
      simp only [U,show b z = 1 from hz,sub_self,zero_smul]
    · exact (contDiffAt_const.sub b.contDiff.contDiffAt).smul
        (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)
  have hK := isCompact_sphere (0:V) 1
  let h₁ := hu.fderiv_right (m := ∞) (by simp)
  let h₂ := h₁.fderiv_right (m := 1) (by simp)
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn h₁.continuous.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn h₂.continuous.continuousOn
  refine ⟨U,max 1 (max A B),le_max_left ..,hu,?_,?_⟩
  · intro x hx
    have hb : b x = 0 := b.zero_of_le_dist (by simpa [b] using hx)
    simp only [U,hb,sub_zero,one_smul]
  · intro x hx
    have hm : x ∈ sphere (0:V) 1 := by simpa using hx
    exact ⟨(hA x hm).trans ((le_max_left ..).trans (le_max_right ..)),
      (hB x hm).trans ((le_max_right ..).trans (le_max_right ..))⟩

/-- For each normalized radius, this smooth chart is the actual affine radial lift near
the unit sphere and has derivative and Hessian errors controlled by one universal constant. -/
theorem exists_normalized_affine_radial_jet_bound : ∃ K ≥ (1:ℝ),
    ∀ (l m w : ℝ), 0 ≤ w → |l - 1| ≤ 2 * w → |m| ≤ 4 * w →
    ∃ F : V → V, ContDiff ℝ ∞ F ∧ (∀ z, 1 / 2 ≤ ‖z‖ → F z = l • z + m • (‖z‖⁻¹ • z)) ∧
      ∀ z, ‖z‖ = 1 → ‖fderiv ℝ F z - Id‖ ≤ K * w ∧ ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K * w := by
  obtain ⟨U,C,hC,hu,he,hjet⟩ := exists_smooth_direction
  refine ⟨2+4*C,by linarith,?_⟩
  intro l m w hw hl hm
  let L := l • Id
  let F (x : V) := L x + m • U x
  have hF : ContDiff ℝ ∞ F := L.contDiff.add (hu.const_smul m)
  have hd (x : V) : fderiv ℝ F x = L + m • fderiv ℝ U x :=
    (L.hasFDerivAt.add (((hu.differentiable (by simp) x).hasFDerivAt).const_smul m)).fderiv
  refine ⟨F,hF,fun z hz => by change l • z + m • U z = _; rw [he z hz],?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := hjet z hz
  have hs₁ := mul_le_mul hm h₁ (norm_nonneg _) (by linarith)
  have hs₂ := mul_le_mul hm h₂ (norm_nonneg _) (by linarith)
  refine ⟨?_,?_⟩
  · rw [hd,show L + m • fderiv ℝ U z - Id = (l-1) • Id + m • fderiv ℝ U z by
      simp only [L,sub_smul,one_smul]; abel]
    apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_id,mul_one]
    linarith
  · rw [funext hd]
    have hD := (hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
    have hS := (hasFDerivAt_const L z).add (hD.hasFDerivAt.const_smul m)
    erw [hS.fderiv,zero_add,norm_smul,Real.norm_eq_abs]
    linarith

end DifferentialGeometry.FourManifold
