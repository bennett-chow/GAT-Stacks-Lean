/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialForceLaw

/-! # Forcing bounds from the prescribed smooth data -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ContinuousLinearMap
open private ball_vector force_scale force_on_ball from
  RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact
open private jet_contract from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets

omit [FiniteDimensional ℂ E] in
private theorem background_slot {U : Set E} (op : IsOpen U) {A : E → Bilin} {C R : ℝ}
    (h : nativeJetBound U C 1 A) (hr : 1 ≤ R) (z : E) (hz : z ∈ U)
    (a d : E) (ha : ‖a‖ ≤ R) (hd : ‖d‖ ≤ R) :
    |A z a d| ≤ R ^ 2 * C ∧ ∀ v : E, ‖v‖ ≤ R →
      |fderiv ℝ (fun y => A y a d) z v| ≤ R ^ 3 * C := by
  obtain ⟨u, hu, rfl⟩ := ball_vector R hr a ha
  obtain ⟨w, hw, rfl⟩ := ball_vector R hr d hd
  have left := jet_contract op (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)
    (fun L => (L.le_opNorm_of_le hu).trans (mul_one _).le) h
  have slot : nativeJetBound U C 1 (fun y => A y u w) :=
    jet_contract op (ContinuousLinearMap.apply ℝ ℝ w)
      (fun L => (L.le_opNorm_of_le hw).trans (mul_one _).le) left
  have eq (y) : A y (R • u) (R • w) = R ^ 2 * A y u w := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  simp_rw [eq]
  constructor
  · rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
    exact mul_le_mul_of_nonneg_left (slot.1.2.1 z hz) (sq_nonneg R)
  intro v hv
  obtain ⟨t, ht, rfl⟩ := ball_vector R hr v hv
  have hr₀ := zero_le_one.trans hr
  rw [fderiv_const_mul ((slot.1.1 z hz).differentiableAt (by simp)), map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hr₀, abs_of_nonneg (sq_nonneg R)]
  have bound : |fderiv ℝ (fun y => A y u w) z t| ≤ C := (slot.2 t ht).2.1 z hz
  calc
    _ ≤ R * (R ^ 2 * C) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℂ E] in
/-- The size and first derivative of the corrected forcing are bounded
by the two fixed jets, at the original points and in the full ball of directions. -/
theorem spatial_force_estimate (U V : Set E) (l R C : ℝ) :
    SpatialForceEstimate U V l R C := by
  intro op sub hl hr hc
  have hr₀ : 0 ≤ R := zero_le_one.trans hr
  refine ⟨max (R ^ 2 * (C + C) + 2 * l * (R ^ 2 * C))
    (R ^ 3 * (C + C) + 2 * l * (R ^ 3 * C)), by positivity, ?_⟩
  intro g A L u f law hf hA
  unfold SpatialForceBounds
  intro H z hz a d ha hd
  have hzu := sub hz
  have eq : H a d =ᶠ[𝓝 z] fun y => nativeKahlerForcing f a d y + 2 * l * A y a d := by
    filter_upwards [op.mem_nhds hzu] with y hy
    exact spatial_force_law U g A L u f l op law hf.1.1.1.1 y hy a d
  have sf : DifferentiableAt ℝ (nativeKahlerForcing f a d) z := by
    obtain ⟨t, ht, rfl⟩ := ball_vector R hr a ha
    obtain ⟨w, hw, rfl⟩ := ball_vector R hr d hd
    rw [force_scale]
    exact (((native_forcing_bound E U f C op hf t w ht hw).1.1 z hzu).differentiableAt
      (by simp)).const_mul _
  have sa : DifferentiableAt ℝ (fun y => A y a d) z :=
    (((hA.1.1 z hzu).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  obtain ⟨b₁, b₂⟩ := force_on_ball U f R C hr op hf z hzu a d ha hd
  obtain ⟨c₁, c₂⟩ := background_slot op hA hr z hzu a d ha hd
  have hn := mul_nonneg zero_le_two hl
  refine ⟨(sf.add (sa.const_mul (2 * l))).congr_of_eventuallyEq eq, ?_, ?_⟩
  · rw [eq.eq_of_nhds]
    refine le_trans ((abs_add_le _ _).trans (add_le_add b₁ ?_)) (le_max_left _ _)
    rw [abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left c₁ hn
  intro v hv
  rw [eq.fderiv_eq, fderiv_fun_add sf (sa.const_mul _), fderiv_const_mul sa,
    add_apply, smul_apply, smul_eq_mul]
  refine le_trans ((abs_add_le _ _).trans (add_le_add (b₂ v hv) ?_)) (le_max_right _ _)
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (c₂ v hv) hn

end MMPCheck.Projective
end
