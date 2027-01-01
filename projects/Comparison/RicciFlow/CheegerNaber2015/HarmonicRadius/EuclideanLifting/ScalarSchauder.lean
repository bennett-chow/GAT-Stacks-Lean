/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.VaryingSchauder
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.SourceBounds
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity

/-! # Uniform interior bounds on the Hessians of a family with varying smooth elliptic equations -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis Analysis.Schauder Analysis.Parabolic.Euclidean

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "BC" => BoundedContinuousFunction E ℝ

theorem exists_uniform_hessian_of_varying_elliptic_equations {T : Type*}
    (c : E) {R₀ : ℝ} (hR₀ : 0 < R₀) (a : T → Fin n → Fin n → BC)
    {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L) (hA : ∀ s, Matrix.PosDef (fun i j => a s i j c))
    (ha : ∀ s, HasEllipticityBounds (fun i j => a s i j c) l L) {Λ B : ℝ≥0}
    (hLip : ∀ s i j, LipschitzOnWith Λ (a s i j) (ball c R₀))
    (hbound : ∀ s i j x, x ∈ ball c R₀ → |a s i j x| ≤ B)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {u f : T → E → ℝ}
    (hs : ∀ s, ContDiff ℝ ∞ (u s)) (hc : ∀ s, HasCompactSupport (u s))
    (huU : UniformHolderBound α u) (hDu : UniformHolderBound α (fun s => fderiv ℝ (u s)))
    (hf : UniformHolderBound α f) (heq : ∀ s x, x ∈ ball c R₀ →
      (∑ i, ∑ j, a s i j x * fderiv ℝ (fun y => fderiv ℝ (u s) y (b j)) x (b i)) = f s x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R₀ ∧ ∃ C : ℝ≥0, ∀ s,
      (∀ x ∈ closedBall c ρ, ‖fderiv ℝ (fderiv ℝ (u s)) x‖ ≤ C) ∧
        HolderOnWith C α (fderiv ℝ (fderiv ℝ (u s))) (closedBall c ρ) := by
  obtain ⟨t, ht, ht'⟩ := exists_uniform_coefficient_allowance (n := n) hα' hl hL
  obtain ⟨R, hR, hRR, hfreeze⟩ := exists_uniform_lipschitz_freeze_ball (n := n) c hR₀ Λ hα' ht
  let r := R / 2
  let ρ := R / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρr : ρ < r := by dsimp [ρ, r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr := hρ.le.trans hρr.le
  obtain ⟨Mf, Kf, hfB, hfH⟩ := hf
  obtain ⟨Mu, Ku, huB, huH⟩ := huU
  obtain ⟨Md, Kd, hdB, hdH⟩ := hDu
  obtain ⟨C, hC⟩ := exists_uniform_ballSchauder_bound c hr hrR hl hL hα'
    (fun _ _ => B) (fun _ _ => t) (fun _ _ => t) Kf Kd
    (ballCutoffFDeriv2HolderConst c hr hrR) Ku Mf Mu Md
  refine ⟨ρ, hρ, hρr.trans (hrR.trans hRR), C, fun s => ?_⟩
  let U := BoundedContinuousFunction.ofNormedAddCommGroup (u s) (hs s).continuous Mu (huB s)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup (f s) ((hfH s).continuous hα) Mf (hfB s)
  have hDs : ContDiff ℝ ∞ (fderiv ℝ (u s)) := (hs s).fderiv_right (by simp)
  let D := BoundedContinuousFunction.ofNormedAddCommGroup (fderiv ℝ (u s)) hDs.continuous Md (hdB s)
  let H := fderiv ℝ (fderiv ℝ (u s))
  have hHs : ContDiff ℝ ∞ H := hDs.fderiv_right (by simp)
  obtain ⟨Mh, Kh, hMb, hHb⟩ := exists_norm_bound_and_holderWith_of_contDiff_hasCompactSupport
    (hHs.of_le (by simp)) (((hc s).fderiv ℝ).fderiv ℝ) hα'.le
  let D₂ := BoundedContinuousFunction.ofNormedAddCommGroup H hHs.continuous Mh hMb
  have heq' x (hx : x ∈ ball c R) : variableMatrixLap (a s) D₂ x = F x := by
    rw [variableMatrixLap_apply]
    apply Eq.trans _ (heq s x (ball_subset_ball hRR.le hx))
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    let l := ContinuousLinearMap.apply ℝ ℝ (b j)
    have hh := l.hasFDerivAt.comp x ((hDs.differentiable (by simp) x).hasFDerivAt)
    change a s i j x * H x (b i) (b j) = _
    congr 1
    exact (congrArg (fun p : E →L[ℝ] ℝ => p (b i)) hh.fderiv).symm
  have hest := variable_coefficient_ball_interior_schauder_estimate_of_coefficient_oscillation
    hρ.le hρr hrR hα hα' (a s) (hA s) F U D D₂
    (fun x => ((hs s).differentiable (by simp) x).hasFDerivAt)
    (fun x => (hDs.differentiable (by simp) x).hasFDerivAt) heq'
    (fun _ _ => B) (fun _ _ => t) (fun _ _ => t)
    (fun i j => HolderWith.restrict_iff.mpr (hfreeze _ (hLip s i j)).1)
    (fun i j x hx => by simpa only [← dist_eq_norm] using (hfreeze _ (hLip s i j)).2 x hx)
    (fun i j x hx => hbound s i j x (ball_subset_ball hRR.le hx)) (hfH s) (hdH s) (huH s) hHb hMb
    ((ht' _ (hA s) (ha s)).trans_lt (by norm_num))
  have hbound' := hC (a s) (hA s) (ha s) (ht' _ (hA s) (ha s)) F U D
    ((BoundedContinuousFunction.norm_le Mf.coe_nonneg).mpr (hfB s))
    ((BoundedContinuousFunction.norm_le Mu.coe_nonneg).mpr (huB s))
    ((BoundedContinuousFunction.norm_le Md.coe_nonneg).mpr (hdB s))
  have hraw := holderWith_restrict_of_eHolderSeminormOn_le
    ((holderSeminorm_le_eContDiffHolderGaugeOn 2 α (closedBall c ρ) (u s)).trans
      (hest.trans (ENNReal.coe_le_coe.mpr hbound')))
  constructor
  · intro x hx
    have hv := spatialJet_norm_le (hest.trans (ENNReal.coe_le_coe.mpr hbound')) le_rfl hx
    change ‖iteratedFDeriv ℝ 2 (u s) x‖ ≤ (C : ℝ) at hv
    simpa only [← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv, LinearIsometryEquiv.norm_map]
      using hv
  intro x hx y hy
  have hxy := hraw (⟨x, hx⟩ : closedBall c ρ) ⟨y, hy⟩
  simpa only [domRestrict_apply, Subtype.edist_eq, ← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
    LinearIsometryEquiv.edist_map] using hxy

end DifferentialGeometry.HarmonicRadius
