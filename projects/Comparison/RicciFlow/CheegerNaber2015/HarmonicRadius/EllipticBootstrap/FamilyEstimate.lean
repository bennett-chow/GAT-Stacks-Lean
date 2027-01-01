/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.FreezeRadius
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.SourceBounds
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity

/-! # A smooth-family interior Hessian estimate with an explicitly local equation -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis Analysis.Schauder Analysis.Parabolic.Euclidean

variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "BC" => BoundedContinuousFunction E ℝ

theorem exists_uniform_holderOnWith_hessian_of_smooth_equation {T : Type*}
    (c : E) {R₀ : ℝ} (hR₀ : 0 < R₀) (a : Fin n → Fin n → BC)
    (hA : Matrix.PosDef (fun i j => a i j c))
    (hL : ∀ i j, ∃ L, LipschitzOnWith L (a i j) (ball c R₀))
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) {u f : T → E → ℝ}
    (hs : ∀ s, ContDiff ℝ ∞ (u s)) (hc : ∀ s, HasCompactSupport (u s))
    (huU : UniformHolderBound α u) (hDu : UniformHolderBound α (fun s => fderiv ℝ (u s)))
    (hf : UniformHolderBound α f) (heq : ∀ s x, x ∈ ball c R₀ →
      (∑ i, ∑ j, a i j x * fderiv ℝ (fun y => fderiv ℝ (u s) y (b j)) x (b i)) = f s x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R₀ ∧ ∃ C : ℝ≥0, ∀ s,
      HolderOnWith C α (fderiv ℝ (fderiv ℝ (u s))) (closedBall c ρ) := by
  choose L hL using hL
  let Λ := ∑ i, ∑ j, L i j
  have hΛ i j : L i j ≤ Λ := (Finset.single_le_sum (fun k _ => zero_le (a := L i k))
    (Finset.mem_univ j)).trans (Finset.single_le_sum (fun k _ => zero_le (a := ∑ l, L k l))
      (Finset.mem_univ i))
  obtain ⟨t, ht, ht'⟩ := exists_small_coefficient_allowance _ hA α
  obtain ⟨R, hR, hRR, hHt, hOt⟩ := exists_holder_coefficient_ball c hR₀
    (fun i j x => a i j x) (fun i j => (hL i j).weaken (hΛ i j)) hα' ht
  let r := R / 2
  let ρ := R / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρr : ρ < r := by dsimp [ρ, r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr := hρ.le.trans hρr.le
  obtain ⟨Mf, Kf, hfB, hfH⟩ := hf
  obtain ⟨Mu, Ku, huB, huH⟩ := huU
  obtain ⟨Md, Kd, hdB, hdH⟩ := hDu
  obtain ⟨C, hC⟩ := exists_uniform_variableBallInteriorSchauderConst c hr hrR a hA hα'
    (fun i j => ‖a i j‖₊) (fun _ _ => t) (fun _ _ => t) Kf Kd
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
  have heq' x (hx : x ∈ ball c R) : variableMatrixLap a D₂ x = F x := by
    rw [variableMatrixLap_apply]
    apply Eq.trans _ (heq s x (ball_subset_ball hRR.le hx))
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    let l := ContinuousLinearMap.apply ℝ ℝ (b j)
    have hh := l.hasFDerivAt.comp x ((hDs.differentiable (by simp) x).hasFDerivAt)
    change a i j x * H x (b i) (b j) = _
    congr 1
    exact (congrArg (fun p : E →L[ℝ] ℝ => p (b i)) hh.fderiv).symm
  have hest := variable_coefficient_ball_interior_schauder_estimate_of_coefficient_oscillation
    hρ.le hρr hrR hα hα' a hA F U D D₂
    (fun x => ((hs s).differentiable (by simp) x).hasFDerivAt)
    (fun x => (hDs.differentiable (by simp) x).hasFDerivAt) heq'
    (fun i j => ‖a i j‖₊) (fun _ _ => t) (fun _ _ => t)
    (fun i j => HolderWith.restrict_iff.mpr (hHt i j))
    (fun i j x hx => by simpa only [← dist_eq_norm] using hOt i j x hx)
    (fun i j x _ => (a i j).norm_coe_le_norm x) (hfH s) (hdH s) (huH s) hHb hMb ht'
  have hbound := hC F U D ((BoundedContinuousFunction.norm_le Mf.coe_nonneg).mpr (hfB s))
    ((BoundedContinuousFunction.norm_le Mu.coe_nonneg).mpr (huB s))
    ((BoundedContinuousFunction.norm_le Md.coe_nonneg).mpr (hdB s))
  have hraw := holderWith_restrict_of_eHolderSeminormOn_le
    ((holderSeminorm_le_eContDiffHolderGaugeOn 2 α (closedBall c ρ) (u s)).trans
      (hest.trans (ENNReal.coe_le_coe.mpr hbound)))
  intro x hx y hy
  have hxy := hraw (⟨x, hx⟩ : closedBall c ρ) ⟨y, hy⟩
  simpa only [domRestrict_apply, Subtype.edist_eq, ← hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv,
    LinearIsometryEquiv.edist_map] using hxy

end DifferentialGeometry.HarmonicRadius
