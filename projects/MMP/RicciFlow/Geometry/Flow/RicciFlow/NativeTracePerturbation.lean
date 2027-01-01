/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeFlatSchauder

/-! # Absorption of a small variation of the signed trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Hess" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- The negative trace in an ordered frame as an operator on Hessians. -/
def nativeFrozenTraceMap {m : ℕ} (e : Module.Basis (Fin m) ℝ E) : Hess →L[ℝ] ℝ :=
  -∑ i, (ContinuousLinearMap.apply ℝ ℝ (e i)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e i))

/-- Absorb a trace error on V with no smallness or regularity
of the coefficient outside V. The source is estimated globally. -/
def nativeTracePerturbationContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (A : ℝ), 1 ≤ A →
    (∀ (u : E → ℝ) (C : ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
      0 ≤ C → (∀ x, |u x| ≤ C) →
      let f := fun x => P (fderiv ℝ (fderiv ℝ u) x)
      (∀ x, |f x| ≤ C) → (∀ x y, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) →
      nativeHessianBound univ (A * C) u) →
    ∀ (V : Set E) (Q : E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (δ : ℝ),
      0 ≤ δ → 4 * A * δ ≤ 1 →
      (∀ x ∈ V, ‖P - Q x‖ ≤ δ) →
      (∀ x ∈ V, ∀ y ∈ V, ‖Q x - Q y‖ ≤ δ * Real.sqrt ‖x - y‖) →
      ∀ (u : E → ℝ) (C : ℝ), ContDiff ℝ ∞ u → HasCompactSupport u →
        tsupport u ⊆ V → 0 ≤ C → (∀ x, |u x| ≤ C) →
        let f := fun x => Q x (fderiv ℝ (fderiv ℝ u) x)
        (∀ x, |f x| ≤ C) → (∀ x y, |f x - f y| ≤ C * Real.sqrt ‖x - y‖) →
        nativeHessianBound univ (2 * A * C) u

private theorem hessian_size_exists (u : E → ℝ) (hu : ContDiff ℝ ∞ u)
    (hk : HasCompactSupport u) :
    ∃ M : ℝ, 0 ≤ M ∧ nativeHessianBound univ M u := by
  let H := fderiv ℝ (fderiv ℝ u)
  have hd : ContDiff ℝ ∞ H :=
    (hu.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have hc : HasCompactSupport H := (hk.fderiv ℝ).fderiv ℝ
  obtain ⟨C, hC⟩ := hd.continuous.bounded_above_of_compact_support hc
  obtain ⟨B, hB⟩ := (hd.fderiv_right (m := ∞) (by simp)).continuous.bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hl : LipschitzWith B.toNNReal H :=
    lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp ((hB x).trans (Real.le_coe_toNNReal B)))
  obtain ⟨M, hm, h₀, h₁, h₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_ge_atTop C).and ((eventually_ge_atTop (C + C)).and
      (eventually_ge_atTop (B.toNNReal : ℝ))))).exists
  refine ⟨M, hm, fun x _ => (hC x).trans h₀, ?_⟩
  intro x _ y _
  rcases le_total ‖x - y‖ 1 with h | h
  · have hx := hl.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hx
    exact hx.trans (mul_le_mul h₂ (Real.le_sqrt_self_iff.mpr h) (norm_nonneg _) hm)
  · have hs : 1 ≤ Real.sqrt ‖x - y‖ := by simpa using Real.sqrt_le_sqrt h
    exact (norm_sub_le (H x) (H y)).trans ((add_le_add (hC x) (hC y)).trans
      (h₁.trans (le_mul_of_one_le_right hm hs)))

private theorem least_hessian_size (u : E → ℝ) (hu : ContDiff ℝ ∞ u)
    (hk : HasCompactSupport u) :
    ∃ M : ℝ, 0 ≤ M ∧ nativeHessianBound univ M u ∧
      ∀ D : ℝ, 0 ≤ D → nativeHessianBound univ D u → M ≤ D := by
  let s := {M : ℝ | 0 ≤ M ∧ nativeHessianBound univ M u}
  have hs : IsClosed s := by
    simp only [s, nativeHessianBound, ofPred_and, ofPred_forall]
    refine (isClosed_le continuous_const continuous_id).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const continuous_id
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_id.mul continuous_const)
  have hn : s.Nonempty := hessian_size_exists u hu hk
  have hlo : BddBelow s := ⟨0, fun _ h => h.1⟩
  have hm := hs.isLeast_csInf hn hlo
  exact ⟨sInf s, hm.1.1, hm.1.2, fun _ h h' => hm.2 ⟨h, h'⟩⟩

private theorem defect_bound (P : Hess →L[ℝ] ℝ) (Q : E → Hess →L[ℝ] ℝ)
    (V : Set E) (δ M : ℝ) (hd : 0 ≤ δ) (hm : 0 ≤ M)
    (hp : ∀ x ∈ V, ‖P - Q x‖ ≤ δ)
    (hq : ∀ x ∈ V, ∀ y ∈ V, ‖Q x - Q y‖ ≤ δ * Real.sqrt ‖x - y‖)
    (H : E → Hess) (hz : ∀ x ∉ V, H x = 0)
    (hM : ∀ x, ‖H x‖ ≤ M)
    (hH : ∀ x y, ‖H x - H y‖ ≤ M * Real.sqrt ‖x - y‖) :
    let d := fun x => (P - Q x) (H x)
    (∀ x, |d x| ≤ 2 * δ * M) ∧
      ∀ x y, |d x - d y| ≤ 2 * δ * M * Real.sqrt ‖x - y‖ := by
  intro d
  constructor
  · intro x
    by_cases hx : x ∈ V
    · have h : |d x| ≤ δ * M :=
        (P - Q x).le_of_opNorm_le_of_le (hp x hx) (hM x)
      exact h.trans (by nlinarith)
    · simp only [d, hz x hx, map_zero, abs_zero]
      positivity
  have hleft (x : E) (hx : x ∈ V) (y : E) :
      |d x - d y| ≤ 2 * δ * M * Real.sqrt ‖x - y‖ := by
    have he : d x - d y = (P - Q x) (H x - H y) + (Q y - Q x) (H y) := by
      simp only [d, sub_apply, map_sub]
      ring
    have h₁ : |(P - Q x) (H x - H y)| ≤ δ * (M * Real.sqrt ‖x - y‖) :=
      (P - Q x).le_of_opNorm_le_of_le (hp x hx) (hH x y)
    have h₂ : |(Q y - Q x) (H y)| ≤ δ * Real.sqrt ‖x - y‖ * M := by
      by_cases hy : y ∈ V
      · have h := hq y hy x hx
        rw [norm_sub_rev y x] at h
        exact (Q y - Q x).le_of_opNorm_le_of_le h (hM y)
      · rw [hz y hy, map_zero, abs_zero]
        positivity
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  intro x y
  by_cases hx : x ∈ V
  · exact hleft x hx y
  by_cases hy : y ∈ V
  · rw [abs_sub_comm, norm_sub_rev x y]
    exact hleft y hy x
  simp only [d, hz x hx, hz y hy, map_zero, sub_self, abs_zero]
  positivity

/-- Apply the constant estimate at the least joint Hessian
bound. The perturbation costs at most half that same bound. -/
theorem native_trace_perturbation : nativeTracePerturbationContract := by
  intro E _ _ P A ha h V Q δ hd hsmall hp hq u C hu hk hs hc hb f hf hh
  obtain ⟨M, hm, hM, hmin⟩ := least_hessian_size u hu hk
  let H := fderiv ℝ (fderiv ℝ u)
  let d := fun x => (P - Q x) (H x)
  have hz (x : E) (hx : x ∉ V) : H x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h' => hx (hs (tsupport_fderiv_subset ℝ h'))
  obtain ⟨h₀, h₁⟩ := defect_bound P Q V δ M hd hm hp hq H hz
    (fun x => hM.1 x (mem_univ _)) (fun x y => hM.2 x (mem_univ _) y (mem_univ _))
  have he (x : E) : P (H x) = f x + d x := by
    change P (H x) = Q x (H x) + (P - Q x) (H x)
    rw [sub_apply, add_sub_cancel]
  have ha₀ := zero_le_one.trans ha
  have hC : C ≤ C + 2 * δ * M := le_add_of_nonneg_right (by positivity)
  have hnew : nativeHessianBound univ (A * (C + 2 * δ * M)) u := by
    refine h u _ hu hk (hc.trans hC) (fun x => (hb x).trans hC) ?_ ?_
    · intro x
      change |P (H x)| ≤ _
      rw [he x]
      exact (abs_add_le _ _).trans (add_le_add (hf x) (h₀ x))
    intro x y
    change |P (H x) - P (H y)| ≤ _
    rw [he x, he y, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hh x y) (h₁ x y))
  have hi := hmin _ (mul_nonneg ha₀ (hc.trans hC)) hnew
  have hle : M ≤ 2 * A * C := by
    linarith only [hi, mul_le_mul_of_nonneg_right hsmall hm]
  exact ⟨fun x hx => (hM.1 x hx).trans hle, fun x hx y hy =>
    (hM.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩

end DifferentialGeometry.PDE.RicciFlow
end
