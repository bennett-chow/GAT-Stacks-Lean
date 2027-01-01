/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeTracePerturbation

/-! # Signed traces in independently chosen metric frames -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Two-sided metric bounds control the frame change, and
trace variation costs only the metric difference. -/
def nativeTraceVariationContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
    let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    ∀ R : ℝ, 1 ≤ R → ∃ B : ℝ, 1 ≤ B ∧
      ∀ (g : E →L[ℝ] E →L[ℝ] ℝ) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
        Matrix.of (fun i j => g (e i) (e j)) = 1 →
        (∀ v, ‖v‖ ^ 2 ≤ R * g v v ∧ g v v ≤ R * ‖v‖ ^ 2) →
        (∃ L : E ≃L[ℝ] E, (stdOrthonormalBasis ℝ E).toBasis.map L.toLinearEquiv = e ∧
          ‖(L : E →L[ℝ] E)‖ ≤ R ∧ ‖(L.symm : E →L[ℝ] E)‖ ≤ R) ∧
        ‖nativeFrozenTraceMap e‖ ≤ B ∧
        ∀ (h : E →L[ℝ] E →L[ℝ] ℝ) (d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
          Matrix.of (fun i j => h (d i) (d j)) = 1 →
          (∀ v, ‖v‖ ^ 2 ≤ R * h v v ∧ h v v ≤ R * ‖v‖ ^ 2) →
          (∀ u v, h u v = h v u) →
          ‖nativeFrozenTraceMap e - nativeFrozenTraceMap d‖ ≤ B * ‖g - h‖

open private normalized_square from RicciFlow.Geometry.Flow.RicciFlow.NativeCoerciveTrace
open private direction_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeUniformContact
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local notation "ι" => Fin (Module.finrank ℝ E)
local notation "Frame" => Module.Basis ι ℝ E
local notation "Hess" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem linear_frame (R : ℝ) (hr : 1 ≤ R) (g : Hess) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1)
    (hg : ∀ v, ‖v‖ ^ 2 ≤ R * g v v ∧ g v v ≤ R * ‖v‖ ^ 2) :
    let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    ∃ L : E ≃L[ℝ] E, (stdOrthonormalBasis ℝ E).toBasis.map L.toLinearEquiv = e ∧
      ‖(L : E →L[ℝ] E)‖ ≤ R ∧ ‖(L.symm : E →L[ℝ] E)‖ ≤ R := by
  intro inst
  let b := stdOrthonormalBasis ℝ E
  let L := (b.toBasis.equiv e (Equiv.refl _)).toContinuousLinearEquiv
  have hb (i : ι) : L (b i) = e i := Module.Basis.equiv_apply _ _ _ _
  have hgram (i j : ι) : g (e i) (e j) = if i = j then 1 else 0 := by
    simpa only [Matrix.of_apply, Matrix.one_apply] using
      congrArg (fun m : Matrix ι ι ℝ => m i j) he
  have hnorm (v : E) : g (L v) (L v) = ‖v‖ ^ 2 := by
    rw [← normalized_square g e he, ← b.sum_sq_inner_right v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun w => g (e i) (L w)) (b.sum_repr' v)
    simp [map_sum, hb, hgram] at h
    exact congrArg (fun t : ℝ => t ^ 2) h.symm
  have hr₀ := zero_le_one.trans hr
  have bound (v w : E) (h : ‖v‖ ^ 2 ≤ R * ‖w‖ ^ 2) : ‖v‖ ≤ R * ‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  refine ⟨L, DFunLike.ext _ _ hb, ContinuousLinearMap.opNorm_le_bound _ hr₀ ?_,
    ContinuousLinearMap.opNorm_le_bound _ hr₀ ?_⟩
  · intro v
    exact bound (L v) v ((hg (L v)).1.trans_eq (by rw [hnorm]))
  intro v
  apply bound (L.symm v) v
  rw [← hnorm, L.apply_symm_apply]
  exact (hg v).2

omit [FiniteDimensional ℂ E] in
private theorem trace_difference (g h H : Hess) (e d : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1)
    (hd : Matrix.of (fun i j => h (d i) (d j)) = 1)
    (hs : ∀ u v, h u v = h v u) :
    (nativeFrozenTraceMap e - nativeFrozenTraceMap d) H =
      ∑ i, ∑ j, (g - h) (e i) (d j) * H (e i) (d j) := by
  have h₁ (i : ι) : H (e i) (e i) =
      ∑ j, h (e i) (d j) * H (e i) (d j) := by
    have t := congrArg (H (e i)) (native_frame_resolve h d hd (e i))
    simpa only [map_sum, map_smul, smul_eq_mul, hs (e i)] using t.symm
  have h₂ (j : ι) : H (d j) (d j) =
      ∑ i, g (e i) (d j) * H (e i) (d j) := by
    have t := congrArg (H.flip (d j)) (native_frame_resolve g e he (d j))
    simpa only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply] using t.symm
  have tr (b : Frame) : nativeFrozenTraceMap b H = -∑ i, H (b i) (b i) := by
    simp [nativeFrozenTraceMap]
  rw [sub_apply, tr, tr, neg_sub_neg]
  simp_rw [h₁, h₂, sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

omit [FiniteDimensional ℂ E] in
private theorem frame_norm (R : ℝ) (hr : 1 ≤ R) (g : Hess) (e : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1)
    (hg : ∀ v, ‖v‖ ^ 2 ≤ R * g v v ∧ g v v ≤ R * ‖v‖ ^ 2) (i : ι) :
    ‖e i‖ ≤ R := by
  apply direction_bound R hr g hg
  simpa using congrArg (fun m : Matrix ι ι ℝ => m i i) he

/-- Comparing the two traces by resolving each basis in the
other avoids all derivatives of a choice of frames. -/
theorem native_trace_variation : nativeTraceVariationContract := by
  intro E _ _ _ inst R hr
  let m := Fin (Module.finrank ℝ E)
  obtain ⟨B, hb, h₁, h₂⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop (∑ _ : m, R * R)).and
      (eventually_ge_atTop (∑ _ : m, ∑ _ : m, R * R * (R * R))))).exists
  refine ⟨B, hb, ?_⟩
  intro g e he hg
  have hB := zero_le_one.trans hb
  have he' := frame_norm R hr g e he hg
  refine ⟨linear_frame R hr g e he hg, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hB fun H => ?_
    have t : nativeFrozenTraceMap e H = -∑ i, H (e i) (e i) := by
      simp [nativeFrozenTraceMap]
    rw [t, norm_neg]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg H)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (H.le_of_opNorm₂_le_of_le le_rfl (he' i) (he' i)).trans_eq (by ring)
  intro h d hd hh hs
  have hd' := frame_norm R hr h d hd hh
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H => ?_
  rw [trace_difference g h H e d he hd hs]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg (g - h))) (norm_nonneg H)))
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  refine (mul_le_mul ((g - h).le_of_opNorm₂_le_of_le le_rfl (he' i) (hd' j))
    (H.le_of_opNorm₂_le_of_le le_rfl (he' i) (hd' j)) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (zero_le_one.trans hr))
      (zero_le_one.trans hr))).trans_eq ?_
  ring

end DifferentialGeometry.PDE.RicciFlow
end
