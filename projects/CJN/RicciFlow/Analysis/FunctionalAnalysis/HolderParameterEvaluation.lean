/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Schauder.Holder.Operator
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Joint evaluation of smooth Holder-valued curves

A smooth curve with values in a finite-order Holder space has jointly differentiable
evaluation in its parameter and spatial variable, up to the available spatial order.
The proof differentiates the actual bounded jet operators.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
namespace DifferentialGeometry.Analysis.Schauder
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem holder_jet_parameter (K n j : ℕ) (α : NNReal)
    (hn : j + n ≤ K) {T : Set ℝ} (hT : IsOpen T)
    (p : ℝ → ContDiffHolderSpace («V» := V) (F := F) K α)
    (hp : ContDiffOn ℝ ∞ p T) :
    ContDiffOn ℝ n (fun q : ℝ × V =>
      contDiffHolderSpaceJet K α j (by omega) (p q.1) q.2) (T ×ˢ univ) := by
  let Q : Set (ℝ × V) := T ×ˢ univ
  have hQ : IsOpen Q := hT.prod isOpen_univ
  induction n generalizing j p with
  | zero =>
    apply contDiffOn_zero.mpr
    exact ((contDiffHolderSpaceJet K α j (by omega)).continuous.comp_continuousOn
      (hp.continuousOn.comp continuousOn_fst (fun _ h => h.1))).eval continuousOn_snd
  | succ n ih =>
    let J := contDiffHolderSpaceJet («V» := V) (F := F) K α j (by omega)
    let Jnext := contDiffHolderSpaceJet («V» := V) (F := F) K α (j + 1) (by omega)
    let C : (V [×(j + 1)]→L[ℝ] F) ≃L[ℝ] (V →L[ℝ] (V [×j]→L[ℝ] F)) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) F).toContinuousLinearEquiv
    let f : ℝ → V → (V [×j]→L[ℝ] F) := fun t x => J (p t) x
    let f₁ : ℝ → V → ℝ →L[ℝ] (V [×j]→L[ℝ] F) := fun t x =>
      ContinuousLinearMap.toSpanSingleton ℝ (J (deriv p t) x)
    let f₂ : ℝ → V → V →L[ℝ] (V [×j]→L[ℝ] F) := fun t x => C (Jnext (p t) x)
    have hSpan : ContDiff ℝ n
        (fun z : V [×j]→L[ℝ] F => ContinuousLinearMap.toSpanSingleton ℝ z) := by
      apply IsBoundedLinearMap.contDiff
      exact ⟨⟨fun _ _ => by ext; simp [smul_add], fun _ _ => by ext; simp [smul_smul, mul_comm]⟩,
        ⟨1, by norm_num, fun z => by simp⟩⟩
    have hC : ContDiff ℝ n (fun z : V [×(j + 1)]→L[ℝ] F => C z) := by
      apply IsBoundedLinearMap.contDiff
      exact ⟨⟨fun x y => C.map_add x y, fun c x => C.map_smul c x⟩,
        ⟨1, by norm_num, fun z => by
          change ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) F z‖ ≤ 1 * ‖z‖
          rw [LinearIsometryEquiv.norm_map, one_mul]⟩⟩
    have h₁ : ContDiffOn ℝ n (fun q : ℝ × V => f₁ q.1 q.2) Q := by
      have hh := ih j (by omega) (deriv p) (hp.deriv_of_isOpen hT (by simp))
      exact hSpan.comp_contDiffOn hh
    have h₂ : ContDiffOn ℝ n (fun q : ℝ × V => f₂ q.1 q.2) Q :=
      hC.comp_contDiffOn (ih (j + 1) (by omega) p hp)
    have hd (q : ℝ × V) (hq : q ∈ Q) :
        HasFDerivAt (fun q : ℝ × V => f q.1 q.2) ((f₁ q.1 q.2).coprod (f₂ q.1 q.2)) q := by
      apply HasStrictFDerivAt.hasFDerivAt
      apply hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q) (f := f) (f₁ := f₁) (f₂ := f₂)
      · filter_upwards [hQ.mem_nhds hq] with z hz
        have hp' := (hp.contDiffAt (hT.mem_nhds hz.1)).differentiableAt (by simp)
        exact (((BoundedContinuousFunction.evalCLM ℝ z.2).comp J).hasFDerivAt.comp_hasDerivAt
          z.1 hp'.hasDerivAt).hasFDerivAt
      · filter_upwards [hQ.mem_nhds hq] with z hz
        have hreg := (p z.1).property.1.1 z.2 (mem_univ z.2)
        have hd := (hreg.differentiableAt_iteratedFDeriv
          (show (j : ℕ∞ω) < K by exact_mod_cast (show j < K by omega))).hasFDerivAt
        exact hd
      · exact h₁.continuousOn.continuousAt (hQ.mem_nhds hq)
      · exact h₂.continuousOn.continuousAt (hQ.mem_nhds hq)
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hQ).mpr
    refine ⟨fun q hq => (hd q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hh := (h₁.clm_comp (contDiffOn_const : ContDiffOn ℝ n
      (fun _ : ℝ × V => ContinuousLinearMap.fst ℝ ℝ V) Q)).add
      (h₂.clm_comp (contDiffOn_const : ContDiffOn ℝ n
        (fun _ : ℝ × V => ContinuousLinearMap.snd ℝ ℝ V) Q))
    apply hh.congr
    intro q hq
    exact (hd q hq).fderiv

theorem contDiff_holder_parameter (K : ℕ) (α : NNReal)
    {T : Set ℝ} (hT : IsOpen T)
    (p : ℝ → ContDiffHolderSpace («V» := V) (F := F) K α)
    (hp : ContDiffOn ℝ ∞ p T) :
    ContDiffOn ℝ K (fun q : ℝ × V => p q.1 q.2) (T ×ˢ univ) := by
  have h := holder_jet_parameter K K 0 α (by omega) hT p hp
  have h' := (continuousMultilinearCurryFin0 ℝ V F).contDiff.comp_contDiffOn h
  simpa only [contDiffHolderSpaceJet_apply, continuousMultilinearCurryFin0_apply,
    iteratedFDeriv_zero_apply, Function.comp_def] using h'
end DifferentialGeometry.Analysis.Schauder
