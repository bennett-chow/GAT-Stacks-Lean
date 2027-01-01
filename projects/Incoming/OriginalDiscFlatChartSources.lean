/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFlatChart
import OriginalDiscFlatTargetSources

/-! # Sharp local contact with the flat derivative -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

open scoped InnerProductSpace ComplexConjugate

/-- The same centered holomorphic map gives a lower support for
every direction and equality at the center. The weight is squared. -/
def nativeDiscFlatContactContract : Prop :=
  ∀ {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype β]
    (Z : E → β → ℂ) (z : E), (∃ i, Z z i ≠ 0) →
    (∀ᶠ x in 𝓝 z, ContDiffAt ℂ ∞ Z x) →
    let L := fun y => Real.log (∑ i, ‖Z y i‖ ^ 2)
    ∃ f : E → EuclideanSpace ℂ β, f z = 0 ∧
      (∀ᶠ x in 𝓝 z, ContDiffAt ℂ ∞ f x ∧
        (∀ w, nativeDiscLevi L x w =
          nativeDiscLevi (fun y => Real.log (1 + ‖f y‖ ^ 2)) x w) ∧
        ∀ w, 2 * ‖fderiv ℂ f x w‖ ^ 2 ≤ (1 + ‖f x‖ ^ 2) ^ 2 * nativeDiscLevi L x w) ∧
      ∀ w, nativeDiscLevi L z w = 2 * ‖fderiv ℂ f z w‖ ^ 2

private lemma centered_log_bound {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype β] (f : E → EuclideanSpace ℂ β) (x : E) (hf : ContDiffAt ℂ ∞ f x) (w : E) :
    let L := nativeDiscLevi (fun y => Real.log (1 + ‖f y‖ ^ 2)) x w
    2 * ‖fderiv ℂ f x w‖ ^ 2 ≤ (1 + ‖f x‖ ^ 2) ^ 2 * L ∧
      (f x = 0 → L = 2 * ‖fderiv ℂ f x w‖ ^ 2) := by
  intro L
  let G := fun y (i : Option β) => i.elim (1 : ℂ) (fun b => f y b)
  let S := fun y : Option β → ℂ => ∑ i, ‖y i‖ ^ 2
  have hg : ContDiffAt ℂ ∞ G x := by
    apply contDiffAt_pi.mpr
    rintro (_ | i)
    · exact contDiffAt_const
    · exact (contDiffAt_piLp 2).mp hf i
  have hsum (y) : S (G y) = 1 + ‖f y‖ ^ 2 := by
    simp only [S, G, Fintype.sum_option, Option.elim, norm_one, one_pow,
      EuclideanSpace.norm_sq_eq]
  have hs : 0 < S (G x) := by rw [hsum]; positivity
  have hl : ContDiffAt ℝ 2 (Real.log ∘ S) (G x) :=
    (native_disc_log_sum (fun i (y : Option β → ℂ) => y i) (G x)
      (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Option β => ℂ) i).contDiff
        |>.contDiffAt) ⟨none, one_ne_zero⟩).1
  let d := fderiv ℂ G x w
  have he : L = nativeDiscLevi (Real.log ∘ S) (G x) d := by
    have eq : (fun y => Real.log (1 + ‖f y‖ ^ 2)) = (Real.log ∘ S) ∘ G := by
      ext y
      simp only [Function.comp_apply, hsum]
    unfold L
    rw [eq]
    exact (native_disc_pullback G _ x (hg.of_le (by simp)) hl).2 w
  have hd (i) : d i = fderiv ℂ (fun y => G y i) x w :=
    DFunLike.congr_fun (fderiv_apply (hg.differentiableAt (by simp)) i).symm w
  have hn : d none = 0 := by
    rw [hd]
    change fderiv ℂ (fun _ : E => (1 : ℂ)) x w = 0
    simp
  have hb (i : β) : d (some i) = (fderiv ℂ f x w) i := by
    rw [hd]
    let P := PiLp.proj (𝕜 := ℂ) 2 (fun _ : β => ℂ) i
    exact DFunLike.congr_fun (P.hasFDerivAt.comp x
      (hf.differentiableAt (by simp)).hasFDerivAt).fderiv w
  have hds : S d = ‖fderiv ℂ f x w‖ ^ 2 := by
    simp only [S, Fintype.sum_option, hn, hb, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, EuclideanSpace.norm_sq_eq]
  obtain ⟨h₁, h₂⟩ := native_disc_normalized_levi (G x) d hs
  rw [he, ← hds, ← hsum]
  refine ⟨h₂ none rfl hn, fun hx => ?_⟩
  have h₃ : (∑ i, conj (G x i) * d i) = 0 := by
    simp [Fintype.sum_option, hn, G, hx]
  have h₄ : S (G x) = 1 := by simp [hsum, hx]
  change S (G x) ^ 2 * nativeDiscLevi (Real.log ∘ S) (G x) d =
    2 * (S (G x) * S d - ‖∑ i, conj (G x i) * d i‖ ^ 2) at h₁
  simpa only [h₃, h₄, one_pow, one_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] using h₁

/-- Append the constant coordinate one and retain its zero
derivative. The weighted comparison becomes equality at the center. -/
theorem native_disc_flat_contact : nativeDiscFlatContactContract := by
  intro E β _ _ _ Z z hn hs L
  let G : E → EuclideanSpace ℂ β := fun x => WithLp.toLp 2 (Z x)
  have hg : G z ≠ 0 := by
    obtain ⟨i, hi⟩ := hn
    intro h
    exact hi (congrArg (fun y : EuclideanSpace ℂ β => y i) h)
  have hd : ∀ᶠ x in 𝓝 z, ContDiffAt ℂ ∞ G x := by
    filter_upwards [hs] with x hx
    exact (contDiffAt_piLp 2).mpr (contDiffAt_pi.mp hx)
  have he : L = (fun y => Real.log (‖G y‖ ^ 2)) := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
  obtain ⟨f, hf, hc⟩ := native_disc_flat_chart G z hg hd
  rw [he]
  refine ⟨f, hf, ?_, fun w => (hc.self_of_nhds.2 w).trans
    ((centered_log_bound f z hc.self_of_nhds.1 w).2 hf)⟩
  filter_upwards [hc] with x hx
  refine ⟨hx.1, hx.2, fun w => ?_⟩
  rw [hx.2 w]
  exact (centered_log_bound f x hx.1 w).1

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_flat_contact))

end DifferentialGeometry.PDE.RicciFlow
end
