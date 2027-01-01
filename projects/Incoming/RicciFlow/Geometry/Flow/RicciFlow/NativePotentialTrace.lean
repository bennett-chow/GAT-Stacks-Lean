/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffTrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeSecondJets

/-! # The signed equation of a centered Kähler potential -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Use the two real directions in a complex line to compute
the signed equation of u and control it independently of u. -/
def nativePotentialTraceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (R K : ℝ), 1 ≤ R → 1 ≤ K →
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ (U V : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
      nativeFrameCover U G → V ⊆ U → Convex ℝ V →
      (∀ z ∈ V, (∀ a, ‖a‖ ^ 2 ≤ R * G z a a ∧ G z a a ≤ R * ‖a‖ ^ 2) ∧
        ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
          |fderiv ℝ (fun q => G q a d) z v| ≤ R) →
      ∀ (Θ : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E → ℝ), nativeHalfBound V K Θ →
        (∀ z ∈ V, ∀ v, G z v v = Θ z v v +
          (fderiv ℝ (fderiv ℝ u) z v v +
            fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)) / 2) →
        ∃ f : E → ℝ, nativeHalfBound V B f ∧ ∀ z ∈ V,
          ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
          Matrix.of (fun i j => G z (d i) (d j)) = 1 →
            ∀ a : ℝ, nativeMetricTrace d z (fun y => u y - a) = f z

open private trace_rotation from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace
open private half_apply from RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffTrace

private theorem bounded_to_half {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {V : Set E} {B : ℝ} (hb : 0 ≤ B) (Q : E → F)
    (h : ∀ x ∈ V, ‖Q x‖ ≤ B)
    (hl : ∀ x ∈ V, ∀ y ∈ V, ‖Q x - Q y‖ ≤ B * ‖x - y‖) :
    nativeHalfBound V (2 * B) Q := by
  refine ⟨fun x hx => (h x hx).trans (by linarith), ?_⟩
  intro x hx y hy
  rcases le_total ‖x - y‖ 1 with ht | ht
  · have h₁ : ‖x - y‖ ≤ Real.sqrt ‖x - y‖ :=
      (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr (by nlinarith [norm_nonneg (x - y)])
    exact (hl x hx y hy).trans (mul_le_mul (by linarith) h₁ (norm_nonneg _) (by positivity))
  apply (norm_sub_le _ _).trans
  exact (add_le_add (h x hx) (h y hy)).trans (by
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr ht))

private theorem potential_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g θ : E →L[ℝ] E →L[ℝ] ℝ) {m : ℕ} (e : Module.Basis (Fin m) ℝ E)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1)
    (hs : ∀ a b, g a b = g b a) (hj : ∀ a b, g (Complex.I • a) (Complex.I • b) = g a b)
    (u : E → ℝ) (z : E) (a : ℝ)
    (h : ∀ v, g v v = θ v v + (fderiv ℝ (fderiv ℝ u) z v v +
      fderiv ℝ (fderiv ℝ u) z (Complex.I • v) (Complex.I • v)) / 2) :
    nativeMetricTrace e z (fun y => u y - a) = -((m : ℝ) + nativeFrozenTraceMap e θ) := by
  let H := fderiv ℝ (fderiv ℝ u) z
  have hh (i : Fin m) : (1 : ℝ) = θ (e i) (e i) + (H (e i) (e i) +
      H (Complex.I • e i) (Complex.I • e i)) / 2 := by
    have h₁ : g (e i) (e i) = 1 := by
      simpa using congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A i i) he
    exact h₁.symm.trans (h _)
  have hi := Finset.sum_congr (show (Finset.univ : Finset (Fin m)) = _ from rfl)
    (fun i _ => hh i)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    trace_rotation g e he hs hj H] at hi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hi
  have hu : fderiv ℝ (fun y => u y - a) = fderiv ℝ u := funext fun _ => fderiv_sub_const a
  unfold nativeMetricTrace
  rw [hu]
  have ht : nativeFrozenTraceMap e θ = -∑ i, θ (e i) (e i) := by simp [nativeFrozenTraceMap]
  rw [ht]
  unfold H at hi
  linarith only [hi]

/-- The negative trace equals minus the real dimension
minus the signed trace of the fixed background form. -/
theorem native_potential_trace : nativePotentialTraceContract := by
  intro E _ _ _ _ R K hr hk
  obtain ⟨B, hb, h⟩ := native_local_trace E R hr
  let m : ℝ := Module.finrank ℝ E
  let D := 2 * (2 * B) * K
  have hb' := zero_le_one.trans hb
  have hk' := zero_le_one.trans hk
  have hm : 0 ≤ m := by unfold m; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨1 + m + D, by linarith, ?_⟩
  intro U V G hg hf hs hv hG Θ u hΘ hu
  obtain ⟨_, d, _, hq⟩ := h U V G hg hf hs hv hG
  let Q := fun x => nativeFrozenTraceMap (d x)
  have hQ := bounded_to_half hb' Q hq.2.1 hq.2.2
  have ht : nativeHalfBound V D (fun x => Q x (Θ x)) :=
    half_apply (by positivity : 0 ≤ 2 * B) hk' hQ hΘ
  refine ⟨fun x => -(m + Q x (Θ x)), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [norm_neg]
    apply (norm_add_le _ _).trans
    rw [Real.norm_of_nonneg hm]
    exact (add_le_add le_rfl (ht.1 x hx)).trans (by linarith)
  · intro x hx y hy
    rw [neg_sub_neg, add_sub_add_left_eq_sub, norm_sub_rev]
    exact (ht.2 x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.sqrt_nonneg _))
  intro z hz e he a
  have he' : Q z = nativeFrozenTraceMap e := hq.1 z hz e he
  dsimp only
  rw [he']
  exact potential_diagonal (G z) (Θ z) e he (hg.1.2.2.1 z (hs hz))
    (hg.1.2.2.2.1 z (hs hz)) u z a (hu z hz)

end DifferentialGeometry.PDE.RicciFlow
end
