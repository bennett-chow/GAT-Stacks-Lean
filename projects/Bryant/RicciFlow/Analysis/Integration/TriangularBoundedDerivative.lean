/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.TriangularDerivative
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Triangular differentiation from actual bounded derivatives

Derivative integrability and the closed-interval Lipschitz property are
conclusions, derived from joint continuity and a uniform bound on actual
interior derivatives. No differentiability of the integration parameter is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace RicciFlow.Analysis.Integration
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuity at the endpoints and bounded actual interior derivatives imply
the same Lipschitz bound on the entire closed interval. -/
theorem lipschitzOnWith_Icc_of_hasDerivAt_bound {f f' : ℝ → F} {a b : ℝ} {C : ℝ≥0}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ C) : LipschitzOnWith C f (Icc a b) := by
  by_cases hab : a < b
  · have hl : LipschitzOnWith C f (Ioo a b) :=
      (convex_Ioo a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => hb t ht)
    have hcl : ContinuousOn f (closure (Ioo a b)) := by rwa [closure_Ioo hab.ne]
    simpa only [closure_Ioo hab.ne] using LipschitzOnWith.closure hcl hl
  · intro x hx y hy
    have he : x = y := by
      have h := not_lt.mp hab
      obtain ⟨_, _⟩ := hx
      obtain ⟨_, _⟩ := hy
      linarith
    simp only [he, edist_self, mul_zero, le_refl]

variable [CompleteSpace F]

/-- A bounded actual later-time derivative is genuinely integrable in the
earlier parameter. Its measurability is derived from joint continuity. -/
theorem integrableOn_triangular_derivative {H D : ℝ → ℝ → F} {a b t : ℝ} {C : ℝ}
    (hat : a < t) (htb : t < b)
    (hc : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hd : ∀ r ∈ Ioo a t, HasDerivAt (fun u => H u r) (D t r) t)
    (hb : ∀ r ∈ Ioo a t, ‖D t r‖ ≤ C) : IntegrableOn (D t) (Ioc a t) := by
  let R (r : ℝ) := max a (min b r)
  let G (r u : ℝ) := H (max (R r) (min b u)) (R r)
  have hab := hat.trans htb
  have hR (r : ℝ) : R r ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hGc : Continuous (Function.uncurry G) := by
    change Continuous (fun p : ℝ × ℝ => H (max (R p.1) (min b p.2)) (R p.1))
    apply hc.comp_continuous (show Continuous
      (fun p : ℝ × ℝ => (max (R p.1) (min b p.2), R p.1)) by dsimp only [R]; fun_prop)
    intro p
    exact ⟨(hR p.1).1, le_max_left _ _, max_le (hR p.1).2 (min_le_left _ _)⟩
  have hGder (r : ℝ) (hr : r ∈ Ioo a t) : deriv (G r) t = D t r := by
    have he : G r =ᶠ[𝓝 t] (fun u => H u r) := by
      filter_upwards [Ioo_mem_nhds hr.2 htb] with u hu
      have hrr : R r = r := by
        dsimp only [R]
        rw [min_eq_right (hr.2.trans htb).le, max_eq_right hr.1.le]
      simp only [G, hrr, min_eq_right hu.2.le, max_eq_right hu.1.le]
    exact ((hd r hr).congr_of_eventuallyEq he).deriv
  have hm : StronglyMeasurable (fun r => deriv (G r) t) :=
    (stronglyMeasurable_deriv_with_param hGc).comp_measurable
      (measurable_id.prodMk measurable_const)
  have he : (fun r => deriv (G r) t) =ᵐ[volume.restrict (Ioc a t)] D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne t)]
    with r hr hrt
    exact hGder r ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩
  have hmeas : AEStronglyMeasurable (D t) (volume.restrict (Ioc a t)) :=
    hm.aestronglyMeasurable.restrict.congr he
  apply (integrableOn_const (C := C) (s := Ioc a t) (by simp)).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne t)]
    with r hr hrt
  exact hb r ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩

/-- The actual triangular integral has its Leibniz derivative under a common
bound on actual interior derivatives. Integrability and domination are proved. -/
theorem triangular_integral_hasDerivAt_of_bound
    {H D : ℝ → ℝ → F} {a b t : ℝ} {C : ℝ≥0}
    (hat : a < t) (htb : t < b)
    (hc : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b})
    (hd : ∀ r ∈ Icc a b, ∀ u ∈ Ioo r b, HasDerivAt (fun v => H v r) (D u r) u)
    (hb : ∀ r ∈ Icc a b, ∀ u ∈ Ioo r b, ‖D u r‖ ≤ C) :
    HasDerivAt (fun u => ∫ r in a..u, H u r) (H t t + ∫ r in a..t, D t r) t := by
  apply DifferentialGeometry.Analysis.Integration.triangular_integral_hasDerivAt hat htb hc
  · intro r hr
    apply lipschitzOnWith_Icc_of_hasDerivAt_bound (f' := fun u => D u r)
    · exact hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun u hu => ⟨hr.1, hu.1, hu.2⟩)
    · exact hd r hr
    · exact hb r hr
  · exact integrableOn_triangular_derivative hat htb hc
      (fun r hr => hd r ⟨hr.1.le, (hr.2.trans htb).le⟩ t ⟨hr.2, htb⟩)
      (fun r hr => hb r ⟨hr.1.le, (hr.2.trans htb).le⟩ t ⟨hr.2, htb⟩)
  · intro r hr
    exact hd r ⟨hr.1.le, (hr.2.trans htb).le⟩ t ⟨hr.2, htb⟩

end RicciFlow.Analysis.Integration
