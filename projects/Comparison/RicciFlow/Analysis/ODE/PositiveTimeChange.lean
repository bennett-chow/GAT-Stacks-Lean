/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Primitive
import DifferentialGeometry.Analysis.ODE.Regularity.FirstOrderSmoothness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Actual positive time changes

The primitive and its local inverse are constructed from the coefficient.
The original equation can then be reparameterized by the actual inverse.
-/
noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace ODETimeChange

/-- Actual local positive forcing constructs an inverse chart for its anchored
integral, with the precise restricted domain and genuine inverse derivatives. -/
theorem exists_positive_primitive_chart {I : Set ℝ} (hI : IsOpen I) (hIc : OrdConnected I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {α : ℝ → ℝ} (hα : ContDiffOn ℝ ∞ α I)
    (hpos : ∀ s ∈ I, 0 < α s) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (∀ s, e s = ∫ u in s₀..s, α u) ∧ s₀ ∈ e.source ∧ e.source ⊆ I ∧
      e s₀ = 0 ∧ (0 : ℝ) ∈ e.target ∧
      (∀ s ∈ e.source, HasDerivAt e (α s) s ∧ ContDiffAt ℝ ∞ e s) ∧
      ∀ t ∈ e.target,
        HasDerivAt e.symm (α (e.symm t))⁻¹ t ∧ ContDiffAt ℝ ∞ e.symm t := by
  let σ : ℝ → ℝ := fun s => ∫ u in s₀..s, α u
  have hd (s : ℝ) (hs : s ∈ I) : HasDerivAt σ (α s) s :=
    intervalIntegral.hasDerivAt_primitive_of_continuousOn hI hIc hs₀ hs hα.continuousOn
  have hc : ContDiffOn ℝ ∞ σ I :=
    DifferentialGeometry.Analysis.ODE.contDiffOn_infty_of_hasDerivAt (v := fun t _ => α t)
      hI (fun t ht => (hα.contDiffAt (hI.mem_nhds ht)).comp (t, σ t) contDiffAt_fst) hd
  have hc₀ := hc.contDiffAt (hI.mem_nhds hs₀)
  have hf₀ := (hd s₀ hs₀).hasFDerivAt_equiv (ne_of_gt (hpos s₀ hs₀))
  let e₀ := hc₀.toOpenPartialHomeomorph σ hf₀ (by simp)
  let e := e₀.restr I
  have he : (e : ℝ → ℝ) = σ := rfl
  have hsrc : e.source = e₀.source ∩ I := e₀.restr_source' I hI
  have hm : s₀ ∈ e.source := by
    rw [hsrc]
    exact ⟨hc₀.mem_toOpenPartialHomeomorph_source hf₀ (by simp), hs₀⟩
  have hsub : e.source ⊆ I := by rw [hsrc]; exact inter_subset_right
  have hz : e s₀ = 0 := by simp [he, σ]
  refine ⟨e, (fun _ => rfl), hm, hsub, hz, ?_, ?_, ?_⟩
  · simpa only [hz] using e.map_source hm
  · intro s hs
    simpa only [he] using And.intro (hd s (hsub hs))
      (hc.contDiffAt (hI.mem_nhds (hsub hs)))
  · intro t ht
    have hm' := hsub (e.map_target ht)
    have hp := ne_of_gt (hpos (e.symm t) hm')
    have hde : HasDerivAt e (α (e.symm t)) (e.symm t) := by simpa only [he] using hd _ hm'
    have hce : ContDiffAt ℝ ∞ e (e.symm t) := by
      simpa only [he] using hc.contDiffAt (hI.mem_nhds hm')
    exact ⟨e.hasDerivAt_symm ht hp hde, e.contDiffAt_symm_deriv hp ht hde hce⟩

/-- The actual reciprocal inverse derivative cancels the actual positive time
factor in a Banach-free normed-space chain rule. -/
theorem hasDerivAt_reparameterized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph ℝ ℝ) {α : ℝ → ℝ} {u : ℝ → E} {F : E → E}
    {t : ℝ} (ht : t ∈ e.target) (hα : α (e.symm t) ≠ 0)
    (he : HasDerivAt e (α (e.symm t)) (e.symm t))
    (hu : HasDerivAt u (α (e.symm t) • F (u (e.symm t))) (e.symm t)) :
    HasDerivAt (fun t => u (e.symm t)) (F (u (e.symm t))) t := by
  have h := hu.scomp t (e.hasDerivAt_symm ht hα he)
  simpa only [Function.comp_def, smul_smul, inv_mul_cancel₀ hα, one_smul] using h

end ODETimeChange
