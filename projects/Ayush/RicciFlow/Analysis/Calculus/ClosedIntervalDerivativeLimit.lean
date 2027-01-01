/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit

/-! # Uniform derivative limits retain both closed interval endpoints -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform convergence of functions and their continuous actual within-time
derivatives identifies the limit derivative on the whole closed interval.
No extension beyond either endpoint is required. -/
theorem hasDerivWithinAt_Icc_of_uniform_limits
    {a b : ℝ} {f f' : ℕ → ℝ → F} {g g' : ℝ → F}
    (hf : ∀ n, ContinuousOn (f n) (Icc a b))
    (hf' : ∀ n, ContinuousOn (f' n) (Icc a b))
    (hderiv : ∀ n, ∀ t ∈ Icc a b, HasDerivWithinAt (f n) (f' n t) (Icc a b) t)
    (hconv : TendstoUniformlyOn f g atTop (Icc a b))
    (hconv' : TendstoUniformlyOn f' g' atTop (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt g (g' t) (Icc a b) t := by
  have hg : ContinuousOn g (Icc a b) := hconv.continuousOn (Eventually.of_forall hf).frequently
  have hg' : ContinuousOn g' (Icc a b) := hconv'.continuousOn (Eventually.of_forall hf').frequently
  apply
    DifferentialGeometry.Analysis.Calculus.SmoothExtension.hasDerivWithinAt_Icc_of_hasDerivAt_Ioo
      hg hg' _ ht
  intro x hx
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (hconv'.mono Ioo_subset_Icc_self)
  · exact Eventually.of_forall (fun n y hy =>
      (hderiv n y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
  · intro y hy
    exact hconv.tendsto_at (Ioo_subset_Icc_self hy)
  · exact hx

end RicciFlow.Analysis.Calculus
