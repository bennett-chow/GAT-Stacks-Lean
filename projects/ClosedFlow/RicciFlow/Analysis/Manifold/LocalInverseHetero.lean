/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ParamLocalInverse

/-! # Local inverse on a manifold, with different source and target of `F`

`contDiffAt_of_comp_eq_of_injOn`: the form of `contDiffAt_of_comp_eq` (`ParamLocalInverse.lean`)
for `F : Y → X` and `g : Y → M` with `Y` a second normed space: if `f : X → M` is smooth at
`F y₀` with injective derivative there, `dim X = dim E`, `g` is smooth at `y₀`, `f` is injective
on a neighbourhood `T` of `F y₀`, and `F y ∈ T`, `f (F y) = g y` near `y₀`, then `F` is smooth
at `y₀`. No continuity of `F` is assumed. It is `contDiffAt_of_param_comp_eq` with parameter
space `Y`, applied to `(y, x) ↦ F y` and restricted to `x = 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold.ParamLocalInverse

variable {Y X E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **Local inverse on a manifold, `F : Y → X`** (generic). See the module docstring. -/
theorem contDiffAt_of_comp_eq_of_injOn
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E) {f : X → M} {g : Y → M} {F : Y → X}
    {y₀ : Y} {T : Set X} (hf : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ f (F y₀))
    (hg : ContMDiffAt 𝓘(ℝ, Y) 𝓘(ℝ, E) ∞ g y₀)
    (hd : Injective (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) f (F y₀))) (hT : T ∈ 𝓝 (F y₀))
    (hinj : InjOn f T) (hF : ∀ᶠ y in 𝓝 y₀, F y ∈ T ∧ f (F y) = g y) :
    ContDiffAt ℝ ∞ F y₀ := by
  have hf' : ContMDiffAt 𝓘(ℝ, Y × X) 𝓘(ℝ, E) ∞ (fun q : Y × X => f q.2) (y₀, F y₀) :=
    hf.comp (y₀, F y₀) contDiffAt_snd.contMDiffAt
  have hg' : ContMDiffAt 𝓘(ℝ, Y × X) 𝓘(ℝ, E) ∞ (fun q : Y × X => g q.1) (y₀, (0 : X)) :=
    hg.comp (y₀, (0 : X)) contDiffAt_fst.contMDiffAt
  have hmain : ContDiffAt ℝ ∞ (fun q : Y × X => F q.1) (y₀, (0 : X)) := by
    refine contDiffAt_of_param_comp_eq (P := Y) (f := fun q => f q.2) (g := fun q => g q.1)
      (F := fun q : Y × X => F q.1) (q₀ := (y₀, (0 : X)))
      (T := univ ×ˢ T) hdim hf' hg' hd (prod_mem_nhds univ_mem hT) ?_ ?_
    · intro p x y hx hy hxy
      exact hinj hx.2 hy.2 hxy
    · have hc : Tendsto (Prod.fst : Y × X → Y) (𝓝 (y₀, (0 : X))) (𝓝 y₀) :=
        continuous_fst.continuousAt
      filter_upwards [hc.eventually hF] with q hq
      exact ⟨⟨mem_univ _, hq.1⟩, hq.2⟩
  have hin : ContDiffAt ℝ ∞ (fun y : Y => (y, (0 : X))) y₀ :=
    contDiffAt_id.prodMk contDiffAt_const
  have h := ContDiffAt.comp (g := fun q : Y × X => F q.1) (f := fun y : Y => (y, (0 : X))) y₀
    hmain hin
  exact h

end RicciFlow.Analysis.Manifold.ParamLocalInverse
