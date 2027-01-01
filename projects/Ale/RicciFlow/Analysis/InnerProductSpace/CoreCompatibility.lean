/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.CoreRecovery

/-! # Exact compatibility of inner-product core reconstruction

The recovered inner-product structure preserves the original scalar module and
inner product as well as the normed additive group. Heterogeneous equality
records the dependent normed-group parameter without choosing new instances.
-/

noncomputable section
namespace InnerProductSpace
private theorem innerProduct_heq {E : Type*} {n₁ n₂ : NormedAddCommGroup E}
    (i₁ : @InnerProductSpace ℝ E _ n₁.toSeminormedAddCommGroup)
    (i₂ : @InnerProductSpace ℝ E _ n₂.toSeminormedAddCommGroup)
    (hn : n₁ = n₂) (hm : HEq i₁.toModule i₂.toModule) (hi : i₁.toInner = i₂.toInner) :
    HEq i₁ i₂ := by
  cases hn
  have hm' := eq_of_heq hm
  have eq_module (a b : @NormedSpace ℝ E _ n₁.toSeminormedAddCommGroup)
      (hm : a.toModule = b.toModule) : a = b := by
    cases a
    cases b
    cases hm
    rfl
  have hns := eq_module i₁.toNormedSpace i₂.toNormedSpace hm'
  cases i₁
  cases i₂
  cases hns
  cases hi
  rfl
/-- Reconstructing an inner-product structure from its own core gives the
original structure, with its dependent original normed-group parameter. -/
theorem ofCore_toCore_heq {E : Type*} [NormedAddCommGroup E] [i : InnerProductSpace ℝ E] :
    HEq (InnerProductSpace.ofCore (PreInnerProductSpace.toCore (𝕜 := ℝ) (E := E))) i :=
  innerProduct_heq _ _ toCore_toNormedAddCommGroup HEq.rfl rfl

end InnerProductSpace
