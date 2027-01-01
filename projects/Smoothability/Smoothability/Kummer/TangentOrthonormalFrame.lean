/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TangentHermitian
public import Smoothability.LinearAlgebra.HermitianGramSchmidt
public import Smoothability.Topology.ComplexBundleSection
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth Hermitian orthonormal frames of the original Kummer tangent bundle

The formulas use the original tangent trivializations and the actual Hermitian metric. Their
regularity and orthonormality hold on the original open chart domains, without changing topology.
-/

public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace Smoothability.Kummer

local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "IR" => 𝓘(ℝ, ℂ × ℂ)

/-- The explicit Gram–Schmidt frame in each original complex tangent chart. -/
@[expose] def surfaceTangentOrthonormalFrame (a : Surface) (i : Fin 2) (x : Surface) :
    TangentSpace IC x :=
  let e := trivializationAt (ℂ × ℂ) (TangentSpace IC) a
  let u := hermitianNormalize (surfaceTangentHermitianCore x)
    (e.symm x ((Module.Basis.finTwoProd ℂ) 0))
  let w := hermitianOrthogonalRemainder (surfaceTangentHermitianCore x) u
    (e.symm x ((Module.Basis.finTwoProd ℂ) 1))
  ![u, hermitianNormalize (surfaceTangentHermitianCore x) w] i

/-- On its original chart domain, the frame is exactly the constructed Hermitian basis. -/
theorem surfaceTangentOrthonormalFrame_eq_basis (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (i : Fin 2) :
    surfaceTangentOrthonormalFrame a i x =
      hermitianGramSchmidtBasis (surfaceTangentHermitianCore x)
        ((Module.Basis.finTwoProd ℂ).map
          ((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).linearEquivAt ℂ x hx).symm) i := by
  rw [hermitianGramSchmidtBasis_apply]
  simp only [surfaceTangentOrthonormalFrame, Module.Basis.map_apply,
    Trivialization.linearEquivAt_symm_apply,
    hermitianGramSchmidtFirst, hermitianGramSchmidtSecond, hermitianGramSchmidtRemainder]

/-- The Gram matrix is the identity for the original fibre metric throughout the chart domain. -/
theorem surfaceTangentOrthonormalFrame_inner (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) (i j : Fin 2) :
    (surfaceTangentHermitianCore x).inner
      (surfaceTangentOrthonormalFrame a i x) (surfaceTangentOrthonormalFrame a j x) =
        if i = j then 1 else 0 := by
  rw [surfaceTangentOrthonormalFrame_eq_basis a x hx,
    surfaceTangentOrthonormalFrame_eq_basis a x hx]
  exact hermitianGramSchmidtBasis_inner _ _ i j

/-- The frame vectors form a basis of the actual tangent fibre on the original domain. -/
theorem surfaceTangentOrthonormalFrame_linearIndependent (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    LinearIndependent ℂ (fun i => surfaceTangentOrthonormalFrame a i x) := by
  simp only [surfaceTangentOrthonormalFrame_eq_basis a x hx]
  exact (hermitianGramSchmidtBasis _ _).linearIndependent

/-- The orthonormal vectors span the whole original complex tangent fibre. -/
theorem surfaceTangentOrthonormalFrame_span (a x : Surface)
    (hx : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    Submodule.span ℂ (Set.range (fun i => surfaceTangentOrthonormalFrame a i x)) = ⊤ := by
  simp only [surfaceTangentOrthonormalFrame_eq_basis a x hx]
  exact (hermitianGramSchmidtBasis _ _).span_eq

private theorem chart_section_smooth (a : Surface) (i : Fin 2) :
    ContMDiffOn IR ((IR).prod IR) ∞
      (fun x => TotalSpace.mk' (ℂ × ℂ) x
        ((trivializationAt (ℂ × ℂ) (TangentSpace IC) a).symm x
          ((Module.Basis.finTwoProd ℂ) i)))
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
  rw [(trivializationAt (ℂ × ℂ) (TangentSpace IC) a).contMDiffOn_section_baseSet_iff]
  apply (contMDiffOn_const (c := (Module.Basis.finTwoProd ℂ) i)).congr
  intro x hx
  rw [Trivialization.apply_mk_symm _ hx]

private theorem normalize_section_smooth {s : Set Surface}
    (v : ∀ x : Surface, TangentSpace IC x)
    (hv : ContMDiffOn IR ((IR).prod IR) ∞ (fun x => TotalSpace.mk' (ℂ × ℂ) x (v x)) s)
    (hv0 : ∀ x ∈ s, v x ≠ 0) :
    ContMDiffOn IR ((IR).prod IR) ∞
      (fun x => TotalSpace.mk' (ℂ × ℂ) x
        (hermitianNormalize (surfaceTangentHermitianCore x) (v x))) s := by
  have hr := Complex.reCLM.contMDiff.comp_contMDiffOn
    (surfaceTangentHermitianCore_contMDiffOn_eval v v hv hv)
  have hn : ContMDiffOn IR 𝓘(ℝ) ∞
      (fun x => (Real.sqrt ((surfaceTangentHermitianCore x).inner (v x) (v x)).re)⁻¹) s := by
    intro x hx
    have hp := hermitianCore_self_pos (surfaceTangentHermitianCore x) (v x) (hv0 x hx)
    have hs := (Real.contDiffAt_sqrt (ne_of_gt hp)).contMDiffAt.comp_contMDiffWithinAt x (hr x hx)
    exact hs.inv₀ (ne_of_gt (Real.sqrt_pos.2 hp))
  have hc := contMDiffOn_complex_smul_section (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hn) hv
  apply hc.congr
  intro x _
  congr 1
  change ((Real.sqrt _ : ℂ)⁻¹) • v x = ((Real.sqrt _)⁻¹ : ℝ) • v x
  change (↑(Real.sqrt _) : ℂ)⁻¹ • v x = (↑((Real.sqrt _)⁻¹ : ℝ) : ℂ) • v x
  rw [Complex.ofReal_inv]

/-- The actual orthonormal frame is smooth as sections of the original real tangent bundle. -/
theorem surfaceTangentOrthonormalFrame_contMDiffOn (a : Surface) (i : Fin 2) :
    ContMDiffOn IR ((IR).prod IR) ∞
      (fun x => TotalSpace.mk' (ℂ × ℂ) x (surfaceTangentOrthonormalFrame a i x))
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
  let e := trivializationAt (ℂ × ℂ) (TangentSpace IC) a
  let s₀ := fun x => e.symm x ((Module.Basis.finTwoProd ℂ) 0)
  let s₁ := fun x => e.symm x ((Module.Basis.finTwoProd ℂ) 1)
  let u := fun x => hermitianNormalize (surfaceTangentHermitianCore x) (s₀ x)
  let w := fun x => hermitianOrthogonalRemainder (surfaceTangentHermitianCore x) (u x) (s₁ x)
  have hu := normalize_section_smooth s₀ (chart_section_smooth a 0) (by
    intro x hx
    change e.symm x ((Module.Basis.finTwoProd ℂ) 0) ≠ 0
    exact (map_ne_zero_iff (e.linearEquivAt ℂ x hx).symm
      (e.linearEquivAt ℂ x hx).symm.injective).2
      ((Module.Basis.finTwoProd ℂ).ne_zero 0))
  have hp := surfaceTangentHermitianCore_contMDiffOn_eval u s₁ hu (chart_section_smooth a 1)
  have hw := (chart_section_smooth a 1).sub_section (contMDiffOn_complex_smul_section hp hu)
  have hw0 : ∀ x ∈ e.baseSet, w x ≠ 0 := by
    intro x hx
    simpa only [w, u, s₀, s₁, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply,
      hermitianGramSchmidtRemainder, hermitianGramSchmidtFirst] using
      hermitianGramSchmidtRemainder_ne_zero (surfaceTangentHermitianCore x)
        ((Module.Basis.finTwoProd ℂ).map (e.linearEquivAt ℂ x hx).symm)
  have hv := normalize_section_smooth w hw hw0
  fin_cases i
  · exact hu
  · exact hv

end Smoothability.Kummer
