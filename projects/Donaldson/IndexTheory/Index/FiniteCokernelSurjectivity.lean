import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Split universal derivatives from a Fredholm slice

The image of `D e + B p` contains the closed finite-codimensional image of the
actual Fredholm map `D`. Thus a zero continuous annihilator proves surjectivity,
not merely density. A right inverse can be built by lifting the finite-dimensional
cokernel through `B`, then solving the remaining range component through a
Fredholm decomposition. No arbitrary Banach surjection is assumed to split.
-/

noncomputable section
namespace IndexTheory.Index

open ContinuousLinearMap

variable {𝕜 E F P : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]

/-- A parameter extension of a Fredholm map has closed range, even though its
parameter space may be infinite dimensional and its kernel need not be finite. -/
theorem isClosed_range_coprod_of_fredholm (D : E →L[𝕜] F) (B : P →L[𝕜] F)
    (hD : D.IsFredholm) : IsClosed ((D.coprod B).range : Set F) := by
  have := hD.finite_coker
  apply Submodule.isClosed_mono_of_finiteDimensional_quotient hD.isClosed_range
  rintro y ⟨e, rfl⟩
  exact ⟨(e, 0), by simp⟩

/-- The continuous-annihilator criterion is sufficient for an actual universal
surjection because the Fredholm slice already forces its range to be closed. -/
theorem surjective_coprod_of_fredholm_annihilator
    (D : E →L[𝕜] F) (B : P →L[𝕜] F) (hD : D.IsFredholm)
    (hAnn : ∀ ℓ : F →L[𝕜] 𝕜, (∀ e, ℓ (D e) = 0) →
      (∀ p, ℓ (B p) = 0) → ℓ = 0) : Function.Surjective (D.coprod B) := by
  let R := (D.coprod B).range
  have hR : IsClosed (R : Set F) := isClosed_range_coprod_of_fredholm D B hD
  let : IsClosed (R : Set F) := hR
  intro y
  have hy : R.mkQ y = 0 := by
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜)
    intro ℓ
    have hzero : ℓ.comp R.mkQL = 0 := by
      apply hAnn
      · intro e
        have he : D e ∈ R := ⟨(e, 0), by simp⟩
        simp only [comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero R).mpr he, map_zero]
      · intro p
        have hp : B p ∈ R := ⟨(0, p), by simp⟩
        simp only [comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero R).mpr hp, map_zero]
    exact congrArg (fun L : F →L[𝕜] 𝕜 => L y) hzero
  exact (Submodule.Quotient.mk_eq_zero R).mp hy

/-- The actual Fredholm quasi-inverse solves every vector in the original range. -/
theorem fredholmPackage_quasiInverse_on_range (D : E →L[𝕜] F)
    (pkg : FredholmPackage D) {y : F} (hy : y ∈ D.range) :
    D (pkg.quasiInverse y) = y := by
  have hy' : y ∈ pkg.decCodom.X₁ := pkg.range_eq ▸ hy
  rw [show D (pkg.quasiInverse y) =
    (pkg.decCodom.X₁.subtypeL ∘L pkg.equiv ∘L pkg.decDom.proj) (pkg.quasiInverse y) from
      congrArg (fun L : E →L[𝕜] F => L (pkg.quasiInverse y)) pkg.eq_equiv]
  simp only [FredholmPackage.quasiInverse, comp_apply, Submodule.subtypeL_apply,
    FredholmDecomposition.proj, Submodule.projectionOntoL_apply_left]
  change ((pkg.equiv (pkg.equiv.symm ((pkg.decCodom.X₁.projectionOntoL
    pkg.decCodom.X₀ pkg.decCodom.isTopCompl) y))) : F) = y
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val (Submodule.projectionOntoL_apply_left
    pkg.decCodom.isTopCompl ⟨y, hy'⟩)

/-- Surjectivity of a universal extension of a Fredholm map produces a bounded
LINEAR right inverse. The finite-dimensional cokernel, not a general splitting
principle for Banach surjections, supplies the parameter correction. -/
theorem exists_rightInverse_coprod_of_fredholm_surjective
    (D : E →L[𝕜] F) (B : P →L[𝕜] F) (hD : D.IsFredholm)
    (hU : Function.Surjective (D.coprod B)) :
    ∃ S : F →L[𝕜] E × P, (D.coprod B).comp S = ContinuousLinearMap.id 𝕜 F := by
  let : IsClosed (D.range : Set F) := hD.isClosed_range
  have := hD.finite_coker
  let q : F →L[𝕜] F ⧸ D.range := D.range.mkQL
  have hqD (e : E) : q (D e) = 0 :=
    (Submodule.Quotient.mk_eq_zero D.range).mpr ⟨e, rfl⟩
  have hqB : (q.comp B).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    obtain ⟨y, rfl⟩ := D.range.mkQ_surjective z
    obtain ⟨⟨e, p⟩, hy⟩ := hU y
    refine ⟨p, ?_⟩
    change q (B p) = q y
    rw [← hy]
    change q (B p) = q (D e + B p)
    rw [map_add, hqD, zero_add]
  obtain ⟨r, hr⟩ := (q.comp B).exists_rightInverse_of_surjective hqB
  let J : F →L[𝕜] P := r.comp q
  let T : F →L[𝕜] F := ContinuousLinearMap.id 𝕜 F - B.comp J
  obtain ⟨pkg⟩ := hD.nonempty_fredholmPackage
  refine ⟨(pkg.quasiInverse.comp T).prod J, ?_⟩
  ext y
  have hqJ : q (B (J y)) = q y :=
    congrArg (fun L : (F ⧸ D.range) →L[𝕜] (F ⧸ D.range) => L (q y)) hr
  have hT : T y ∈ D.range := by
    apply (Submodule.Quotient.mk_eq_zero D.range).mp
    change q (T y) = 0
    change q (y - B (J y)) = 0
    rw [map_sub, hqJ, sub_self]
  change D (pkg.quasiInverse (T y)) + B (J y) = y
  rw [fredholmPackage_quasiInverse_on_range D pkg hT]
  change y - B (J y) + B (J y) = y
  exact sub_add_cancel _ _

/-- Complete abstract universal-IFT input: geometric annihilator vanishing is
turned into an actual split surjection using an independently proved Fredholm
slice. Weak cokernel regularity, pointwise variation and UCP must supply hAnn. -/
theorem exists_rightInverse_coprod_of_fredholm_annihilator
    (D : E →L[𝕜] F) (B : P →L[𝕜] F) (hD : D.IsFredholm)
    (hAnn : ∀ ℓ : F →L[𝕜] 𝕜, (∀ e, ℓ (D e) = 0) →
      (∀ p, ℓ (B p) = 0) → ℓ = 0) :
    ∃ S : F →L[𝕜] E × P, (D.coprod B).comp S = ContinuousLinearMap.id 𝕜 F :=
  exists_rightInverse_coprod_of_fredholm_surjective D B hD
    (surjective_coprod_of_fredholm_annihilator D B hD hAnn)

end IndexTheory.Index
