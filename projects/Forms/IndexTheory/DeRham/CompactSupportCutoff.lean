import IndexTheory.DeRham.DeRhamMayerVietoris

/-!
# Cutting off a primitive near infinity

If a closed form is exact on an open set `A` with primitive `η`, and `χ` is a smooth cutoff equal
to one on an open `O ⊆ A` whose complement is compact, then `w - d(χη)` has compact support.
-/
noncomputable section

open Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff

namespace IndexTheory.DeRham

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ}

/-- The cut-off `χ η`, extended by zero, of a form `η` on an open set `A` containing the
closed support of `χ`, as a form on `M`. -/
def cutoffForm (A : Opens M) (η : DifferentialForm I A m) (χ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ A) : DifferentialForm I M m :=
  formOfCoord I (fun y => χ y • extendByZero I η y) (fun x =>
    contMDiffAt_formCoord_smul_extendByZero I η χ χ.contMDiff (by
      by_cases hx : x ∈ A
      · exact Or.inl hx
      · exact Or.inr fun h => hx (hχ h)))

theorem cutoffForm_apply (A : Opens M) (η : DifferentialForm I A m) (χ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ A) (x : M) :
    cutoffForm I A η χ hχ x = χ x • extendByZero I η x := rfl

variable [BoundarylessManifold I M]

/-- **Cutting off a relative primitive.** Let `w` be a form on `M` whose restriction to the open
set `A` is `dη`. Let `χ` be a smooth function with closed support in `A`, equal to `1` on an open
set `O ⊆ A` with compact complement. Then `w - d(χη)` vanishes on `O`, hence has compact
support. -/
theorem hasCompactSupport_sub_d_cutoffForm (A : Opens M) (w : DifferentialForm I M (m + 1))
    (η : DifferentialForm I A m)
    (hwη : restrictOpens I A (m + 1) w = exteriorDerivative η) (χ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ A) (O : Opens M) (hOA : O ≤ A) (hO : ∀ x ∈ O, χ x = 1)
    (hc : IsCompact ((O : Set M)ᶜ)) :
    IsCompact (closure {x : M | (w - exteriorDerivative (cutoffForm I A η χ hχ)) x ≠ 0}) := by
  have hres : restrictOpens I O m (cutoffForm I A η χ hχ) = restrictIncl I hOA m η := by
    apply ContMDiffSection.ext
    intro q
    rw [restrictOpens_apply, restrictIncl_apply, cutoffForm_apply, hO q q.2, one_smul]
  have hrestr : restrictOpens I O (m + 1) (w - exteriorDerivative (cutoffForm I A η χ hχ)) = 0 := by
    rw [map_sub, ← exteriorDerivative_restrictOpens, hres, exteriorDerivative_restrictIncl,
      ← restrictIncl_restrictOpens I hOA, hwη, sub_self]
  have hzero : ∀ x ∈ O, (w - exteriorDerivative (cutoffForm I A η χ hχ)) x = 0 := by
    intro x hx
    have h := congrArg (fun α : DifferentialForm I O (m + 1) => α ⟨x, hx⟩) hrestr
    rw [restrictOpens_apply] at h
    exact h
  have hsub : closure {x : M | (w - exteriorDerivative (cutoffForm I A η χ hχ)) x ≠ 0} ⊆
      (O : Set M)ᶜ := by
    apply closure_minimal _ O.isOpen.isClosed_compl
    intro x hx hxO
    exact hx (hzero x hxO)
  exact hc.of_isClosed_subset isClosed_closure hsub

end Cutoff

end IndexTheory.DeRham
