/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.CurrentLinear
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-!
# Parent lemmas R15–R17 for unit L5 (restriction to open subsets)

* R15 `chartPullback_castForm_wedge_le_mul`: the chart pullback of a cast wedge is bounded by a
  uniform constant times the product of the chart pullbacks of the factors.
* R16 `castForm_pullback_subtypeVal`: degree casts commute with the pullback along the
  inclusion of an open subset.
* R17 `formDdc_pullback_subtypeVal`: `ddᶜ` commutes with that pullback, from the naturality
  `jPullback_pullback_subtypeVal` of the `J`-pullback (O3 on `U` and on `M`, and
  `mfderiv Subtype.val = id`).
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge chartPullback)

universe uE uM

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- R15: a uniform bound for the chart pullback of a cast wedge. -/
theorem chartPullback_castForm_wedge_le_mul {k l N : ℕ} (h : k + l = N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : OpenPartialHomeomorph M E) (α : Form E M k) (β : Form E M l)
      (z : E), ‖chartPullback c (castForm h (wedge α β)) z‖ ≤
        C * ‖chartPullback c α z‖ * ‖chartPullback c β z‖ := by
  refine ⟨(Fintype.card (Equiv.Perm.ModSumCongr (Fin k) (Fin l)) : ℝ) *
      ‖ContinuousLinearMap.mul ℝ ℝ‖,
    mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _), fun c α β z => ?_⟩
  rw [chartPullback_castForm_wedge h α β c z]
  calc ‖ContinuousAlternatingMap.domDomCongr (finCongr h)
          ((chartPullback c α z) ∧[ℝ] (chartPullback c β z))‖
      ≤ ‖(chartPullback c α z) ∧[ℝ] (chartPullback c β z)‖ := norm_domDomCongr_le _ _
    _ ≤ (Fintype.card (Equiv.Perm.ModSumCongr (Fin k) (Fin l)) : ℝ) *
          (‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖chartPullback c α z‖ * ‖chartPullback c β z‖) :=
        ContinuousAlternatingMap.norm_wedge_product_le _ _ _
    _ = (Fintype.card (Equiv.Perm.ModSumCongr (Fin k) (Fin l)) : ℝ) *
          ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖chartPullback c α z‖ * ‖chartPullback c β z‖ := by
        ring

/-- R16: degree casts commute with the pullback along the inclusion of an open subset. -/
theorem castForm_pullback_subtypeVal (U : TopologicalSpace.Opens M) {k l : ℕ} (h : k = l)
    (α : Form E M k) :
    castForm (M := U) h
        (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α) =
      DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val (castForm h α) := by
  subst h
  rw [castForm_rfl, castForm_rfl]

/-- Naturality of the `J`-pullback along the inclusion of an open subset. -/
theorem jPullback_pullback_subtypeVal (hJ : JPullbackSmoothStatement (E := E) (M := M))
    (U : TopologicalSpace.Opens M) (hJU : JPullbackSmoothStatement (E := E) (M := U)) {k : ℕ}
    (α : Form E M k) :
    jPullback hJU (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α) =
      DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val
        (jPullback hJ α) := by
  apply ContMDiffSection.ext
  intro y
  ext v
  change α (y : M) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) y (J y (v i))) =
    α (y : M) (fun i => J (y : M) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) y (v i)))
  congr 1
  funext i
  have h1 := DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) U y (J y (v i))
  have h2 := DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) U y (v i)
  rw [h1, h2]
  exact (canonicalJ_isComplexI y (v i)).trans (canonicalJ_isComplexI (y : M) (v i)).symm

/-- R17: `ddᶜ` commutes with the pullback along the inclusion of an open subset. -/
theorem formDdc_pullback_subtypeVal (hJ : JPullbackSmoothStatement (E := E) (M := M))
    (U : TopologicalSpace.Opens M) (hJU : JPullbackSmoothStatement (E := E) (M := U)) {k : ℕ}
    (α : Form E M k) :
    formDdc hJU (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val α) =
      DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val (formDdc hJ α) := by
  unfold formDdc formDc
  rw [jPullback_pullback_subtypeVal hJ U hJU,
    ← DifferentialForm.exteriorDerivative_pullback, jPullback_pullback_subtypeVal hJ U hJU,
    ← DifferentialForm.pullback_smul, ← DifferentialForm.exteriorDerivative_pullback]

end ComplexManifold.PotentialCurrent
