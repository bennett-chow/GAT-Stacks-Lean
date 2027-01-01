import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Tactic.Linter

/-! Restrict an actual Fredholm map to a transverse real phase hyperplane.
The missing orbit direction is constructed, the range is unchanged, and the
index drops by exactly one. No quotient manifold or assigned index is used. -/
noncomputable section
namespace IndexTheory.Index.PhaseHyperplaneFredholm
open Set Topology
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A nonzero real functional has an actual one-dimensional quotient. -/
theorem phase_quotient_finrank (L : X →L[ℝ] ℝ) (w : X) (hw : L w ≠ 0) :
    Module.finrank ℝ (X ⧸ L.ker) = 1 := by
  have hs : Function.Surjective L := by
    intro r
    refine ⟨(r / L w) • w, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  have he := (L.toLinearMap.quotKerEquivOfSurjective hs).finrank_eq
  simpa using he

/-- Removing a genuine transverse kernel direction preserves the entire range. -/
theorem range_domRestrict_phase (T : X →L[ℝ] Y) (L : X →L[ℝ] ℝ)
    (w : X) (hTw : T w = 0) (hLw : L w ≠ 0) :
    (T.domRestrict L.ker).range = T.range := by
  apply le_antisymm (T.range_domRestrict_le_range L.ker)
  rintro y ⟨x, rfl⟩
  have hz : L (x - (L x / L w) • w) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLw, sub_self]
  refine ⟨⟨x - (L x / L w) • w, hz⟩, ?_⟩
  change T (x - (L x / L w) • w) = T x
  rw [map_sub, map_smul, hTw, smul_zero, sub_zero]

/-- The literal restriction is Fredholm, has index one smaller, and is onto
exactly when the original map is onto. All structures are inherited. -/
theorem fredholm_index_domRestrict_phase (T : X →L[ℝ] Y) (hT : T.IsFredholm)
    (L : X →L[ℝ] ℝ) (w : X) (hTw : T w = 0) (hLw : L w ≠ 0) :
    (T.domRestrict L.ker).IsFredholm ∧
      (T.domRestrict L.ker).toLinearMap.index = T.toLinearMap.index - 1 ∧
      (Function.Surjective (T.domRestrict L.ker) ↔ Function.Surjective T) := by
  have hs : Function.Surjective L := by
    intro r
    refine ⟨(r / L w) • w, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hLw]
  let : FiniteDimensional ℝ (X ⧸ L.ker) :=
    (L.toLinearMap.quotKerEquivOfSurjective hs).symm.finiteDimensional
  have hi : L.ker.subtypeL.IsFredholm := Submodule.isFredholm_subtypeL L.isClosed_ker
  refine ⟨hT.comp hi, ?_, ?_⟩
  · change (T.comp L.ker.subtypeL).toLinearMap.index = _
    rw [hT.index_comp hi]
    change T.toLinearMap.index + L.ker.subtype.index = _
    rw [LinearMap.index_subtype, phase_quotient_finrank L w hLw]
    rfl
  · change Function.Surjective (T.domRestrict L.ker).toLinearMap ↔
      Function.Surjective T.toLinearMap
    rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top]
    rw [range_domRestrict_phase T L w hTw hLw]

end IndexTheory.Index.PhaseHyperplaneFredholm
#lint- only unusedArguments simpNF synTaut
