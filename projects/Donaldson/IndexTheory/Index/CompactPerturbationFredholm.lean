import IndexTheory.Index.BanachCompactError
import IndexTheory.Index.FredholmFamily
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Compact parametrices and Fredholm stability

A left compact parametrix gives a compact-error estimate and hence finite kernel
and closed range on a Banach domain. A right compact parametrix makes the ACTUAL
quotient map compact; because that quotient map is open, its target is finite
dimensional. This yields genuine Fredholmness, without assuming an index formula
or using a compact-adjoint theorem. The resulting compact-perturbation theorem
is intended for finite-Sobolev Dirac and universal-parameter derivatives.
-/

noncomputable section
namespace IndexTheory.Index

open ContinuousLinearMap Topology Filter
open scoped NNReal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A compact open linear map forces its entire target to be finite dimensional.
The open quotient map is the intended application; no choice of a bounded
linear section of an infinite-dimensional quotient is used. -/
theorem finiteDimensional_of_compact_open_map (q : E →L[𝕜] F)
    (hq : IsCompactOperator q) (hopen : IsOpenMap q) : FiniteDimensional 𝕜 F := by
  obtain ⟨S, hS, hpre⟩ := hq
  have hn : S ∈ 𝓝 (0 : F) := by
    have h := hopen.image_mem_nhds hpre
    rw [map_zero] at h
    exact mem_of_superset h (Set.image_preimage_subset _ _)
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := 𝕜) ⟨S, hS, hn⟩

/-- Every bounded finite-rank map is compact, through its actual range. -/
theorem isCompactOperator_of_hasFiniteRange (R : E →L[𝕜] F)
    (hR : R.toLinearMap.HasFiniteRange) : IsCompactOperator R := by
  let : FiniteDimensional 𝕜 R.range := Module.Finite.of_fg hR
  have : LocallyCompactSpace R.range := .of_finiteDimensional_of_complete 𝕜 R.range
  exact (isCompactOperator_of_locallyCompactSpace_rng R.range.subtypeL).comp_clm R.rangeRestrict

/-- A genuine left inverse modulo compact error gives an explicit Peetre estimate. -/
theorem norm_le_compact_parametrix_error (A : E →L[𝕜] F) (G : F →L[𝕜] E) (x : E) :
    ‖x‖ ≤ (‖G‖₊ + 1 : ℝ≥0) *
      (‖A x‖ + ‖(G.comp A - ContinuousLinearMap.id 𝕜 E) x‖) := by
  have h : ‖x‖ ≤ ‖G‖ * ‖A x‖ + ‖(G.comp A - ContinuousLinearMap.id 𝕜 E) x‖ := by
    calc
      ‖x‖ = ‖G (A x) - (G (A x) - x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖G (A x)‖ + ‖G (A x) - x‖ := norm_sub_le _ _
      _ ≤ ‖G‖ * ‖A x‖ + ‖G (A x) - x‖ := add_le_add (G.le_opNorm _) le_rfl
  change ‖x‖ ≤ ((‖G‖₊ : ℝ) + 1) * _
  change ‖x‖ ≤ (‖G‖ + 1) * _
  nlinarith [norm_nonneg (A x), norm_nonneg ((G.comp A - ContinuousLinearMap.id 𝕜 E) x),
    norm_nonneg G]

/-- Two-sided compact parametrices produce all actual Fredholm fields. -/
theorem isFredholm_of_compact_parametrix [CompleteSpace E] [CompleteSpace F]
    (A : E →L[𝕜] F) (G : F →L[𝕜] E)
    (hleft : IsCompactOperator (G.comp A - ContinuousLinearMap.id 𝕜 E))
    (hright : IsCompactOperator (A.comp G - ContinuousLinearMap.id 𝕜 F)) :
    A.IsFredholm := by
  let J := G.comp A - ContinuousLinearMap.id 𝕜 E
  have hclosed : IsClosed (A.range : Set F) :=
    isClosed_range_of_banach_compact_error A J hleft (‖G‖₊ + 1)
      (norm_le_compact_parametrix_error A G)
  let : IsClosed (A.range : Set F) := hclosed
  let q : F →L[𝕜] F ⧸ A.range := A.range.mkQL
  have hqA (e : E) : q (A e) = 0 :=
    (Submodule.Quotient.mk_eq_zero A.range).mpr ⟨e, rfl⟩
  have hqneg : IsCompactOperator (-q) := by
    have h := hright.clm_comp q
    convert h using 1
    ext y
    change -q y = q (A (G y) - y)
    rw [map_sub, hqA, zero_sub]
  have hqcompact : IsCompactOperator q := by
    convert hqneg.neg using 1
    ext y
    simp
  let : FiniteDimensional 𝕜 (F ⧸ A.range) :=
    finiteDimensional_of_compact_open_map q hqcompact A.range.isOpenQuotientMap_mkQL.isOpenMap
  exact isFredholm_of_banach_compact_error_of_finite_coker A J hleft (‖G‖₊ + 1)
    (norm_le_compact_parametrix_error A G)

/-- Compact perturbations of an actual Fredholm map remain Fredholm. The two
compact parametrices are constructed from its genuine bounded finite-rank
quasi-inverse; no cokernel finiteness for the perturbed map is assumed. -/
theorem isFredholm_add_compact [CompleteSpace E] [CompleteSpace F]
    (D K : E →L[𝕜] F) (hD : D.IsFredholm) (hK : IsCompactOperator K) :
    (D + K).IsFredholm := by
  obtain ⟨G, hG⟩ := hD.exists_isQuasiInverse
  have hleft : IsCompactOperator (G.comp D - ContinuousLinearMap.id 𝕜 E) :=
    isCompactOperator_of_hasFiniteRange _
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hG.1)
  have hright : IsCompactOperator (D.comp G - ContinuousLinearMap.id 𝕜 F) :=
    isCompactOperator_of_hasFiniteRange _
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hG.2)
  apply isFredholm_of_compact_parametrix (D + K) G
  · convert hleft.add (hK.clm_comp G) using 1
    ext x
    change G ((D + K) x) - x = (G (D x) - x) + G (K x)
    simp only [add_apply, map_add]
    abel
  · convert hright.add (hK.comp_clm G) using 1
    ext x
    change (D + K) (G x) - x = (D (G x) - x) + K (G x)
    simp only [add_apply]
    abel

/-- Compact perturbation preserves the actual kernel-minus-cokernel index.
The proof uses the fixed-domain real straight-line family and the proved
Fredholm stability of every member. -/
theorem index_add_compact [CompleteSpace E] [CompleteSpace F]
    (D K : E →L[𝕜] F) (hD : D.IsFredholm) (hK : IsCompactOperator K) :
    (D + K).toLinearMap.index = D.toLinearMap.index := by
  let family : ℝ → E →L[𝕜] F := fun t => D + (t : 𝕜) • K
  have hcont : Continuous family := continuous_const.add
    ((RCLike.continuous_ofReal : Continuous (fun t : ℝ => (t : 𝕜))).smul
      (continuous_const : Continuous (fun _ : ℝ => K)))
  have hFredholm (t : ℝ) : (family t).IsFredholm :=
    isFredholm_add_compact D _ hD (hK.smul (t : 𝕜))
  simpa only [family, RCLike.ofReal_one, one_smul, RCLike.ofReal_zero, zero_smul,
    add_zero] using index_eq_of_preconnected_fredholm_family family hcont hFredholm 1 0

end IndexTheory.Index
