import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Compact-error estimates and Fredholm prerequisites

A first-order elliptic estimate has the shape
`‖u‖ ≤ C * (‖D u‖ + ‖J u‖)`, with compact lower-order inclusion `J`.
This file proves its functional-analytic consequences. The estimate and the
compactness must be supplied by actual geometry; no geometric Dirac operator
or weak-regularity theorem is assumed to have been constructed here.
-/

noncomputable section
namespace IndexTheory.Index

open Set Filter Topology
open scoped NNReal

section Normed

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A compact operator bounded below can only have a finite-dimensional domain.
This supplies the finite-kernel step of the compact-error elliptic estimate. -/
theorem finiteDimensional_of_compact_norm_bound (J : E →L[𝕜] G)
    (hJ : IsCompactOperator J) (C : ℝ≥0)
    (hbound : ∀ u, ‖u‖ ≤ C * ‖J u‖) : FiniteDimensional 𝕜 E := by
  have hanti := J.antilipschitz_of_bound hbound
  obtain ⟨K, hK, hsub⟩ := hJ.image_closedBall_subset_compact 1
  have hpre : IsCompact (J ⁻¹' K) :=
    (hanti.isClosedEmbedding J.uniformContinuous).isCompact_preimage hK
  apply FiniteDimensional.of_isCompact_closedBall 𝕜 (show (0 : ℝ) < 1 by norm_num)
  exact hpre.of_isClosed_subset Metric.isClosed_closedBall
    (fun u hu => hsub ⟨u, hu, rfl⟩)

/-- Compactness of the lower-order term and an elliptic estimate imply a finite
kernel. This does not assume finite dimensionality of the ambient spaces. -/
theorem finiteDimensional_ker_of_compact_error (D : E →L[𝕜] F) (J : E →L[𝕜] G)
    (hJ : IsCompactOperator J) (C : ℝ≥0)
    (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖)) :
    FiniteDimensional 𝕜 D.ker := by
  apply finiteDimensional_of_compact_norm_bound (J.comp D.ker.subtypeL)
    (hJ.comp_clm D.ker.subtypeL) C
  intro u
  have h := hbound (u : E)
  have hu : D (u : E) = 0 := u.property
  rw [hu, norm_zero, zero_add] at h
  exact h


omit [CompleteSpace 𝕜] [CompleteSpace E] in
/-- The elliptic estimate bounds below the combined principal/lower-order map. -/
theorem compactError_graph_antilipschitz (D : E →L[𝕜] F) (J : E →L[𝕜] G)
    (C : ℝ≥0) (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖)) :
    AntilipschitzWith (2 * C) (D.prod J) := by
  apply (D.prod J).antilipschitz_of_bound
  intro u
  calc
    ‖u‖ ≤ C * (‖D u‖ + ‖J u‖) := hbound u
    _ ≤ C * (‖(D u, J u)‖ + ‖(D u, J u)‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (norm_fst_le (D u, J u)) (norm_snd_le (D u, J u))) C.coe_nonneg
    _ = (2 * C : ℝ≥0) * ‖(D.prod J) u‖ := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, ContinuousLinearMap.prod_apply]
      ring

omit [CompleteSpace 𝕜] in
/-- An injective operator satisfying a compact-error estimate is bounded below.
The compact term is removed by a convergent-subsequence argument, rather than
by assuming a pre-existing closed range or inverse. -/
theorem antilipschitz_of_injective_compact_error
    (D : E →L[𝕜] F) (J : E →L[𝕜] G) (hD : Function.Injective D)
    (hJ : IsCompactOperator J) (C : ℝ≥0)
    (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖)) :
    ∃ K, AntilipschitzWith K D := by
  by_contra hanti
  rw [antilipschitzWith_iff_exists_mul_le_norm] at hanti
  push Not at hanti
  have hshell : ∃ c > 0, ∀ ε > 0, ∃ u : E,
      ‖u‖ ≤ 1 ∧ c ≤ ‖u‖ ∧ ‖D u‖ < ε := by
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm 𝕜
    refine ⟨‖a‖⁻¹, by positivity, fun ε hε => ?_⟩
    obtain ⟨u, hu⟩ := hanti ε hε
    have hune : u ≠ 0 := by
      intro hz
      simp [hz] at hu
    obtain ⟨b, hb, hsmall, hlarge, _⟩ :=
      rescale_to_shell ha (ε := 1) (by norm_num) hune
    refine ⟨b • u, hsmall.le, by simpa using hlarge, ?_⟩
    calc
      ‖D (b • u)‖ = ‖b‖ * ‖D u‖ := by rw [map_smul, norm_smul]
      _ < ‖b‖ * (ε * ‖u‖) :=
        mul_lt_mul_of_pos_left hu (norm_pos_iff.mpr hb)
      _ = ε * ‖b • u‖ := by rw [norm_smul]; ring
      _ < ε := by nlinarith
  obtain ⟨c, hc, hshell⟩ := hshell
  obtain ⟨φ, _, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hunorm hulower huD using fun n : ℕ => hshell (φ n) (hφpos n)
  have huDlim : Tendsto (fun n => D (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (huD n).le) hφ
  obtain ⟨S, hS, hsub⟩ := hJ.image_closedBall_subset_compact 1
  obtain ⟨y, _, ψ, hψ, hψJ⟩ := hS.tendsto_subseq (x := fun n => J (u n))
    (fun n => hsub ⟨u n, by simpa using hunorm n, rfl⟩)
  have hgraph := compactError_graph_antilipschitz D J C hbound
  have hlim : Tendsto (fun n => (D.prod J) (u (ψ n))) atTop (𝓝 (0, y)) :=
    (huDlim.comp hψ.tendsto_atTop).prodMk_nhds hψJ
  have hmem : (0, y) ∈ Set.range (D.prod J) :=
    (hgraph.isClosed_range (D.prod J).uniformContinuous).mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨u (ψ n), rfl⟩)
  obtain ⟨v, hv⟩ := hmem
  have hvD : D v = 0 := congrArg Prod.fst hv
  have hvzero : v = 0 := hD (hvD.trans (map_zero D).symm)
  have hyzero : y = 0 := by simpa [hvzero] using (congrArg Prod.snd hv).symm
  have hnorm : Tendsto (fun n => ‖(D.prod J) (u (ψ n))‖) atTop (𝓝 0) := by
    simpa [hyzero] using hlim.norm
  have hunormlim : Tendsto (fun n => ‖u (ψ n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => (D.prod J).bound_of_antilipschitz hgraph _)
      (by simpa using tendsto_const_nhds.mul hnorm)
  have hc0 : c ≤ 0 := ge_of_tendsto hunormlim (Eventually.of_forall fun n => hulower (ψ n))
  exact hc.not_ge hc0

end Normed

section Hilbert

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Removing the finite kernel yields an actual estimate without the compact
error term on the Hilbert orthogonal complement of the kernel. -/
theorem antilipschitz_ker_orthogonal_of_compact_error
    (D : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    (C : ℝ≥0) (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖)) :
    ∃ K, AntilipschitzWith K (D.domRestrict D.kerᗮ) := by
  let : CompleteSpace D.kerᗮ := D.ker.isClosed_orthogonal.completeSpace_coe
  apply antilipschitz_of_injective_compact_error
    (D.domRestrict D.kerᗮ) (J.comp D.kerᗮ.subtypeL)
  · exact LinearMap.injective_domRestrict_iff.mpr D.ker.orthogonal_disjoint.symm
  · exact hJ.comp_clm D.kerᗮ.subtypeL
  · exact fun u => hbound (u : E)

/-- Orthogonally removing the kernel leaves the actual range unchanged. -/
theorem range_domRestrict_ker_orthogonal (D : E →L[𝕜] F) :
    (D.domRestrict D.kerᗮ).range = D.range := by
  apply le_antisymm (D.range_domRestrict_le_range _)
  rintro y ⟨x, rfl⟩
  refine ⟨⟨x - D.ker.starProjection x, D.ker.sub_starProjection_mem_orthogonal x⟩, ?_⟩
  change D (x - D.ker.starProjection x) = D x
  rw [map_sub, show D (D.ker.starProjection x) = 0 from D.ker.starProjection_apply_mem x,
    sub_zero]

/-- The compact-error estimate proves closed range for a Hilbert-domain
operator, independently of any assumed cokernel or Fredholm package. -/
theorem isClosed_range_of_compact_error
    (D : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    (C : ℝ≥0) (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖)) :
    IsClosed (D.range : Set F) := by
  let : CompleteSpace D.kerᗮ := D.ker.isClosed_orthogonal.completeSpace_coe
  obtain ⟨K, hK⟩ := antilipschitz_ker_orthogonal_of_compact_error D J hJ C hbound
  have hclosed := hK.isClosed_range (D.domRestrict D.kerᗮ).uniformContinuous
  change IsClosed ((D.domRestrict D.kerᗮ).range : Set F) at hclosed
  rwa [range_domRestrict_ker_orthogonal] at hclosed

/-- The actual Hilbert-domain operator is Fredholm once the elliptic estimate
and finiteness of its actual cokernel have been proved. The latter is deliberately
an explicit input: a compact-error estimate for the operator alone cannot imply it. -/
theorem isFredholm_of_compact_error_of_finite_coker [CompleteSpace F]
    (D : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    (C : ℝ≥0) (hbound : ∀ u, ‖u‖ ≤ C * (‖D u‖ + ‖J u‖))
    [FiniteDimensional 𝕜 (F ⧸ D.range)] : ContinuousLinearMap.IsFredholm D := by
  have hclosed := isClosed_range_of_compact_error D J hJ C hbound
  let : CompleteSpace D.range := hclosed.completeSpace_coe
  refine ⟨?_, hclosed, finiteDimensional_ker_of_compact_error D J hJ C hbound,
    inferInstance, D.ker.isTopCompl_orthogonal.closedComplemented⟩
  rw [isStrictMap_iff_isQuotientMap_rangeFactorization]
  exact D.rangeRestrict.isQuotientMap D.toLinearMap.surjective_rangeRestrict

end Hilbert

end IndexTheory.Index
