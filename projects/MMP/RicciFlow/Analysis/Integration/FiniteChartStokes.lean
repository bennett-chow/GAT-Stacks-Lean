/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Integration.FiniteChartTopFormIntegral

/-!
# Stokes' theorem and weighted integration by parts from finitely many charts

For a manifold `M` modelled on a real normed space `E`, a set `𝒜` of charts with positive
transition Jacobians and an ordered basis `b` of `E` with `n + 1` elements, the integral
`orientedTopIntegral 𝒜 b` of the exterior derivative of a smooth form of degree `n` vanishing
off a compact set covered by the charts is zero. The manifold has no boundary: it is modelled
on the whole normed space.

## Main results

* `DifferentialForm.differentialWedge_add_left`, `DifferentialForm.differentialWedge_sub_left`,
  `DifferentialForm.differentialWedge_finset_sum_left`,
  `DifferentialForm.differentialWedge_one_left`: `du ∧ β` is additive in `u` and vanishes for
  the constant function one.
* `DifferentialForm.exteriorDerivative_eq_zero_of_eventually`: the exterior derivative is
  local.
* `DifferentialForm.differentialWedge_eq_zero_of_notMem_isCompact`,
  `DifferentialForm.smul_exteriorDerivative_eq_zero_of_notMem_isCompact`: if `u • β` vanishes
  off a compact set, so do `du ∧ β` and `u • dβ`.
* `FiniteChartPartition.sum_differentialWedge_eq_zero`: for a partition of unity on `K` and a
  form `β` vanishing off `K`, the forms `dρ i ∧ β` sum to zero.
* `FiniteChartPartition.chartTopIntegral_smul_exteriorDerivative`: the localized Stokes
  identity in each chart of a partition.
* `orientedTopIntegral_exteriorDerivative_eq_zero`: Stokes' theorem.
* `orientedTopIntegral_differentialWedge_eq_neg`: weighted integration by parts,
  `∫ du ∧ β = -∫ u • dβ`, when only the product `u • β` vanishes off a compact set.

## References

* John M. Lee, *Introduction to Riemannian Manifolds*, second edition, Appendix B,
  Theorem B.21.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

universe uE uH uM

namespace DifferentialGeometry

/-! ## Cancellation of partition derivatives, Stokes, the weighted identity -/

section Stokes

open DifferentialForm (chartTopCoefficient chartTopIntegral differentialWedge exteriorDerivative)

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {𝒜 : Set (OpenPartialHomeomorph M E)} {K : Set M} {n : ℕ}

namespace DifferentialForm

/-- The wedge of a covector with an alternating form is additive in the covector. -/
private theorem flatCovectorWedge_add_left (θ θ' : E →L[ℝ] ℝ) (η : E [⋀^Fin n]→L[ℝ] ℝ) :
    flatCovectorWedge (θ + θ') η = flatCovectorWedge θ η + flatCovectorWedge θ' η := by
  ext v
  simp only [flatCovectorWedge_apply, ContinuousAlternatingMap.add_apply,
    _root_.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- `du ∧ β` vanishes when `u` is constant. -/
private theorem differentialWedge_of_coe_eq_const (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (c : ℝ)
    (hu : ⇑u = fun _ => c) (β : DifferentialForm 𝓘(ℝ, E) M n) : differentialWedge u β = 0 := by
  apply ContMDiffSection.ext
  intro x
  have h := differentialWedge_eq_flatCovectorWedge u β x
  rw [hu, mvfderiv_const] at h
  exact h.trans (flatCovectorWedge_zero_left _)

/-- `du ∧ β` is additive in `u`. -/
theorem differentialWedge_add_left (u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (β : DifferentialForm 𝓘(ℝ, E) M n) :
    differentialWedge (u + v) β = differentialWedge u β + differentialWedge v β := by
  apply ContMDiffSection.ext
  intro x
  have hd : mvfderiv 𝓘(ℝ, E) (⇑(u + v)) x =
      mvfderiv 𝓘(ℝ, E) (⇑u) x + mvfderiv 𝓘(ℝ, E) (⇑v) x :=
    mvfderiv_add ((u.contMDiff x).mdifferentiableAt (by simp))
      ((v.contMDiff x).mdifferentiableAt (by simp))
  have key : (differentialWedge (u + v) β x : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) =
      (differentialWedge u β x : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) +
        (differentialWedge v β x : E [⋀^Fin (n + 1)]→L[ℝ] ℝ) := by
    rw [differentialWedge_eq_flatCovectorWedge, differentialWedge_eq_flatCovectorWedge,
      differentialWedge_eq_flatCovectorWedge, ← flatCovectorWedge_add_left]
    exact congrArg (fun θ : E →L[ℝ] ℝ => flatCovectorWedge θ (β x : E [⋀^Fin n]→L[ℝ] ℝ)) hd
  exact key

/-- `du ∧ β` is subtractive in `u`. -/
theorem differentialWedge_sub_left (u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (β : DifferentialForm 𝓘(ℝ, E) M n) :
    differentialWedge (u - v) β = differentialWedge u β - differentialWedge v β := by
  refine eq_sub_of_add_eq ?_
  rw [← differentialWedge_add_left, sub_add_cancel]

/-- `du ∧ β` commutes with finite sums in `u`. -/
theorem differentialWedge_finset_sum_left {κ : Type*} (s : Finset κ)
    (u : κ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, E) M n) :
    differentialWedge (∑ j ∈ s, u j) β = ∑ j ∈ s, differentialWedge (u j) β := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact differentialWedge_of_coe_eq_const 0 0 rfl β
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, differentialWedge_add_left, ih]

/-- The differential of the constant function one is zero. -/
theorem differentialWedge_one_left (β : DifferentialForm 𝓘(ℝ, E) M n) :
    differentialWedge (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) β = 0 :=
  differentialWedge_of_coe_eq_const 1 1 rfl β

/-- The exterior derivative is local. -/
theorem exteriorDerivative_eq_zero_of_eventually (α : DifferentialForm 𝓘(ℝ, E) M n) {x : M}
    (h : ∀ᶠ p in 𝓝 x, α p = 0) : exteriorDerivative α x = 0 := by
  have h1 : ∀ᶠ p in 𝓝 x, ((1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) • α) p = 0 := by
    filter_upwards [h] with p hp
    change (1 : ℝ) • α p = 0
    rw [hp, smul_zero]
  have h2 := smul_exteriorDerivative_eq_zero_of_eventually 1 α h1
  have h3 : ((1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) • exteriorDerivative α) x = exteriorDerivative α x :=
    one_smul ℝ (exteriorDerivative α x)
  rw [← h3]
  exact h2

/-- If `u • β` vanishes off a compact set of a Hausdorff manifold, so does `du ∧ β`. -/
theorem differentialWedge_eq_zero_of_notMem_isCompact [T2Space M] (hK : IsCompact K)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, E) M n)
    (h : ∀ x, x ∉ K → (u • β) x = 0) {x : M} (hx : x ∉ K) : differentialWedge u β x = 0 := by
  refine differentialWedge_eq_zero_of_eventually u β ?_
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with p hp using h p hp

/-- If `u • β` vanishes off a compact set of a Hausdorff manifold, so does `u • dβ`. -/
theorem smul_exteriorDerivative_eq_zero_of_notMem_isCompact [T2Space M] (hK : IsCompact K)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, E) M n)
    (h : ∀ x, x ∉ K → (u • β) x = 0) {x : M} (hx : x ∉ K) :
    (u • exteriorDerivative β) x = 0 := by
  refine smul_exteriorDerivative_eq_zero_of_eventually u β ?_
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with p hp using h p hp

end DifferentialForm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The value of a finite sum of smooth functions. -/
private theorem contMDiffMap_finset_sum_apply {κ : Type*} (s : Finset κ)
    (u : κ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : (∑ j ∈ s, u j) x = ∑ j ∈ s, u j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The localized form `ρ i • β` vanishes off the part of `K` in the closed support of
`ρ i`. -/
private theorem FiniteChartPartition.smul_apply_eq_zero (P : FiniteChartPartition 𝒜 K)
    (β : DifferentialForm 𝓘(ℝ, E) M n) (hβ : ∀ x, x ∉ K → β x = 0) (i : P.ι) {x : M}
    (hx : x ∉ K ∩ tsupport (P.ρ i)) : (P.ρ i • β) x = 0 := by
  change P.ρ i x • β x = 0
  by_cases hxK : x ∈ K
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx ⟨hxK, h⟩, zero_smul]
  · rw [hβ x hxK, smul_zero]

/-- CANCELLATION of the partition derivatives, as an identity of forms: for a partition of
unity on `K` and a form vanishing off `K`, the forms `dρ i ∧ β` sum to zero.  The partition
need not sum to one on a neighbourhood of `K`, and `K` need not be compact. -/
theorem FiniteChartPartition.sum_differentialWedge_eq_zero (P : FiniteChartPartition 𝒜 K)
    (β : DifferentialForm 𝓘(ℝ, E) M n) (hβ : ∀ x, x ∉ K → β x = 0) :
    ∑ i, differentialWedge (P.ρ i) β = 0 := by
  have hsum : differentialWedge (∑ i, P.ρ i) β = ∑ i, differentialWedge (P.ρ i) β :=
    DifferentialForm.differentialWedge_finset_sum_left Finset.univ (fun i => P.ρ i) β
  have hzero : differentialWedge ((∑ i, P.ρ i) - 1) β = 0 := by
    apply ContMDiffSection.ext
    intro x
    refine DifferentialForm.differentialWedge_eq_zero_of_eventually _ β
      (Eventually.of_forall fun p => ?_)
    change ((∑ i, P.ρ i : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) p - 1) • β p = 0
    by_cases hp : p ∈ K
    · rw [contMDiffMap_finset_sum_apply, ← finsum_eq_sum_of_fintype, P.ρ.sum_eq_one hp, sub_self,
        zero_smul]
    · rw [hβ p hp, smul_zero]
  rw [DifferentialForm.differentialWedge_sub_left, DifferentialForm.differentialWedge_one_left,
    sub_zero] at hzero
  rw [← hsum]
  exact hzero

variable [MeasurableSpace E] [BorelSpace E]

/-- The localized Stokes identity in each chart of a partition: the contribution of the
`i`-th chart to the integral of `dβ` is minus the integral of `dρ i ∧ β`. -/
theorem FiniteChartPartition.chartTopIntegral_smul_exteriorDerivative
    (h𝒜 : 𝒜 ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (P : FiniteChartPartition 𝒜 K)
    (b : Module.Basis (Fin (n + 1)) ℝ E) (β : DifferentialForm 𝓘(ℝ, E) M n)
    (hK : IsCompact K) (hβ : ∀ x, x ∉ K → β x = 0) (i : P.ι) :
    chartTopIntegral (P.chart i) b (P.ρ i • exteriorDerivative β) =
      -chartTopIntegral (P.chart i) b (differentialWedge (P.ρ i) β) := by
  rw [DifferentialForm.chartTopIntegral_differentialWedge_eq_neg_of_mem_maximalAtlas
    (h𝒜 (P.chart_mem i)) b (P.ρ i) β (K := K ∩ tsupport (P.ρ i))
    (hK.inter_right (isClosed_tsupport _)) (fun _ hx => P.tsupport_subset i hx.2)
    (fun _ hx => P.smul_apply_eq_zero β hβ i hx), neg_neg]

/-- STOKES.  The integral of the exterior derivative of a smooth form vanishing off a
compact set covered by the charts is zero.  The basis indexed by `Fin (n + 1)` forces the
real dimension of the model space to be `n + 1`, hence positive. -/
theorem orientedTopIntegral_exteriorDerivative_eq_zero [T2Space M] [SigmaCompactSpace M]
    (h𝒜 : IsPositivelyOrientedChartSet 𝒜) (b : Module.Basis (Fin (n + 1)) ℝ E)
    (α : DifferentialForm 𝓘(ℝ, E) M n) (hK : IsCompact K)
    (hcov : ∀ x ∈ K, ∃ e ∈ 𝒜, x ∈ e.source) (hα : ∀ x, x ∉ K → α x = 0) :
    orientedTopIntegral 𝒜 b (exteriorDerivative α) = 0 := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  obtain ⟨P⟩ := exists_finiteChartPartition hK hcov
  have hdα : ∀ x, x ∉ K → exteriorDerivative α x = 0 := fun x hx =>
    DifferentialForm.exteriorDerivative_eq_zero_of_eventually α
      (by filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with p hp using hα p hp)
  have hterm : ∀ i, chartTopIntegral (P.chart i) b (P.ρ i • exteriorDerivative α) =
      -orientedTopIntegral 𝒜 b (differentialWedge (P.ρ i) α) := by
    intro i
    rw [P.chartTopIntegral_smul_exteriorDerivative h𝒜.1 b α hK hα i]
    refine congrArg Neg.neg (orientedTopIntegral_eq_chartTopIntegral h𝒜 (P.chart_mem i) b _
      (hK.inter_right (isClosed_tsupport (P.ρ i))) (fun _ hx => P.tsupport_subset i hx.2)
      fun x hx => ?_).symm
    refine DifferentialForm.differentialWedge_eq_zero_of_eventually _ α ?_
    filter_upwards [(hK.isClosed.inter (isClosed_tsupport (P.ρ i))).isOpen_compl.mem_nhds hx]
      with p hp using P.smul_apply_eq_zero α hα i hp
  have hsum := orientedTopIntegral_finset_sum h𝒜 b Finset.univ
    (fun i => differentialWedge (P.ρ i) α) hK hcov fun i _ x hx =>
      DifferentialForm.differentialWedge_eq_zero_of_eventually _ α
        (by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with p hp
          change P.ρ i p • α p = 0
          rw [hα p hp, smul_zero])
  rw [orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b _ hK hdα]
  unfold finiteChartIntegral
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_neg_distrib, ← hsum,
    P.sum_differentialWedge_eq_zero α hα, orientedTopIntegral_zero, neg_zero]

/-- WEIGHTED INTEGRATION BY PARTS.  Only the product `u • β` is assumed to vanish off a
compact set; neither factor need have compact support.  Both summands then vanish off the
same set (the two lemmas above), so their localized coefficients are integrable
(`FiniteChartPartition.integrableOn_chartTopCoefficient`): integrability is a conclusion. -/
theorem orientedTopIntegral_differentialWedge_eq_neg [T2Space M] [SigmaCompactSpace M]
    (h𝒜 : IsPositivelyOrientedChartSet 𝒜) (b : Module.Basis (Fin (n + 1)) ℝ E)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (β : DifferentialForm 𝓘(ℝ, E) M n) (hK : IsCompact K)
    (hcov : ∀ x ∈ K, ∃ e ∈ 𝒜, x ∈ e.source) (h : ∀ x, x ∉ K → (u • β) x = 0) :
    orientedTopIntegral 𝒜 b (differentialWedge u β) =
      -orientedTopIntegral 𝒜 b (u • exteriorDerivative β) := by
  have hS := orientedTopIntegral_exteriorDerivative_eq_zero h𝒜 b (u • β) hK hcov h
  rw [DifferentialForm.exteriorDerivative_fun_smul,
    orientedTopIntegral_add h𝒜 b _ _ hK hK (fun x hx => hcov x (hx.elim id id))
      (fun _ hx => DifferentialForm.differentialWedge_eq_zero_of_notMem_isCompact hK u β h hx)
      (fun _ hx =>
        DifferentialForm.smul_exteriorDerivative_eq_zero_of_notMem_isCompact hK u β h hx)] at hS
  linarith

end Stokes

end DifferentialGeometry
