/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Integration.ChartWeightedIntegrationByParts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The integral of a top-degree form computed from finitely many charts

Let `M` be a manifold modelled on a real normed space `E`, let `𝒜` be a set of charts of its
maximal smooth atlas whose transition maps have positive Jacobian determinant, and let `b` be
an ordered basis of `E`. A differential form of top degree that vanishes off a compact set
covered by the domains of charts of `𝒜` is integrated by cutting it with a finite smooth
partition of unity subordinate to finitely many of these charts and adding the chart
integrals of the pieces.

## Main definitions

* `IsPositivelyOrientedChartSet 𝒜`: the charts of `𝒜` belong to the maximal atlas and their
  transition maps have positive Jacobian determinant.
* `FiniteChartPartition 𝒜 K`: finitely many charts of `𝒜` with a smooth partition of unity on
  `K` whose functions are supported in the corresponding chart domains.
* `finiteChartIntegral P b η`: the sum of the chart integrals of the localized forms.
* `orientedTopIntegral 𝒜 b η`: the common value of `finiteChartIntegral P b η` over all finite
  chart partitions `P` on a compact set off which `η` vanishes, and `0` if there is none.

## Main results

* `chartTopCoefficient_add`, `chartTopCoefficient_smul`, `chartTopCoefficient_fun_smul`,
  `chartTopIntegral_add`, `chartTopIntegral_smul`, `chartTopIntegral_finset_sum`: linearity of
  the integral in one chart.
* `exists_finiteChartPartition`: a compact set covered by chart domains of `𝒜` carries a
  finite chart partition, on a Hausdorff, sigma-compact, finite-dimensional manifold.
* `finiteChartIntegral_eq`: independence of the charts and of the partition.
* `orientedTopIntegral_eq_finiteChartIntegral`, `orientedTopIntegral_eq_chartTopIntegral`:
  the integral is computed by every admissible partition, and by a single chart when the
  form vanishes off a compact subset of its domain.
* `orientedTopIntegral_zero`, `orientedTopIntegral_smul`, `orientedTopIntegral_add`,
  `orientedTopIntegral_finset_sum`: linearity.
* `orientedTopIntegral_basis_of_det_pos`, `orientedTopIntegral_basis_of_det_neg`: dependence
  on the ordered basis.

## Implementation notes

A form that does not vanish off a compact set covered by the charts has the conventional
integral `0`; no meaning is claimed for that value. The index type of a finite chart
partition is fixed in `Type`, so that the existential in `orientedTopIntegral` is over one
universe.

## References

* John M. Lee, *Introduction to Riemannian Manifolds*, second edition, Appendix B.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

universe uE uH uM

namespace DifferentialGeometry

namespace DifferentialForm

/-! ## Linearity of the one-chart integral -/

section Linearity

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ}

/-- The coefficient is additive in the form. -/
theorem chartTopCoefficient_add (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin n) ℝ E)
    (η η' : DifferentialForm I M n) (z : E) :
    chartTopCoefficient e b (η + η') z =
      chartTopCoefficient e b η z + chartTopCoefficient e b η' z :=
  rfl

/-- The coefficient is homogeneous in the form. -/
theorem chartTopCoefficient_smul (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin n) ℝ E)
    (a : ℝ) (η : DifferentialForm I M n) (z : E) :
    chartTopCoefficient e b (a • η) z = a * chartTopCoefficient e b η z :=
  rfl

/-- The coefficient of a function multiple of a form. -/
theorem chartTopCoefficient_fun_smul (e : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin n) ℝ E) (u : C^∞⟮I, M; ℝ⟯) (η : DifferentialForm I M n) (z : E) :
    chartTopCoefficient e b (u • η) z = u (e.symm z) * chartTopCoefficient e b η z :=
  rfl

/-- The coefficient of a finite sum of forms. -/
private theorem chartTopCoefficient_finset_sum {κ : Type*} (s : Finset κ)
    (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin n) ℝ E)
    (η : κ → DifferentialForm I M n) (z : E) :
    chartTopCoefficient e b (∑ j ∈ s, η j) z = ∑ j ∈ s, chartTopCoefficient e b (η j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, chartTopCoefficient_add, ih]

variable [MeasurableSpace E] [BorelSpace E]

/-- The chart integral is additive on forms with integrable coefficients. -/
theorem chartTopIntegral_add (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin n) ℝ E)
    (η η' : DifferentialForm I M n)
    (h : IntegrableOn (chartTopCoefficient e b η) e.target b.addHaar)
    (h' : IntegrableOn (chartTopCoefficient e b η') e.target b.addHaar) :
    chartTopIntegral e b (η + η') = chartTopIntegral e b η + chartTopIntegral e b η' := by
  unfold chartTopIntegral
  rw [← integral_add h h']
  rfl

/-- The chart integral is homogeneous.  No integrability is needed. -/
theorem chartTopIntegral_smul (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin n) ℝ E)
    (a : ℝ) (η : DifferentialForm I M n) :
    chartTopIntegral e b (a • η) = a * chartTopIntegral e b η := by
  unfold chartTopIntegral
  rw [← integral_const_mul]
  rfl

/-- The chart integral of a finite sum of forms with integrable coefficients. -/
theorem chartTopIntegral_finset_sum {κ : Type*} (s : Finset κ) (e : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin n) ℝ E) (η : κ → DifferentialForm I M n)
    (h : ∀ j ∈ s, IntegrableOn (chartTopCoefficient e b (η j)) e.target b.addHaar) :
    chartTopIntegral e b (∑ j ∈ s, η j) = ∑ j ∈ s, chartTopIntegral e b (η j) := by
  unfold chartTopIntegral
  rw [← integral_finsetSum s h]
  exact integral_congr_ae (Eventually.of_forall fun z => chartTopCoefficient_finset_sum s e b η z)

end Linearity

/-! ## Pointwise identities for forms multiplied by smooth functions -/

section FunctionMultiples

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {m : ℕ}

/-- The value of a finite sum of forms. -/
private theorem finset_sum_apply {κ : Type*} (s : Finset κ)
    (η : κ → DifferentialForm 𝓘(ℝ, E) M m) (x : M) :
    (∑ j ∈ s, η j) x = ∑ j ∈ s, η j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Multiplication by a smooth function is additive. -/
private theorem fun_smul_add (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (η η' : DifferentialForm 𝓘(ℝ, E) M m) :
    u • (η + η') = u • η + u • η' :=
  ContMDiffSection.ext fun x => smul_add (u x) (η x) (η' x)

/-- Multiplication by a smooth function commutes with multiplication by a constant. -/
private theorem fun_smul_const_smul (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ)
    (η : DifferentialForm 𝓘(ℝ, E) M m) : u • (a • η) = a • (u • η) :=
  ContMDiffSection.ext fun x => smul_comm (u x) a (η x)

/-- Multiplications by two smooth functions commute. -/
private theorem fun_smul_fun_smul (u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (η : DifferentialForm 𝓘(ℝ, E) M m) : u • (v • η) = v • (u • η) :=
  ContMDiffSection.ext fun x => smul_comm (u x) (v x) (η x)

/-- Multiplication by a smooth function commutes with finite sums. -/
private theorem fun_smul_finset_sum {κ : Type*} (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s : Finset κ)
    (η : κ → DifferentialForm 𝓘(ℝ, E) M m) : u • ∑ j ∈ s, η j = ∑ j ∈ s, u • η j := by
  apply ContMDiffSection.ext
  intro x
  rw [finset_sum_apply]
  change u x • (∑ j ∈ s, η j) x = ∑ j ∈ s, u x • η j x
  rw [finset_sum_apply, Finset.smul_sum]

/-- A function multiple of a form vanishes where the form does. -/
private theorem fun_smul_apply_eq_zero (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (η : DifferentialForm 𝓘(ℝ, E) M m) {x : M} (h : η x = 0) : (u • η) x = 0 := by
  change u x • η x = 0
  rw [h, smul_zero]

/-- A function multiple of a form vanishes off the closed support of the function. -/
private theorem fun_smul_apply_eq_zero_of_notMem_tsupport (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (η : DifferentialForm 𝓘(ℝ, E) M m) {x : M} (h : x ∉ tsupport u) : (u • η) x = 0 := by
  change u x • η x = 0
  rw [image_eq_zero_of_notMem_tsupport h, zero_smul]

end FunctionMultiples

end DifferentialForm

/-! ## Finite chart partitions and the integral they define -/

section FiniteChart

open DifferentialForm (chartTopCoefficient chartTopIntegral differentialWedge exteriorDerivative)

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]

/-- A set of charts of the maximal smooth atlas any two of which are related by a transition
map with positive Jacobian determinant on the overlap of their domains.  The determinant is
that of the derivative as an endomorphism of the model space, so no basis enters.  No
covering condition is included. -/
def IsPositivelyOrientedChartSet (𝒜 : Set (OpenPartialHomeomorph M E)) : Prop :=
  𝒜 ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
    ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ x ∈ e.source ∩ e'.source,
      0 < (fderiv ℝ (e' ∘ e.symm) (e x)).det

/-- Finitely many charts from `𝒜` together with a smooth partition of unity on `K`, in
Mathlib's sense, whose `i`-th function has closed support inside the domain of the `i`-th
chart.  The functions are nonnegative, sum to one at every point of `K` and to at most one
everywhere; these are fields of `SmoothPartitionOfUnity`. -/
structure FiniteChartPartition (𝒜 : Set (OpenPartialHomeomorph M E)) (K : Set M) where
  /-- The finite index type. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The charts. -/
  chart : ι → OpenPartialHomeomorph M E
  /-- Every chart belongs to `𝒜`. -/
  chart_mem : ∀ i, chart i ∈ 𝒜
  /-- The partition of unity on `K`. -/
  ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M K
  /-- The closed support of each function lies in the domain of its chart. -/
  tsupport_subset : ∀ i, tsupport (ρ i) ⊆ (chart i).source

attribute [instance] FiniteChartPartition.fintype

/-- On a Hausdorff, sigma-compact, finite-dimensional manifold every compact set covered by
the domains of charts from `𝒜` carries a finite chart partition with charts from `𝒜`. -/
theorem exists_finiteChartPartition [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {𝒜 : Set (OpenPartialHomeomorph M E)} {K : Set M}
    (hK : IsCompact K) (hcov : ∀ x ∈ K, ∃ e ∈ 𝒜, x ∈ e.source) :
    Nonempty (FiniteChartPartition 𝒜 K) := by
  choose c hc𝒜 hcs using fun x : K => hcov x x.2
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => (c ⟨x, hx⟩).source)
    fun x hx => (c ⟨x, hx⟩).open_source.mem_nhds (hcs ⟨x, hx⟩)
  let ch : Fin t.card → OpenPartialHomeomorph M E := fun i => c (t.equivFin.symm i).1
  have hU : K ⊆ ⋃ i, (ch i).source := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨t.equivFin ⟨y, hy⟩, ?_⟩
    change x ∈ (c (t.equivFin.symm (t.equivFin ⟨y, hy⟩)).1).source
    rw [Equiv.symm_apply_apply]
    exact hxy
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun i => (ch i).source) (fun i => (ch i).open_source) hU
  exact ⟨{ ι := Fin t.card, chart := ch, chart_mem := fun i => hc𝒜 _, ρ := ρ,
           tsupport_subset := hρ }⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace E] [BorelSpace E]
  {𝒜 : Set (OpenPartialHomeomorph M E)} {K K' : Set M} {m : ℕ}

/-- The integral of a form of top degree computed from a finite chart partition: the sum
over the charts of the chart integrals of the localized forms `ρ i • η`. -/
def finiteChartIntegral (P : FiniteChartPartition 𝒜 K) (b : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) : ℝ :=
  ∑ i, chartTopIntegral (P.chart i) b (P.ρ i • η)

/-- The integration normalization: each summand is the integral over the chart target,
against the Haar measure of the basis, of the coefficient of the localized form. -/
theorem finiteChartIntegral_eq_sum_setIntegral (P : FiniteChartPartition 𝒜 K)
    (b : Module.Basis (Fin m) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M m) :
    finiteChartIntegral P b η =
      ∑ i, ∫ z in (P.chart i).target,
        chartTopCoefficient (P.chart i) b (P.ρ i • η) z ∂b.addHaar :=
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The localized form `ρ i • η` vanishes off the part of `K` in the closed support of
`ρ i`. -/
private theorem FiniteChartPartition.smul_apply_eq_zero (P : FiniteChartPartition 𝒜 K)
    (η : DifferentialForm 𝓘(ℝ, E) M m) (hη : ∀ x, x ∉ K → η x = 0) (i : P.ι) {x : M}
    (hx : x ∉ K ∩ tsupport (P.ρ i)) : (P.ρ i • η) x = 0 := by
  by_cases hxK : x ∈ K
  · exact DifferentialForm.fun_smul_apply_eq_zero_of_notMem_tsupport (P.ρ i) η
      fun h => hx ⟨hxK, h⟩
  · exact DifferentialForm.fun_smul_apply_eq_zero (P.ρ i) η (hη x hxK)

/-- Each localized coefficient is integrable when the form vanishes off the compact set. -/
theorem FiniteChartPartition.integrableOn_chartTopCoefficient
    (h𝒜 : 𝒜 ⊆ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (P : FiniteChartPartition 𝒜 K)
    (b : Module.Basis (Fin m) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K)
    (hη : ∀ x, x ∉ K → η x = 0) (i : P.ι) :
    IntegrableOn (chartTopCoefficient (P.chart i) b (P.ρ i • η)) (P.chart i).target b.addHaar :=
  DifferentialForm.integrableOn_chartTopCoefficient_of_mem_maximalAtlas (h𝒜 (P.chart_mem i)) b
    (P.ρ i • η) (fun _ hx => P.tsupport_subset i hx.2)
    (fun _ hx => P.smul_apply_eq_zero η hη i hx) (hK.inter_right (isClosed_tsupport _))

/-- A form vanishing off `K` is, in any chart, the sum of its pieces `ρ i • γ` for a finite
chart partition on `K`, as soon as the coefficients of the pieces are integrable. -/
private theorem FiniteChartPartition.chartTopIntegral_eq_sum (P : FiniteChartPartition 𝒜 K)
    (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin m) ℝ E)
    (γ : DifferentialForm 𝓘(ℝ, E) M m) (hγ : ∀ x, x ∉ K → γ x = 0)
    (hint : ∀ i, IntegrableOn (chartTopCoefficient e b (P.ρ i • γ)) e.target b.addHaar) :
    chartTopIntegral e b γ = ∑ i, chartTopIntegral e b (P.ρ i • γ) := by
  unfold chartTopIntegral
  rw [← integral_finsetSum Finset.univ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change chartTopCoefficient e b γ z = ∑ i, chartTopCoefficient e b (P.ρ i • γ) z
  simp only [DifferentialForm.chartTopCoefficient_fun_smul]
  rw [← Finset.sum_mul]
  by_cases hz : e.symm z ∈ K
  · rw [← finsum_eq_sum_of_fintype, P.ρ.sum_eq_one hz, one_mul]
  · rw [DifferentialForm.chartTopCoefficient_eq_zero e b γ (hγ _ hz), mul_zero]

/-- INDEPENDENCE of the charts and of the partition.  Two finite chart partitions, possibly
on different compact sets, give the same value on a form vanishing off both sets. -/
theorem finiteChartIntegral_eq (h𝒜 : IsPositivelyOrientedChartSet 𝒜)
    (P : FiniteChartPartition 𝒜 K) (Q : FiniteChartPartition 𝒜 K')
    (b : Module.Basis (Fin m) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M m)
    (hK : IsCompact K) (hK' : IsCompact K') (hη : ∀ x, x ∉ K → η x = 0)
    (hη' : ∀ x, x ∉ K' → η x = 0) :
    finiteChartIntegral P b η = finiteChartIntegral Q b η := by
  have hcut : ∀ {L L' : Set M} (R : FiniteChartPartition 𝒜 L) (S : FiniteChartPartition 𝒜 L'),
      IsCompact L → (∀ x, x ∉ L → η x = 0) → (∀ x, x ∉ L' → η x = 0) → ∀ i,
      chartTopIntegral (R.chart i) b (R.ρ i • η) =
        ∑ j, chartTopIntegral (R.chart i) b (S.ρ j • (R.ρ i • η)) := by
    intro L L' R S hL h h' i
    refine S.chartTopIntegral_eq_sum (R.chart i) b (R.ρ i • η)
      (fun x hx => DifferentialForm.fun_smul_apply_eq_zero _ _ (h' x hx)) fun j => ?_
    refine DifferentialForm.integrableOn_chartTopCoefficient_of_mem_maximalAtlas
      (h𝒜.1 (R.chart_mem i)) b _ (K := L ∩ tsupport (R.ρ i))
      (fun _ hx => R.tsupport_subset i hx.2) (fun x hx => ?_)
      (hL.inter_right (isClosed_tsupport _))
    exact DifferentialForm.fun_smul_apply_eq_zero _ _ (R.smul_apply_eq_zero η h i hx)
  unfold finiteChartIntegral
  calc ∑ i, chartTopIntegral (P.chart i) b (P.ρ i • η)
      = ∑ i, ∑ j, chartTopIntegral (P.chart i) b (Q.ρ j • (P.ρ i • η)) :=
        Finset.sum_congr rfl fun i _ => hcut P Q hK hη hη' i
    _ = ∑ i, ∑ j, chartTopIntegral (Q.chart j) b (P.ρ i • (Q.ρ j • η)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [DifferentialForm.fun_smul_fun_smul (Q.ρ j) (P.ρ i) η]
        refine DifferentialForm.chartTopIntegral_eq_of_mem_maximalAtlas_of_det_pos
          (h𝒜.1 (P.chart_mem i)) (h𝒜.1 (Q.chart_mem j)) b _
          (K := tsupport (P.ρ i) ∩ tsupport (Q.ρ j))
          (fun _ hx => ⟨P.tsupport_subset i hx.1, Q.tsupport_subset j hx.2⟩)
          (fun x hx => ?_)
          (fun x hx => h𝒜.2 _ (P.chart_mem i) _ (Q.chart_mem j) x
            ⟨P.tsupport_subset i hx.1, Q.tsupport_subset j hx.2⟩)
        by_cases hxP : x ∈ tsupport (P.ρ i)
        · exact DifferentialForm.fun_smul_apply_eq_zero _ _
            (DifferentialForm.fun_smul_apply_eq_zero_of_notMem_tsupport _ _
              fun h => hx ⟨hxP, h⟩)
        · exact DifferentialForm.fun_smul_apply_eq_zero_of_notMem_tsupport _ _ hxP
    _ = ∑ j, ∑ i, chartTopIntegral (Q.chart j) b (P.ρ i • (Q.ρ j • η)) := Finset.sum_comm
    _ = ∑ j, chartTopIntegral (Q.chart j) b (Q.ρ j • η) :=
        Finset.sum_congr rfl fun j _ => (hcut Q P hK' hη' hη j).symm

open Classical in
/-- The integral over `M` of a form of top degree, relative to the charts `𝒜` and the
ordered basis `b`: the value given by any finite chart partition on a compact set off which
the form vanishes; `0` when there is none (in particular when the form does not have
compact support covered by `𝒜`). -/
def orientedTopIntegral (𝒜 : Set (OpenPartialHomeomorph M E)) (b : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) : ℝ :=
  if h : ∃ (K : Set M) (_ : FiniteChartPartition 𝒜 K), IsCompact K ∧ ∀ x, x ∉ K → η x = 0 then
    finiteChartIntegral h.choose_spec.choose b η
  else 0

/-- The defining law: the value is computed by every admissible finite chart partition. -/
theorem orientedTopIntegral_eq_finiteChartIntegral (h𝒜 : IsPositivelyOrientedChartSet 𝒜)
    (P : FiniteChartPartition 𝒜 K) (b : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K) (hη : ∀ x, x ∉ K → η x = 0) :
    orientedTopIntegral 𝒜 b η = finiteChartIntegral P b η := by
  have h : ∃ (K : Set M) (_ : FiniteChartPartition 𝒜 K), IsCompact K ∧ ∀ x, x ∉ K → η x = 0 :=
    ⟨K, P, hK, hη⟩
  unfold orientedTopIntegral
  rw [dite_eq_left h]
  exact finiteChartIntegral_eq h𝒜 _ P b η h.choose_spec.choose_spec.1 hK
    h.choose_spec.choose_spec.2 hη

/-- The conventional value when no admissible partition exists. -/
theorem orientedTopIntegral_of_not_exists (b : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m)
    (h : ¬∃ (K : Set M) (_ : FiniteChartPartition 𝒜 K),
      IsCompact K ∧ ∀ x, x ∉ K → η x = 0) :
    orientedTopIntegral 𝒜 b η = 0 := by
  unfold orientedTopIntegral
  rw [dite_eq_right h]

/-- A form vanishing off a compact subset of one chart domain: the integral is the chart
integral. -/
theorem orientedTopIntegral_eq_chartTopIntegral [T2Space M] [SigmaCompactSpace M]
    (h𝒜 : IsPositivelyOrientedChartSet 𝒜) {e : OpenPartialHomeomorph M E} (he : e ∈ 𝒜)
    (b : Module.Basis (Fin m) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K)
    (hKs : K ⊆ e.source) (hη : ∀ x, x ∉ K → η x = 0) :
    orientedTopIntegral 𝒜 b η = chartTopIntegral e b η := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  obtain ⟨P⟩ := exists_finiteChartPartition hK fun x hx => ⟨e, he, hKs hx⟩
  rw [orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b η hK hη]
  have hint : ∀ i, IntegrableOn (chartTopCoefficient e b (P.ρ i • η)) e.target b.addHaar :=
    fun i => DifferentialForm.integrableOn_chartTopCoefficient_of_mem_maximalAtlas (h𝒜.1 he) b _
      hKs (fun x hx => DifferentialForm.fun_smul_apply_eq_zero _ _ (hη x hx)) hK
  rw [P.chartTopIntegral_eq_sum e b η hη hint]
  unfold finiteChartIntegral
  refine Finset.sum_congr rfl fun i _ => ?_
  exact DifferentialForm.chartTopIntegral_eq_of_mem_maximalAtlas_of_det_pos
    (h𝒜.1 (P.chart_mem i)) (h𝒜.1 he) b _ (K := K ∩ tsupport (P.ρ i))
    (fun _ hx => ⟨P.tsupport_subset i hx.2, hKs hx.1⟩)
    (fun _ hx => P.smul_apply_eq_zero η hη i hx)
    (fun x hx => h𝒜.2 _ (P.chart_mem i) _ he x ⟨P.tsupport_subset i hx.2, hKs hx.1⟩)

/-- The integral of the zero form is zero. -/
theorem orientedTopIntegral_zero (b : Module.Basis (Fin m) ℝ E) :
    orientedTopIntegral 𝒜 b (0 : DifferentialForm 𝓘(ℝ, E) M m) = 0 := by
  unfold orientedTopIntegral
  split_ifs with h
  · unfold finiteChartIntegral
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold chartTopIntegral
    refine setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_
    exact DifferentialForm.chartTopCoefficient_eq_zero _ b _
      (DifferentialForm.fun_smul_apply_eq_zero _ _ rfl)
  · rfl

/-- The integral is homogeneous in the form. -/
theorem orientedTopIntegral_smul (h𝒜 : IsPositivelyOrientedChartSet 𝒜)
    (b : Module.Basis (Fin m) ℝ E) (a : ℝ) (η : DifferentialForm 𝓘(ℝ, E) M m) :
    orientedTopIntegral 𝒜 b (a • η) = a * orientedTopIntegral 𝒜 b η := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_mul]
    exact orientedTopIntegral_zero b
  by_cases h : ∃ (L : Set M) (_ : FiniteChartPartition 𝒜 L), IsCompact L ∧ ∀ x, x ∉ L → η x = 0
  · obtain ⟨L, P, hL, hη⟩ := h
    have hη' : ∀ x, x ∉ L → (a • η) x = 0 := fun x hx => by
      rw [DifferentialForm.smul_apply, hη x hx, smul_zero]
    rw [orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b η hL hη,
      orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b (a • η) hL hη']
    unfold finiteChartIntegral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DifferentialForm.fun_smul_const_smul, DifferentialForm.chartTopIntegral_smul]
  · have h' : ¬∃ (L : Set M) (_ : FiniteChartPartition 𝒜 L),
        IsCompact L ∧ ∀ x, x ∉ L → (a • η) x = 0 := by
      rintro ⟨L, P, hL, hη⟩
      refine h ⟨L, P, hL, fun x hx => ?_⟩
      have hax : a • η x = 0 := hη x hx
      rw [← inv_smul_smul₀ ha (η x), hax, smul_zero]
    rw [orientedTopIntegral_of_not_exists b η h, orientedTopIntegral_of_not_exists b (a • η) h',
      mul_zero]

/-- The integral is additive on two forms vanishing off compact sets whose union is covered by
the charts. -/
theorem orientedTopIntegral_add [T2Space M] [SigmaCompactSpace M]
    (h𝒜 : IsPositivelyOrientedChartSet 𝒜) (b : Module.Basis (Fin m) ℝ E)
    (η η' : DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K) (hK' : IsCompact K')
    (hcov : ∀ x ∈ K ∪ K', ∃ e ∈ 𝒜, x ∈ e.source) (hη : ∀ x, x ∉ K → η x = 0)
    (hη' : ∀ x, x ∉ K' → η' x = 0) :
    orientedTopIntegral 𝒜 b (η + η') = orientedTopIntegral 𝒜 b η + orientedTopIntegral 𝒜 b η' := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  obtain ⟨P⟩ := exists_finiteChartPartition (hK.union hK') hcov
  have h1 : ∀ x, x ∉ K ∪ K' → η x = 0 := fun x hx => hη x fun h => hx (Or.inl h)
  have h2 : ∀ x, x ∉ K ∪ K' → η' x = 0 := fun x hx => hη' x fun h => hx (Or.inr h)
  have h3 : ∀ x, x ∉ K ∪ K' → (η + η') x = 0 := fun x hx => by
    rw [DifferentialForm.add_apply, h1 x hx, h2 x hx, add_zero]
  rw [orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b η (hK.union hK') h1,
    orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b η' (hK.union hK') h2,
    orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b (η + η') (hK.union hK') h3]
  unfold finiteChartIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DifferentialForm.fun_smul_add]
  exact DifferentialForm.chartTopIntegral_add _ b _ _
    (P.integrableOn_chartTopCoefficient h𝒜.1 b η (hK.union hK') h1 i)
    (P.integrableOn_chartTopCoefficient h𝒜.1 b η' (hK.union hK') h2 i)

/-- The integral of a finite sum of forms vanishing off one compact set covered by the charts. -/
theorem orientedTopIntegral_finset_sum [T2Space M] [SigmaCompactSpace M]
    (h𝒜 : IsPositivelyOrientedChartSet 𝒜) (b : Module.Basis (Fin m) ℝ E) {κ : Type*}
    (s : Finset κ) (η : κ → DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K)
    (hcov : ∀ x ∈ K, ∃ e ∈ 𝒜, x ∈ e.source) (hη : ∀ j ∈ s, ∀ x, x ∉ K → η j x = 0) :
    orientedTopIntegral 𝒜 b (∑ j ∈ s, η j) = ∑ j ∈ s, orientedTopIntegral 𝒜 b (η j) := by
  have hfd : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  obtain ⟨P⟩ := exists_finiteChartPartition hK hcov
  have hsum : ∀ x, x ∉ K → (∑ j ∈ s, η j) x = 0 := fun x hx => by
    rw [DifferentialForm.finset_sum_apply]
    exact Finset.sum_eq_zero fun j hj => hη j hj x hx
  rw [orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b _ hK hsum,
    Finset.sum_congr rfl fun j hj =>
      orientedTopIntegral_eq_finiteChartIntegral h𝒜 P b (η j) hK (hη j hj)]
  unfold finiteChartIntegral
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DifferentialForm.fun_smul_finset_sum]
  exact DifferentialForm.chartTopIntegral_finset_sum s _ b _
    fun j hj => P.integrableOn_chartTopCoefficient h𝒜.1 b (η j) hK (hη j hj) i

/-- Dependence on the ordered basis: unchanged when the change of basis has positive
determinant. -/
theorem orientedTopIntegral_basis_of_det_pos (b b' : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) (h : 0 < b.det b') :
    orientedTopIntegral 𝒜 b' η = orientedTopIntegral 𝒜 b η := by
  unfold orientedTopIntegral
  split_ifs with hex
  · unfold finiteChartIntegral
    exact Finset.sum_congr rfl fun i _ =>
      DifferentialForm.chartTopIntegral_basis_of_det_pos _ b b' _ h
  · rfl

/-- Dependence on the ordered basis: the sign changes when the determinant is negative. -/
theorem orientedTopIntegral_basis_of_det_neg (b b' : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) (h : b.det b' < 0) :
    orientedTopIntegral 𝒜 b' η = -orientedTopIntegral 𝒜 b η := by
  unfold orientedTopIntegral
  split_ifs with hex
  · unfold finiteChartIntegral
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      DifferentialForm.chartTopIntegral_basis_of_det_neg _ b b' _ h
  · exact neg_zero.symm

end FiniteChart

end DifferentialGeometry
