/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Integration.FiniteChartStokes
import RicciFlow.Analysis.Complex.CanonicalRealTangentJ
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The integral of a top-degree form on a complex manifold

Let `M` be a complex manifold modelled on a complex normed space `E`, with its original
topology and charts. The real scalar structure of `E` is the restriction of the complex one
(Mathlib's instance `NormedSpace.complexToReal`), and the real manifold structure of `M` is
`ComplexManifold.realIsManifold`. The holomorphic charts of `M` have transition maps with
positive real Jacobian determinant, so the finite-chart integral of
`RicciFlow.Analysis.Integration.FiniteChartTopFormIntegral` applies to them.

## Main definitions

* `ComplexManifold.complexRealBasis c`: the real basis `c 0, I • c 0, c 1, I • c 1, …`
  induced by a complex basis `c`.
* `ComplexManifold.IsComplexOriented b`: the real basis `b` has positive determinant relative
  to the real basis induced by a complex basis.
* `ComplexManifold.topIntegral b η`: the integral over `M` of a form `η` of top real degree,
  computed with holomorphic charts.

## Main results

* `ComplexManifold.fderiv_coordChange_det_pos`,
  `ComplexManifold.isPositivelyOrientedChartSet_maximalAtlas`: the orientation law for
  holomorphic transition maps.
* `ComplexManifold.chartTopIntegral_eq_of_mem_maximalAtlas`: change of variables between two
  holomorphic charts.
* `ComplexManifold.complexRealBasis_det_pos`, `ComplexManifold.IsComplexOriented.det_pos`:
  complex bases induce real bases of one orientation.
* `ComplexManifold.topIntegral_eq_finiteChartIntegral`,
  `ComplexManifold.topIntegral_eq_chartTopIntegral`: the integral is computed by every finite
  family of holomorphic charts with a subordinate partition of unity, and by one chart.
* `ComplexManifold.topIntegral_exteriorDerivative_eq_zero`: Stokes' theorem.
* `ComplexManifold.topIntegral_differentialWedge_eq_neg`: weighted integration by parts.

## Implementation notes

The real manifold structure is a local instance given by a private theorem, as in
`RicciFlow.Analysis.Complex.CanonicalRealTangentJ`. A form without compact support has the
conventional integral `0`.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

universe uE uH uM

/-! ## The original complex manifold -/

namespace ComplexManifold

open DifferentialGeometry IsManifold
open DifferentialGeometry.DifferentialForm (chartTopCoefficient chartTopIntegral differentialWedge
  exteriorDerivative)

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- as in the accepted leaf: the real manifold structure as a local instance
private theorem realSmooth : IsManifold 𝓘(ℝ, E) ∞ M := realIsManifold
attribute [local instance] realSmooth

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The transition map between two holomorphic charts is complex differentiable at the image
of every point of the overlap. -/
private theorem differentiableAt_coordChange {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M}
    (hx : x ∈ c.source ∩ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) := by
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ c' (c.symm (c x)) := by
    rw [c.left_inv hx.1]
    exact (contMDiffOn_of_mem_maximalAtlas hc').contMDiffAt (c'.open_source.mem_nhds hx.2)
  have h2 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ c.symm (c x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx.1))
  exact (contMDiffAt_iff_contDiffAt.mp (h1.comp (c x) h2)).differentiableAt (by simp)

-- The manifold hypothesis is part of the approved statement; this proof does not use it.
set_option linter.unusedSectionVars false in
/-- ORIENTATION LAW.  The transition map between two holomorphic charts has positive real
Jacobian determinant at every point of the overlap: its real derivative is the restriction of
scalars of a complex-linear automorphism, whose real determinant is the squared norm of the
complex one. -/
theorem fderiv_coordChange_det_pos {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {x : M}
    (hx : x ∈ c.source ∩ c'.source) : 0 < (fderiv ℝ (c' ∘ c.symm) (c x)).det := by
  have hφ := differentiableAt_coordChange hc hc' hx
  have hψ := differentiableAt_coordChange hc' hc ⟨hx.2, hx.1⟩
  have hdet : (fderiv ℝ (c' ∘ c.symm) (c x)).det =
      Complex.normSq (LinearMap.det ((fderiv ℂ (c' ∘ c.symm) (c x) : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by
    rw [hφ.fderiv_restrictScalars ℝ]
    change LinearMap.det
      (((fderiv ℂ (c' ∘ c.symm) (c x) : E →L[ℂ] E) : E →ₗ[ℂ] E).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  have hne : (fderiv ℝ (c' ∘ c.symm) (c x)).det ≠ 0 := by
    have himg : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx.1)
    have hφR : DifferentiableAt ℝ (c' ∘ c.symm) (c x) := hφ.restrictScalars ℝ
    have hψR : DifferentiableAt ℝ (c ∘ c'.symm) ((c' ∘ c.symm) (c x)) := by
      rw [himg]
      exact hψ.restrictScalars ℝ
    have hid : (c ∘ c'.symm) ∘ (c' ∘ c.symm) =ᶠ[𝓝 (c x)] id := by
      have hmem : c x ∈ c.target ∩ c.symm ⁻¹' c'.source := by
        refine ⟨c.map_source hx.1, ?_⟩
        change c.symm (c x) ∈ c'.source
        rw [c.left_inv hx.1]
        exact hx.2
      filter_upwards [(c.isOpen_inter_preimage_symm c'.open_source).mem_nhds hmem] with y hy
      change c (c'.symm (c' (c.symm y))) = y
      rw [c'.left_inv hy.2, c.right_inv hy.1]
    have hcomp := fderiv_comp (c x) hψR hφR
    rw [hid.fderiv_eq, fderiv_id] at hcomp
    have hone : (1 : ℝ) = (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) (c x))).det *
        (fderiv ℝ (c' ∘ c.symm) (c x)).det :=
      calc (1 : ℝ) = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) := LinearMap.det_id.symm
        _ = LinearMap.det (((fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) (c x))).comp
              (fderiv ℝ (c' ∘ c.symm) (c x)) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
            rw [← hcomp]
            rfl
        _ = _ := LinearMap.det_comp _ _
    intro h0
    rw [h0, mul_zero] at hone
    exact one_ne_zero hone
  rw [hdet]
  exact Complex.normSq_pos.mpr fun h0 => hne (by rw [hdet, h0, map_zero])

/-- The holomorphic charts are a positively oriented chart set of the underlying real
manifold. -/
theorem isPositivelyOrientedChartSet_maximalAtlas :
    IsPositivelyOrientedChartSet (maximalAtlas 𝓘(ℂ, E) ∞ M : Set (OpenPartialHomeomorph M E)) :=
  ⟨fun _ hc => maximalAtlas_real hc,
    fun _ hc _ hc' _ hx => fderiv_coordChange_det_pos hc hc' hx⟩

/-- OVERLAP CHANGE OF VARIABLES for two holomorphic charts, with no orientation hypothesis:
a form vanishing off a subset of the overlap has the same integral in both charts. -/
theorem chartTopIntegral_eq_of_mem_maximalAtlas [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {c c' : OpenPartialHomeomorph M E} (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M)
    (hc' : c' ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) (b : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) {K : Set M} (hK : K ⊆ c.source ∩ c'.source)
    (hη : ∀ x, x ∉ K → η x = 0) : chartTopIntegral c b η = chartTopIntegral c' b η :=
  DifferentialForm.chartTopIntegral_eq_of_mem_maximalAtlas_of_det_pos (maximalAtlas_real hc)
    (maximalAtlas_real hc') b η hK hη fun _ hx => fderiv_coordChange_det_pos hc hc' (hK hx)

/-! ### The canonical orientation of the model space -/

/-- The real basis `c 0, I • c 0, c 1, I • c 1, …` of the real restriction, induced by a
complex basis. -/
def complexRealBasis {n : ℕ} (c : Module.Basis (Fin n) ℂ E) : Module.Basis (Fin (n * 2)) ℝ E :=
  (Complex.basisOneI.smulTower' c).reindex finProdFinEquiv

/-- The vectors of the real basis induced by a complex basis. -/
theorem complexRealBasis_apply {n : ℕ} (c : Module.Basis (Fin n) ℂ E) (j : Fin n) (ε : Fin 2) :
    complexRealBasis c (finProdFinEquiv (j, ε)) = Complex.basisOneI ε • c j := by
  unfold complexRealBasis
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.smulTower'_apply]

/-- Any two complex bases induce real bases of the same orientation. -/
theorem complexRealBasis_det_pos {n : ℕ} (c c' : Module.Basis (Fin n) ℂ E) :
    0 < (complexRealBasis c).det (complexRealBasis c') := by
  let f : E →ₗ[ℂ] E := (c.equiv c' (Equiv.refl (Fin n))).toLinearMap
  have hf : ⇑(complexRealBasis c') = ⇑(f.restrictScalars ℝ) ∘ ⇑(complexRealBasis c) := by
    funext k
    obtain ⟨⟨j, ε⟩, rfl⟩ := finProdFinEquiv.surjective k
    change complexRealBasis c' (finProdFinEquiv (j, ε)) =
      f (complexRealBasis c (finProdFinEquiv (j, ε)))
    rw [complexRealBasis_apply, complexRealBasis_apply, map_smul]
    change _ = Complex.basisOneI ε • (c.equiv c' (Equiv.refl (Fin n))) (c j)
    rw [Module.Basis.equiv_apply]
    rfl
  have hfdet : LinearMap.det f ≠ 0 :=
    (LinearEquiv.isUnit_det' (c.equiv c' (Equiv.refl (Fin n)))).ne_zero
  rw [hf, Module.Basis.det_comp, Module.Basis.det_self, mul_one, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]
  exact Complex.normSq_pos.mpr hfdet

/-- A real basis is complex oriented when it has positive determinant relative to the real
basis induced by some, equivalently every, complex basis. -/
def IsComplexOriented {m : ℕ} (b : Module.Basis (Fin m) ℝ E) : Prop :=
  ∃ (n : ℕ) (h : n * 2 = m) (c : Module.Basis (Fin n) ℂ E),
    0 < ((complexRealBasis c).reindex (finCongr h)).det b

/-- The real basis induced by a complex basis is complex oriented. -/
theorem isComplexOriented_complexRealBasis {n : ℕ} (c : Module.Basis (Fin n) ℂ E) :
    IsComplexOriented (complexRealBasis c) := by
  refine ⟨n, rfl, c, ?_⟩
  rw [Module.Basis.det_reindex]
  exact (complexRealBasis_det_pos c c)

/-- Two complex-oriented real bases have positive relative determinant. -/
theorem IsComplexOriented.det_pos {m : ℕ} {b b' : Module.Basis (Fin m) ℝ E}
    (hb : IsComplexOriented b) (hb' : IsComplexOriented b') : 0 < b.det b' := by
  obtain ⟨n, h, c, hc⟩ := hb
  obtain ⟨n', h', c', hc'⟩ := hb'
  obtain rfl : n = n' := by omega
  subst h
  rw [Module.Basis.det_reindex] at hc hc'
  have hc1 : 0 < (complexRealBasis c).det b := hc
  have hc1' : 0 < (complexRealBasis c').det b' := hc'
  have h1 : b.det (complexRealBasis c) * (complexRealBasis c).det b = 1 := by
    rw [Module.Basis.det_mul_det, Module.Basis.det_self]
  have h2 : 0 < b.det (complexRealBasis c) :=
    (mul_pos_iff_of_pos_right hc1).mp (by rw [h1]; exact one_pos)
  rw [← Module.Basis.det_mul_det b (complexRealBasis c) b',
    ← Module.Basis.det_mul_det (complexRealBasis c) (complexRealBasis c') b']
  exact mul_pos h2 (mul_pos (complexRealBasis_det_pos c c') hc1')

/-- A real basis of the real restriction has an even number of elements, twice the complex
dimension.  With `m = k + 1` this gives complex dimension at least one. -/
theorem two_mul_finrank_eq_of_basis {m : ℕ} (b : Module.Basis (Fin m) ℝ E) :
    2 * Module.finrank ℂ E = m :=
  (finrank_real_of_complex E).symm.trans
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin m))

/-- Normalization on the complex line: the Haar measure of the basis `1, I` is Lebesgue
measure. -/
theorem addHaar_basisOneI : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
  rw [← Complex.toBasis_orthonormalBasisOneI]
  exact Complex.orthonormalBasisOneI.addHaar_eq_volume

/-! ### The integral of a form of top degree on the complex manifold -/

variable [MeasurableSpace E] [BorelSpace E] {m n : ℕ} {K K' : Set M}

/-- The integral over the complex manifold `M`, with respect to the ordered real basis `b` of
the model, of a form of top real degree on the underlying real manifold: the value given by
any finite family of holomorphic charts with a subordinate smooth partition of unity on a
compact set off which the form vanishes, and `0` if the form has no compact support. -/
def topIntegral (b : Module.Basis (Fin m) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M m) : ℝ :=
  orientedTopIntegral (maximalAtlas 𝓘(ℂ, E) ∞ M) b η

omit [MeasurableSpace E] [BorelSpace E] in
/-- A finite partition by holomorphic charts exists on every compact set. -/
theorem exists_finiteChartPartition_holomorphic [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (hK : IsCompact K) :
    Nonempty (FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K) :=
  exists_finiteChartPartition hK fun x _ =>
    ⟨chartAt E x, chart_mem_maximalAtlas x, mem_chart_source E x⟩

/-- INDEPENDENCE: every finite family of holomorphic charts with a subordinate partition of
unity on a compact set off which the form vanishes computes the integral. -/
theorem topIntegral_eq_finiteChartIntegral
    (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K) (b : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K) (hη : ∀ x, x ∉ K → η x = 0) :
    topIntegral b η = finiteChartIntegral P b η :=
  orientedTopIntegral_eq_finiteChartIntegral isPositivelyOrientedChartSet_maximalAtlas P b η hK hη

/-- In one holomorphic chart the integral is the chart integral. -/
theorem topIntegral_eq_chartTopIntegral [T2Space M] [SigmaCompactSpace M]
    {c : OpenPartialHomeomorph M E} (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M)
    (b : Module.Basis (Fin m) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K)
    (hKs : K ⊆ c.source) (hη : ∀ x, x ∉ K → η x = 0) :
    topIntegral b η = chartTopIntegral c b η :=
  orientedTopIntegral_eq_chartTopIntegral isPositivelyOrientedChartSet_maximalAtlas hc b η hK
    hKs hη

/-- The integral of the zero form is zero. -/
theorem topIntegral_zero (b : Module.Basis (Fin m) ℝ E) :
    topIntegral b (0 : DifferentialForm 𝓘(ℝ, E) M m) = 0 :=
  orientedTopIntegral_zero b

/-- The integral is homogeneous in the form. -/
theorem topIntegral_smul (b : Module.Basis (Fin m) ℝ E) (a : ℝ)
    (η : DifferentialForm 𝓘(ℝ, E) M m) : topIntegral b (a • η) = a * topIntegral b η :=
  orientedTopIntegral_smul isPositivelyOrientedChartSet_maximalAtlas b a η

/-- The integral is additive on two forms with compact support. -/
theorem topIntegral_add [T2Space M] [SigmaCompactSpace M] (b : Module.Basis (Fin m) ℝ E)
    (η η' : DifferentialForm 𝓘(ℝ, E) M m) (hK : IsCompact K) (hK' : IsCompact K')
    (hη : ∀ x, x ∉ K → η x = 0) (hη' : ∀ x, x ∉ K' → η' x = 0) :
    topIntegral b (η + η') = topIntegral b η + topIntegral b η' :=
  orientedTopIntegral_add isPositivelyOrientedChartSet_maximalAtlas b η η' hK hK'
    (fun x _ => ⟨chartAt E x, chart_mem_maximalAtlas x, mem_chart_source E x⟩) hη hη'

/-- The integral does not depend on the complex-oriented basis: this is the integral for the
canonical orientation of the complex manifold. -/
theorem topIntegral_eq_of_isComplexOriented {b b' : Module.Basis (Fin m) ℝ E}
    (hb : IsComplexOriented b) (hb' : IsComplexOriented b')
    (η : DifferentialForm 𝓘(ℝ, E) M m) : topIntegral b' η = topIntegral b η :=
  orientedTopIntegral_basis_of_det_pos b b' η (hb.det_pos hb')

/-- The opposite orientation changes the sign. -/
theorem topIntegral_basis_of_det_neg (b b' : Module.Basis (Fin m) ℝ E)
    (η : DifferentialForm 𝓘(ℝ, E) M m) (h : b.det b' < 0) :
    topIntegral b' η = -topIntegral b η :=
  orientedTopIntegral_basis_of_det_neg b b' η h

/-- GLOBAL STOKES on the complex manifold, which has no boundary: the integral of `dα`
vanishes for a smooth form `α` of real degree `n` with compact support.  The basis has
`n + 1` elements, so `n + 1` is twice the complex dimension and the complex dimension is at
least one. -/
theorem topIntegral_exteriorDerivative_eq_zero [T2Space M] [SigmaCompactSpace M]
    (b : Module.Basis (Fin (n + 1)) ℝ E) (α : DifferentialForm 𝓘(ℝ, E) M n)
    (hK : IsCompact K) (hα : ∀ x, x ∉ K → α x = 0) :
    topIntegral b (exteriorDerivative α) = 0 :=
  orientedTopIntegral_exteriorDerivative_eq_zero isPositivelyOrientedChartSet_maximalAtlas b α hK
    (fun x _ => ⟨chartAt E x, chart_mem_maximalAtlas x, mem_chart_source E x⟩) hα

/-- GLOBAL WEIGHTED INTEGRATION BY PARTS: `∫ du ∧ β = -∫ u • dβ` when only `u • β` has
compact support. -/
theorem topIntegral_differentialWedge_eq_neg [T2Space M] [SigmaCompactSpace M]
    (b : Module.Basis (Fin (n + 1)) ℝ E) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (β : DifferentialForm 𝓘(ℝ, E) M n) (hK : IsCompact K)
    (h : ∀ x, x ∉ K → (u • β) x = 0) :
    topIntegral b (differentialWedge u β) = -topIntegral b (u • exteriorDerivative β) :=
  orientedTopIntegral_differentialWedge_eq_neg isPositivelyOrientedChartSet_maximalAtlas b u β hK
    (fun x _ => ⟨chartAt E x, chart_mem_maximalAtlas x, mem_chart_source E x⟩) h

/-- The integral depends only on the form up to exact forms with compact support. -/
theorem topIntegral_add_exteriorDerivative [T2Space M] [SigmaCompactSpace M]
    (b : Module.Basis (Fin (n + 1)) ℝ E) (η : DifferentialForm 𝓘(ℝ, E) M (n + 1))
    (α : DifferentialForm 𝓘(ℝ, E) M n) (hK : IsCompact K) (hK' : IsCompact K')
    (hη : ∀ x, x ∉ K → η x = 0) (hα : ∀ x, x ∉ K' → α x = 0) :
    topIntegral b (η + exteriorDerivative α) = topIntegral b η := by
  have hdα : ∀ x, x ∉ K' → exteriorDerivative α x = 0 := fun x hx =>
    DifferentialForm.exteriorDerivative_eq_zero_of_eventually α
      (by filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hx] with p hp using hα p hp)
  rw [topIntegral_add b η (exteriorDerivative α) hK hK' hη hdα,
    topIntegral_exteriorDerivative_eq_zero b α hK' hα, add_zero]

end ComplexManifold
