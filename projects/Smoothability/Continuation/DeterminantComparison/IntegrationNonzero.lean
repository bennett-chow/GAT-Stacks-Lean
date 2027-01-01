import Continuation.DeterminantComparison.Integration.SimplexIntegral
import Continuation.DeterminantComparison.Tensor.ModelForms

/-! # A nonzero consumer of the actual integration and de Rham maps

The original constant-one smooth zero-form on the real line integrates to one on every
smooth zero-simplex. Its image under the original integration-induced `deRhamHom` is
nonzero. The two small generic donor lemmas below use no star-shaped or cup-product
infrastructure.
-/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open MeasureTheory CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-- `Δ⁰` is a point carrying the Dirac mass: the integral of a model `0`-form over the
standard `0`-simplex is its value at the point. -/
theorem integralStd_zero (η : (Fin 0 → ℝ) → (Fin 0 → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) :
    integralStd η = η 0 (stdBasis 0) := by
  have hΔ : stdSimplexAff 0 = Set.univ := Set.eq_univ_of_forall fun x =>
    show (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 from ⟨fun i => i.elim0, by simp⟩
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [measureReal_def, volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
      ENNReal.toReal_one]
  unfold integralStd
  rw [hΔ, Measure.restrict_univ, integral_unique, hvol, one_smul]
  exact congrArg (fun x => η x (stdBasis 0)) (Subsingleton.elim _ _)

section ZeroCohomology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem cup_homologyι (k : ℕ) (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k (α : SmoothCochain I M k) := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree zero, a cocycle with zero class is zero (there are no coboundaries). -/
theorem smoothCocycleClass_zero_eq_zero (α : (smoothCoboundary (I := I) (M := M) 0).ker)
    (h : smoothCocycleClass 0 α = 0) : (α : SmoothCochain I M 0) = 0 := by
  let C := smoothCochainComplex I M
  have h' : smoothCocycleClass 0 α = smoothCocycleClass 0 0 := by
    rw [h, LinearMap.map_zero]
  have h1 : C.pOpcycles 0 (α : SmoothCochain I M 0) =
      C.pOpcycles 0 ((0 : (smoothCoboundary (I := I) (M := M) 0).ker) :
        SmoothCochain I M 0) := by
    rw [← cup_homologyι, ← cup_homologyι, h']
  have h2 := (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).1 h1
  change (α : SmoothCochain I M 0) - _ ∈
    (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range at h2
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h2
  have h3 : (α : SmoothCochain I M 0) -
      ((0 : (smoothCoboundary (I := I) (M := M) 0).ker) : SmoothCochain I M 0) = 0 := h2
  rw [ZeroMemClass.coe_zero, sub_zero] at h3
  exact h3

end ZeroCohomology
end IndexTheory.DeRham

namespace Smoothability.DeterminantComparison.NonzeroConsumer
open IndexTheory.DeRham

/-- The ordinary constant-one real zero-form, on the original smooth section carrier. -/
def oneZeroForm : DifferentialForm 𝓘(ℝ, ℝ) ℝ 0 :=
  ofContDiff (fun _ : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ))
    contDiff_const

/-- A concrete actual smooth zero-simplex at the origin of the real line. -/
def originSimplex : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 0 :=
  SmoothSimplex.ofContMDiff (fun _ : Fin 0 → ℝ => (0 : ℝ)) contMDiff_const

/-- The constant-one zero-form is closed for the actual exterior derivative. -/
theorem oneZeroForm_closed : exteriorDerivative oneZeroForm = 0 := by
  apply ContMDiffSection.ext
  intro x
  change exteriorDerivative
      (ofContDiff (fun _ : ℝ =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ)) contDiff_const) x = 0
  rw [exteriorDerivative_ofContDiff_apply]
  rw [extDeriv, fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℝ ℝ)

/-- Actual integration of the constant-one form gives one on every zero-simplex. -/
theorem integralSimplex_oneZeroForm (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 0) :
    integralSimplex oneZeroForm σ = 1 := by
  unfold integralSimplex
  rw [integralStd_zero]
  rfl

/-- A concrete nonzero value of the original integration cochain map. -/
theorem deRhamCochainMap_oneZeroForm_origin :
    deRhamCochainMap 0 oneZeroForm originSimplex = 1 :=
  integralSimplex_oneZeroForm originSimplex

/-- The original de Rham homomorphism sends the constant-one class to a nonzero actual
smooth singular degree-zero class. No cohomology-isomorphism premise is used. -/
theorem deRhamHom_oneZeroForm_ne_zero :
    deRhamHom (I := 𝓘(ℝ, ℝ)) (M := ℝ) 0
      (closedFormToDeRham 0 ⟨oneZeroForm, LinearMap.mem_ker.2 oneZeroForm_closed⟩) ≠ 0 := by
  rw [deRhamHom_mk 0 oneZeroForm oneZeroForm_closed]
  intro h
  have hc := smoothCocycleClass_zero_eq_zero _ h
  have he := congrFun hc originSimplex
  change integralSimplex oneZeroForm originSimplex = 0 at he
  rw [integralSimplex_oneZeroForm] at he
  exact one_ne_zero he

/-- The source class is itself nonzero in the original de Rham cohomology. -/
theorem closedFormToDeRham_oneZeroForm_ne_zero :
    closedFormToDeRham 0 ⟨oneZeroForm, LinearMap.mem_ker.2 oneZeroForm_closed⟩ ≠ 0 := by
  intro h
  apply deRhamHom_oneZeroForm_ne_zero
  rw [h, map_zero]

/-- In particular the original integration-induced degree-zero map is not the zero map. -/
theorem deRhamHom_zero_degree_ne_zero :
    deRhamHom (I := 𝓘(ℝ, ℝ)) (M := ℝ) 0 ≠ 0 := by
  intro h
  apply deRhamHom_oneZeroForm_ne_zero
  rw [h, LinearMap.zero_apply]

end Smoothability.DeterminantComparison.NonzeroConsumer
