import IndexTheory.DeRham.SimplexIntegral
import IndexTheory.DeRham.DeRhamStarShaped
import IndexTheory.DeRham.SmoothSingularHomotopy

/-! # The de Rham theorem for star-shaped open subsets of a normed space

For a star-shaped open subset `U` of a real normed space `E` (a boundaryless manifold with model
`𝓘(ℝ, E)`), the de Rham homomorphism `deRhamHom k : H^k_dR(U) → H^k_smooth(U; ℝ)`, induced by
integration over smooth singular simplices, is a linear isomorphism in every degree
(`deRhamHom_bijective_of_starConvex`, `deRhamHomEquivOfStarConvex`).

In positive degrees both sides vanish (Poincaré lemma on the de Rham side, the straight-line
contraction on the smooth singular side). In degree zero both sides are identified with `ℝ`, by
the value of a closed `0`-form at the centre and the value of a cocycle on the constant
`0`-simplex at the centre, and these identifications are intertwined by `deRhamHom 0` because the
integral over a `0`-simplex is evaluation at its point (`integralSimplex_zero`: `Δ⁰` is a point
carrying the Dirac mass).
-/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Integration over `0`-simplices -/

section ZeroSimplex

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The integral of a `0`-form over a smooth `0`-simplex (a point) is the value of the
corresponding function at that point. -/
theorem integralSimplex_zero (α : DifferentialForm I M 0) (σ : SmoothSimplex I M 0) :
    integralSimplex α σ = toFunction α (σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩) := by
  unfold integralSimplex
  rw [integralStd_zero]
  have h : σ.extension 0 = σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩ :=
    σ.extension_apply ⟨0, zero_mem_stdSimplexAff 0⟩
  simp only [pullbackModel]
  rw [h]
  exact congrArg (α (σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩)) (Subsingleton.elim _ _)

theorem deRhamCochainMap_zero_apply (α : DifferentialForm I M 0) (σ : SmoothSimplex I M 0) :
    deRhamCochainMap 0 α σ = toFunction α (σ.1 ⟨0, zero_mem_stdSimplexAff 0⟩) :=
  integralSimplex_zero α σ

end ZeroSimplex
/-! ### Star-shaped open subsets of a normed space -/

section StarShaped

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Degree zero: the de Rham homomorphism intertwines the identification of de Rham cohomology
with `ℝ` (value of a closed `0`-form at the centre `c`) with any identification of smooth
singular cohomology with `ℝ` given by the value of a cocycle on the constant `0`-simplex
at `c`. -/
theorem deRhamHom_zero_comm_of_equiv (U : TopologicalSpace.Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U)
    (eB : smoothSingularCohomology 𝓘(ℝ, E) U 0 ≃ₗ[ℝ] ℝ)
    (heB : ∀ β : (smoothCoboundary (I := 𝓘(ℝ, E)) (M := U) 0).ker,
      eB (smoothCocycleClass 0 β) = (β : SmoothCochain 𝓘(ℝ, E) U 0)
        (SmoothSimplex.ofContMDiff (fun _ => (⟨c, hcU⟩ : U)) contMDiff_const))
    (x : deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) 0) :
    eB (deRhamHom 0 x) = deRhamCohomologyZeroEquivOfStarConvex U hc hcU x := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 0 x
  rw [deRhamCohomologyZeroEquivOfStarConvex_closedFormToDeRham]
  change eB (deRhamToSmoothCohomology deRhamCochainMap deRhamCochainMap_exteriorDerivative 0
    (closedFormToDeRham 0 α)) = _
  rw [deRhamToSmoothCohomology_closedFormToDeRham, heB, deRhamCocycleMap_apply,
    deRhamCochainMap_zero_apply]
  rfl

theorem deRhamHom_zero_bijective_of_equiv (U : TopologicalSpace.Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U)
    (eB : smoothSingularCohomology 𝓘(ℝ, E) U 0 ≃ₗ[ℝ] ℝ)
    (heB : ∀ β : (smoothCoboundary (I := 𝓘(ℝ, E)) (M := U) 0).ker,
      eB (smoothCocycleClass 0 β) = (β : SmoothCochain 𝓘(ℝ, E) U 0)
        (SmoothSimplex.ofContMDiff (fun _ => (⟨c, hcU⟩ : U)) contMDiff_const)) :
    Function.Bijective (deRhamHom (I := 𝓘(ℝ, E)) (M := U) 0) := by
  have h : ⇑(deRhamHom (I := 𝓘(ℝ, E)) (M := U) 0) =
      eB.symm ∘ deRhamCohomologyZeroEquivOfStarConvex U hc hcU := by
    funext x
    apply eB.injective
    rw [Function.comp_apply, LinearEquiv.apply_symm_apply]
    exact deRhamHom_zero_comm_of_equiv U hc hcU eB heB x
  rw [h]
  exact eB.symm.bijective.comp (deRhamCohomologyZeroEquivOfStarConvex U hc hcU).bijective

/-- Positive degrees: on a star-shaped set de Rham cohomology vanishes, so the de Rham
homomorphism is bijective as soon as smooth singular cohomology vanishes too. -/
theorem deRhamHom_succ_bijective_of_subsingleton (U : TopologicalSpace.Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (k : ℕ)
    [Subsingleton (smoothSingularCohomology 𝓘(ℝ, E) U (k + 1))] :
    Function.Bijective (deRhamHom (I := 𝓘(ℝ, E)) (M := U) (k + 1)) := by
  have := subsingleton_deRhamCohomology_succ_of_starConvex U hc k
  exact ⟨fun x y _ => Subsingleton.elim x y, fun z => ⟨0, Subsingleton.elim _ _⟩⟩

end StarShaped
/-! ### The de Rham theorem on star-shaped open sets -/

section DeRhamTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Degree zero: the de Rham homomorphism intertwines the two identifications with `ℝ`
(value of a closed `0`-form at `c`, value of a cocycle on the constant `0`-simplex at `c`). -/
theorem smoothSingularCohomologyZeroEquivOfStarConvex_deRhamHom (U : TopologicalSpace.Opens E)
    {c : E} (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U)
    (x : deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) 0) :
    smoothSingularCohomologyZeroEquivOfStarConvex hc hcU (deRhamHom 0 x) =
      deRhamCohomologyZeroEquivOfStarConvex U hc hcU x :=
  deRhamHom_zero_comm_of_equiv U hc hcU _
    (fun β => smoothSingularCohomologyZeroEquivOfContraction_smoothCocycleClass
      (contMDiff_starContraction hc) (starContraction_zero hc hcU) (starContraction_one hc) β) x

/-- **De Rham theorem for star-shaped open sets**: the de Rham homomorphism is bijective in
every degree. -/
theorem deRhamHom_bijective_of_starConvex (U : TopologicalSpace.Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) (k : ℕ) :
    Function.Bijective (deRhamHom (I := 𝓘(ℝ, E)) (M := U) k) := by
  cases k with
  | zero =>
    exact deRhamHom_zero_bijective_of_equiv U hc hcU _
      (fun β => smoothSingularCohomologyZeroEquivOfContraction_smoothCocycleClass
      (contMDiff_starContraction hc) (starContraction_zero hc hcU) (starContraction_one hc) β)
  | succ k =>
    have := subsingleton_smoothSingularCohomology_of_starConvex hc hcU k
    exact deRhamHom_succ_bijective_of_subsingleton U hc k

/-- The de Rham isomorphism `H^k_dR(U) ≃ H^k_smooth(U; ℝ)` for a star-shaped open subset `U`
of a real normed space. -/
def deRhamHomEquivOfStarConvex (U : TopologicalSpace.Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) (k : ℕ) :
    deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) k ≃ₗ[ℝ] smoothSingularCohomology 𝓘(ℝ, E) U k :=
  LinearEquiv.ofBijective (deRhamHom k) (deRhamHom_bijective_of_starConvex U hc hcU k)

theorem deRhamHomEquivOfStarConvex_apply (U : TopologicalSpace.Opens E) {c : E}
    (hc : StarConvex ℝ c (U : Set E)) (hcU : c ∈ U) (k : ℕ)
    (x : deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) k) :
    deRhamHomEquivOfStarConvex U hc hcU k x = deRhamHom k x :=
  rfl

end DeRhamTheorem

end IndexTheory.DeRham
