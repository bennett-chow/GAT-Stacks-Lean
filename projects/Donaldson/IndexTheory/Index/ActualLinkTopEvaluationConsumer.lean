import IndexTheory.Index.ComplexProjectiveTopEvaluation
import IndexTheory.Index.ActualProjectiveLinkHomologyConsumer
import Mathlib.Tactic.Linter

/-!
# Top evaluation and the whole-boundary obstruction on the actual reducible link

For the actual weight-one circle quotient `CircleQuotient K` of the unit sphere of a complex
kernel with `dim_ℂ K = m + 1`, let `hopfClass K` be the original weight-one Hopf class of
`ℙ(K)` transported along the actual quotient homeomorphism. Then the `m`-th cap power of
`hopfClass K` evaluates to `±1` on every fundamental class of the link.

Consequently, if a space `X` with a subspace `A` receives the link by a map whose composite
with `A ⊆ X` pulls some `a ∈ H²(X)` back to `hopfClass K`, then the image of any
fundamental class of the link is never the connecting image of a relative class of
`(X, A)`. This is the whole-boundary contradiction. Identifying the actual excised moduli
boundary with the link and extending the retained line class are separate obligations.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace IndexTheory.Index.ActualLinkTopEvaluationConsumer
open DifferentialGeometry.Topology DifferentialGeometry.ProjectiveSpace
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexProjectiveLink
open OriginalHopfClassNaturality
open IndexTheory.Index.ComplexProjectiveHomology IndexTheory.Index.ComplexProjectiveHopfNaturality
open IndexTheory.Index.ComplexProjectiveTopEvaluation IndexTheory.Index.ActualProjectiveLinkHomologyConsumer

variable (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]

/-- The original weight-one Hopf class of `ℙ(K)` on the actual circle-quotient link. -/
def hopfClass : IntegralH2 (CircleQuotient K) :=
  integralSingularCohomologyMap 2 ⟨quotientHomeomorph (E := K), (quotientHomeomorph (E := K)).continuous⟩
    (projectiveClass (E := K) 1)

theorem linkHomeomorph_pullback (m : ℕ) (hm : Module.finrank ℂ K = m + 1) :
    integralSingularCohomologyMap 2 ⟨linkHomeomorph K m hm, (linkHomeomorph K m hm).continuous⟩
      (projectiveClass (E := Fin (m + 1) → ℂ) 1) = hopfClass K := by
  let e : K ≃L[ℂ] (Fin (m + 1) → ℂ) := ContinuousLinearEquiv.ofFinrankEq
    (by rw [hm, Module.finrank_fin_fun])
  have hsplit : ⟨linkHomeomorph K m hm, (linkHomeomorph K m hm).continuous⟩ =
      (projMap e.toContinuousLinearMap e.injective).comp
        ⟨quotientHomeomorph (E := K), (quotientHomeomorph (E := K)).continuous⟩ :=
    ContinuousMap.ext (fun _ => rfl)
  rw [hsplit, integralSingularCohomologyMap_comp, LinearMap.comp_apply, projectiveClass_naturality]
  rfl

/-- The top cap power of the link's Hopf class is `±1` on every fundamental class. -/
theorem actual_link_capPowerEvaluation (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {c : integralSingularHomology (2 * m) (CircleQuotient K)}
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    capPowerEvaluation m (hopfClass K) c = 1 ∨ capPowerEvaluation m (hopfClass K) c = -1 := by
  let φ := linkHomeomorph K m hm
  have hφc : Function.Bijective (fun z : ℤ => z • integralSingularHomologyMap (2 * m) ⟨φ, φ.continuous⟩ c) := by
    have h : (fun z : ℤ => z • integralSingularHomologyMap (2 * m) ⟨φ, φ.continuous⟩ c) =
        (homologyEquivOfHomeomorph (2 * m) φ) ∘ (fun z : ℤ => z • c) := by
      funext z
      simp only [Function.comp_apply, map_zsmul, homologyEquivOfHomeomorph_apply]
    rw [h]
    exact (homologyEquivOfHomeomorph (2 * m) φ).bijective.comp hc
  rw [← linkHomeomorph_pullback K m hm, capPowerEvaluation_natural]
  exact capPowerEvaluation_CP m hφc

/-- Whole-boundary obstruction on the actual link: if the Hopf class extends over `X`
through a map of the link into `A`, the image of a link fundamental class is not the
connecting image of any relative class of `(X, A)`. -/
theorem actual_link_not_connecting (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {X : Type} [TopologicalSpace X] (A : Set X) (f : C(CircleQuotient K, A)) (a : IntegralH2 X)
    (ha : integralSingularCohomologyMap 2 ((singularSubspaceInclusion A).comp f) a = hopfClass K)
    {c : integralSingularHomology (2 * m) (CircleQuotient K)}
    (hc : Function.Bijective (fun z : ℤ => z • c))
    (w : integralRelativeHomology (2 * m + 1) A) :
    integralRelativeConnecting (2 * m) A w ≠ integralSingularHomologyMap (2 * m) f c := by
  intro hw
  apply no_extension_of_nonzero_capPowerEvaluation m A a _ ⟨w, hw⟩
  rw [← capPowerEvaluation_natural, ← LinearMap.comp_apply, ← integralSingularCohomologyMap_comp, ha]
  rcases actual_link_capPowerEvaluation K m hm hc with h | h <;> rw [h] <;> decide

end IndexTheory.Index.ActualLinkTopEvaluationConsumer
#lint- only unusedArguments simpNF checkType synTaut
