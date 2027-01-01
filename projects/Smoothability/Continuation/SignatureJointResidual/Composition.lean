import Continuation.DiracAlongCurve.AlongCurve
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Covariant differentiation of a section along a parameterized curve. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Covariant differentiation along a parameterized curve is the original section derivative
in the pushed-forward parameter velocity. The curve may have only a within-set derivative. -/
theorem derivAlongWithin_comp_section (cov : CovariantDerivative I F V)
    {Φ : G → M} {ρ : ℝ → G} {ρ' : G} {J : Set ℝ} {t : ℝ} {σ : ∀ q, V q}
    (hρ : HasDerivWithinAt ρ ρ' J t) (hJ : UniqueDiffWithinAt ℝ J t)
    (hΦ : MDifferentiableAt 𝓘(ℝ, G) I Φ (ρ t))
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun q => (⟨q, σ q⟩ : TotalSpace F V)) (Φ (ρ t))) :
    cov.derivAlongWithin (fun s => Φ (ρ s)) (fun s => σ (Φ (ρ s))) J t =
      cov σ (Φ (ρ t)) (mfderiv 𝓘(ℝ, G) I Φ (ρ t)
        ((NormedSpace.fromTangentSpace (ρ t)).symm ρ')) := by
  have hcurve := hΦ.hasMFDerivAt.comp_hasMFDerivWithinAt t
    hρ.hasFDerivWithinAt.hasMFDerivWithinAt
  refine (cov.derivAlongWithin_section hcurve.mdifferentiableWithinAt hσ).trans ?_
  rw [hcurve.mfderivWithin hJ.uniqueMDiffWithinAt]
  change cov σ (Φ (ρ t)) (mfderiv 𝓘(ℝ, G) I Φ (ρ t)
      ((NormedSpace.fromTangentSpace (ρ t)).symm ((1 : ℝ) • ρ'))) = _
  rw [one_smul]

end CovariantDerivative
