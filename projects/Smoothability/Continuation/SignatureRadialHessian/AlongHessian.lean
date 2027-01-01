import Continuation.SignatureStarEndomorphism.FiniteHessian
import Continuation.SignatureAlongCurve.Hom

/-! The second covariant derivative along a curve and the original Hom Hessian. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- The second derivative of a restricted section is its actual Hessian on the
velocity twice, plus its first derivative on the covariant acceleration. -/
theorem derivAlongWithin_twice_section (cov : CovariantDerivative I F V)
    (hcov : cov.ContMDiffCovariantDerivative ∞)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    {γ : ℝ → M} {σ : ∀ x, V x} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) (γ t)) :
    let velocity := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s
      ((NormedSpace.fromTangentSpace s).symm 1)
    cov.derivAlongWithin γ
        (fun s => cov.derivAlongWithin γ (fun r => σ (γ r)) univ s) univ t =
      cov.hessian base σ (γ t) (velocity t) (velocity t) +
        cov σ (γ t) (base.derivAlongWithin γ velocity univ t) := by
  dsimp only
  let velocity := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s
    ((NormedSpace.fromTangentSpace s).symm 1)
  have hunit : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 1
      (fun s : ℝ => (⟨s, (NormedSpace.fromTangentSpace s).symm 1⟩ :
        TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hv : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun s => (⟨γ s, velocity s⟩ : TangentBundle I M)) t :=
    (hγ.mfderiv_const (m := 1) (by norm_num)).clm_apply_of_inCoordinates
      hunit.contMDiffAt (hγ.of_le (by norm_num))
  have hDσ := hcov.contMDiffAt (m := 1) hσ (by norm_num)
  have hA := hDσ.comp t (hγ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hγnear : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mp
      (hγ.of_le (by norm_num))
  have hσnear : ∀ᶠ s in 𝓝 t, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1 (T% σ) (γ s) :=
    hγ.continuousAt.tendsto.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mp
        (hσ.of_le (by norm_num)))
  have heq : ∀ᶠ s in 𝓝 t,
      cov.derivAlongWithin γ (fun r => σ (γ r)) univ s =
        cov σ (γ s) (velocity s) := by
    filter_upwards [hγnear, hσnear] with s hs hss
    simpa only [mfderivWithin_univ] using cov.derivAlongWithin_section (J := univ)
      (hs.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (hss.mdifferentiableAt (by simp))
  have heqt : cov.derivAlongWithin γ (fun r => σ (γ r)) univ t =
      cov σ (γ t) (velocity t) := by
    simpa only [mfderivWithin_univ] using cov.derivAlongWithin_section (J := univ)
      (hγ.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt
      (hσ.mdifferentiableAt (by norm_num))
  rw [cov.derivAlongWithin_congr_of_eventuallyEq
    (by simpa only [nhdsWithin_univ] using heq) heqt]
  rw [derivAlongWithin_clm_apply base cov γ (fun s => cov σ (γ s)) velocity
    (hA.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    (hv.mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    derivAlongWithin_section _ (hγ.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt
      (hDσ.mdifferentiableAt (by simp)), mfderivWithin_univ]
  rfl

end CovariantDerivative
