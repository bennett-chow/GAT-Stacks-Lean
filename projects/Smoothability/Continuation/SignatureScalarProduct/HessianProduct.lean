import Continuation.SignatureStarEndomorphism.FiniteHessian
import Continuation.SignatureInducedConnection.Trivial

/-! # Covariant Hessian of a scalar times a section -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The covariant Hessian product rule, with both mixed first derivatives. -/
theorem hessian_smul
    (cov : CovariantDerivative I F V) [hc : ContMDiffCovariantDerivative cov ∞]
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    {f : M → ℝ} {σ : ∀ x, V x} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (X Y : TangentSpace I x) :
    cov.hessian base (fun y => f y • σ y) x X Y =
      f x • cov.hessian base σ x X Y +
      mvfderiv I f x X • cov σ x Y +
      mvfderiv I f x Y • cov σ x X +
      (trivial I M ℝ).hessian base f x X Y • σ x := by
  obtain ⟨B, hB⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  subst Y
  let β := fun y => cov σ y (B y)
  let dfB := fun y => mvfderiv I f y (B y)
  have hfS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) x).mpr hf
  have hdfB : MDifferentiableAt I 𝓘(ℝ, ℝ) dfB x := by
    have h := (((trivial_contMDiff I M ℝ ∞).contMDiffAt (m := 1) hfS
      (by norm_num)).mdifferentiableAt one_ne_zero).clm_bundle_apply B.mdifferentiableAt
    exact (mdifferentiableAt_section (F := ℝ) (E := Trivial M ℝ) I dfB).mp h
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% β) x :=
    ((hc.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt one_ne_zero).clm_bundle_apply
      B.mdifferentiableAt
  have hprod : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (T% (fun y => f y • σ y)) x := hf.smul_section hσ
  have hDprod : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (fun y => cov (fun z => f z • σ z) y (B y))) x :=
    ((hc.contMDiffAt (m := 1) hprod (by norm_num)).mdifferentiableAt one_ne_zero).clm_bundle_apply
      B.mdifferentiableAt
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (f • β + dfB • σ)) x :=
    mdifferentiableAt_add_section
      ((hf.mdifferentiableAt (by norm_num)).smul_section hβ)
      (hdfB.smul_section (hσ.mdifferentiableAt (by norm_num)))
  have hnear : ∀ᶠ y in 𝓝 x, cov (fun z => f z • σ z) y (B y) =
      f y • β y + dfB y • σ y := by
    have hfn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hf.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt one_ne_zero)
    have hσn := ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt one_ne_zero)
    filter_upwards [hfn, hσn] with y hfy hσy
    have h := congrArg (fun L : TangentSpace I y →L[ℝ] V y => L (B y))
      (cov.isCovariantDerivativeOnUniv.leibniz hσy hfy)
    exact h
  have hD := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hDprod hsum Filter.univ_mem hnear
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz
    (hσ.mdifferentiableAt (by norm_num)) (hf.mdifferentiableAt (by norm_num))
  change cov (fun y => f y • σ y) x =
    f x • cov σ x + (mvfderiv I f x).smulRight (σ x) at hleib
  rw [cov.hessian_apply_of_contMDiffAt hc base hprod B.mdifferentiableAt X,
    cov.hessian_apply_of_contMDiffAt hc base hσ B.mdifferentiableAt X,
    (trivial I M ℝ).hessian_apply_of_contMDiffAt inferInstance base hfS B.mdifferentiableAt X,
    hD, hleib]
  rw [cov.isCovariantDerivativeOnUniv.add
    ((hf.mdifferentiableAt (by norm_num)).smul_section hβ)
    (hdfB.smul_section (hσ.mdifferentiableAt (by norm_num))),
    cov.isCovariantDerivativeOnUniv.leibniz hβ (hf.mdifferentiableAt (by norm_num)),
    cov.isCovariantDerivativeOnUniv.leibniz (hσ.mdifferentiableAt (by norm_num)) hdfB]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    trivial_apply, smul_sub, β, dfB, sub_smul]
  abel

end CovariantDerivative
