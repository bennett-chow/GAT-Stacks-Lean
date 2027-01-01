import Continuation.SignatureJointGeometry.RadialFundamental
import Continuation.SignatureRadialSection.Reparameterization
import Continuation.SignatureParallelExistence.Uniqueness

/-! Rescaling of actual radial parallel families, without a chosen-radius condition. -/
noncomputable section
open Bundle Manifold Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private theorem parallel_section_eq_rescale
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {γ η : ℝ → M} {Z : ∀ t, V (γ t)} {W : ∀ t, V (η t)}
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hpath : γ = fun t => η (τ * t))
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc (0 : ℝ) 1))
    (hZ : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc (0 : ℝ) 1))
    (hW : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨η t, W t⟩ : TotalSpace F V)) (Icc (0 : ℝ) 1))
    (hZpar : ∀ t ∈ Icc (0 : ℝ) 1, cov.derivAlongWithin γ Z (Icc (0 : ℝ) 1) t = 0)
    (hWpar : ∀ t ∈ Icc (0 : ℝ) 1, cov.derivAlongWithin η W (Icc (0 : ℝ) 1) t = 0)
    (hinit : HEq (Z 0) (W (τ * 0))) :
    ∀ t ∈ Icc (0 : ℝ) 1, HEq (Z t) (W (τ * t)) := by
  subst γ
  have hmaps : MapsTo (fun t : ℝ => τ * t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ⟨mul_nonneg hτ.1 ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hτ.1).trans (by simpa using hτ.2)⟩
  have hb : DifferentiableOn ℝ (fun t : ℝ => τ * t) (Icc (0 : ℝ) 1) :=
    (differentiable_id.const_mul τ).differentiableOn
  have hcomp : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨η (τ * t), W (τ * t)⟩ : TotalSpace F V)) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hW (τ * t) (hmaps ht)).comp t
      (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (hb t ht)) hmaps
  have hpar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      cov.derivAlongWithin (fun s => η (τ * s)) (fun s => W (τ * s))
        (Icc (0 : ℝ) 1) t = 0 := by
    exact (cov.derivAlongWithin_comp (hW (τ * t) (hmaps ht)) (hb t ht) hmaps).trans
      (by rw [hWpar (τ * t) (hmaps ht), smul_zero])
  intro t ht
  exact heq_of_eq (cov.parallel_section_eq_on_Icc hcov
    (left_mem_Icc.mpr zero_le_one) hγ hZ hcomp hZpar hpar (eq_of_heq hinit) t ht)

/-- Any normalized parallel fundamental family along the original exponential paths
commutes with radial rescaling whenever both velocity parameters lie in its domain.
The conclusion includes zero velocity, zero time and both endpoints. -/
theorem expMap_parallel_fundamental_rescale
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ] (f : Trivialization F (π F V)) [f.IsLinear ℝ]
    {P : Type*} (c : P → M)
    {Ω : Set (P × E)} {Φ : (P × E) → ℝ → F →L[ℝ] F}
    (hinit : ∀ p ∈ Ω, Φ p 0 = ContinuousLinearMap.id ℝ F)
    (hcurve : ∀ p ∈ Ω, ContMDiffOn 𝓘(ℝ) I 1
      (fun t : ℝ => expMap g (c p.1) (e.symmL ℝ (c p.1) (t • p.2))) (Icc 0 1))
    (hlift : ∀ p ∈ Ω, ∀ a : F, MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t : ℝ => (⟨expMap g (c p.1) (e.symmL ℝ (c p.1) (t • p.2)),
        f.symmL ℝ (expMap g (c p.1) (e.symmL ℝ (c p.1) (t • p.2))) (Φ p t a)⟩ :
          TotalSpace F V)) (Icc 0 1))
    (hpar : ∀ p ∈ Ω, ∀ a : F, ∀ t ∈ Icc (0 : ℝ) 1,
      cov.derivAlongWithin
        (fun s : ℝ => expMap g (c p.1) (e.symmL ℝ (c p.1) (s • p.2)))
        (fun s => f.symmL ℝ (expMap g (c p.1) (e.symmL ℝ (c p.1) (s • p.2)))
          (Φ p s a)) (Icc 0 1) t = 0)
    (hcover : ∀ p ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      expMap g (c p.1) (e.symmL ℝ (c p.1) (t • p.2)) ∈ f.baseSet)
    {p : P × E} (hp : p ∈ Ω) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hpτ : (p.1, τ • p.2) ∈ Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Φ (p.1, τ • p.2) t = Φ p (τ * t) := by
  let γ : (P × E) → ℝ → M := fun q s =>
    expMap g (c q.1) (e.symmL ℝ (c q.1) (s • q.2))
  have hpath : γ (p.1, τ • p.2) = fun s => γ p (τ * s) := by
    funext s
    simp only [γ, smul_smul, mul_comm]
  have hmaps : τ * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hτ.1 ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hτ.1).trans (by simpa using hτ.2)⟩
  ext a
  have hsymm (x y : M) (hxy : x = y) (a b : F) (hab : a = b) :
      HEq (f.symmL ℝ x a) (f.symmL ℝ y b) := by
    subst y
    subst b
    rfl
  have hi : HEq
      (f.symmL ℝ (γ (p.1, τ • p.2) 0) (Φ (p.1, τ • p.2) 0 a))
      (f.symmL ℝ (γ p (τ * 0)) (Φ p (τ * 0) a)) := by
    apply hsymm _ _ (congrFun hpath 0)
    rw [mul_zero, hinit _ hpτ, hinit _ hp]
  have h := parallel_section_eq_rescale cov hcov hτ hpath
    (hcurve _ hpτ) (hlift _ hpτ a) (hlift p hp a)
    (hpar _ hpτ a) (hpar p hp a) hi t ht
  have hs : (⟨γ (p.1, τ • p.2) t,
      f.symmL ℝ (γ (p.1, τ • p.2) t) (Φ (p.1, τ • p.2) t a)⟩ : TotalSpace F V) =
      ⟨γ p (τ * t), f.symmL ℝ (γ p (τ * t)) (Φ p (τ * t) a)⟩ :=
    TotalSpace.ext (congrFun hpath t) h
  have hc := congrArg (fun z : TotalSpace F V => (f z).2) hs
  dsimp only [γ] at hc
  simpa only [f.symmL_apply (hcover _ hpτ t ht),
    f.symmL_apply (hcover p hp (τ * t) hmaps),
    f.apply_mk_symm (hcover _ hpτ t ht), f.apply_mk_symm (hcover p hp (τ * t) hmaps)] using hc

end CovariantDerivative
