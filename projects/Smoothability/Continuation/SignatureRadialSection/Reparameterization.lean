import Continuation.SignatureEndpointTransport.Uniqueness
import Continuation.DiracIntrinsicTransport.GenericReparameterization

/-! Reparameterization and uniqueness of parallel sections for locally regular connections. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Parallel sections with equal initial values agree after a C1 reparameterization.
The parameter map may reverse time or be constant. -/
theorem parallel_section_eq_reparameterized_of_local
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    {γ : ℝ → M} {α : ℝ → ℝ} {J K : Set ℝ} {a : ℝ}
    {Z : ∀ t, V (γ t)} {W : ∀ t, V ((γ ∘ α) t)}
    (hK : K.OrdConnected) (ha : a ∈ K)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ J) (hα : ContDiffOn ℝ 1 α K)
    (hMaps : MapsTo α K J)
    (hZ : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) J)
    (hW : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨(γ ∘ α) t, W t⟩ : TotalSpace F V)) K)
    (hZp : ∀ t ∈ J, cov.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ K, cov.derivAlongWithin (γ ∘ α) W K t = 0)
    (hi : W a = Z (α a)) : ∀ t ∈ K, W t = Z (α t) := by
  have hαM : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 α K :=
    contMDiffOn_iff_contDiffOn.mpr hα
  have hcomp : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨(γ ∘ α) t, Z (α t)⟩ : TotalSpace F V)) K := by
    intro t ht
    exact (hZ (α t) (hMaps ht)).comp t
      (hαM.mdifferentiableOn one_ne_zero t ht) hMaps
  have hpar (t : ℝ) (ht : t ∈ K) :
      cov.derivAlongWithin (γ ∘ α) (fun r => Z (α r)) K t = 0 := by
    rw [cov.derivAlongWithin_comp (hZ (α t) (hMaps ht))
      (hα.differentiableOn one_ne_zero t ht) hMaps, hZp (α t) (hMaps ht), smul_zero]
  exact cov.parallel_section_eq_on_interval_of_local hcov hK ha (hγ.comp hαM hMaps)
    hW hcomp hWp hpar hi

end CovariantDerivative
