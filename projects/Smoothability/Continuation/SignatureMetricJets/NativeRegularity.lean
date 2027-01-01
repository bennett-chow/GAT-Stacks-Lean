import Continuation.SignatureJacobiJets.All
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Regularity of the actual covariant derivative along a curve in fixed bundle coordinates. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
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

theorem contMDiffAt_derivAlongWithin_univ
    (cov : CovariantDerivative I F V) (hcov : cov.ContMDiffCovariantDerivative ∞)
    {γ : ℝ → M} {Z : ∀ t, V (γ t)} {t : ℝ} {m : ℕ∞}
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) ((m : ℕ∞ω) + 1)
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F)) m
      (fun s => (⟨γ s, cov.derivAlongWithin γ Z univ s⟩ : TotalSpace F V)) t := by
  have hm : (m : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 := le_add_of_nonneg_right zero_le
  have hone : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 := le_add_of_nonneg_left zero_le
  have htop : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : m ≤ (⊤ : ℕ∞))
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (γ t)
  have hγ := (Bundle.contMDiffAt_totalSpace.mp hZ).1
  have hpre : ∀ᶠ s in 𝓝 t, γ s ∈ e.baseSet :=
    hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  let z : ℝ → F := fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)
  have hz : ContDiffAt ℝ ((m : ℕ∞ω) + 1) z t := by
    apply ContMDiffAt.contDiffAt
    apply (Bundle.contMDiffAt_totalSpace.mp hZ).2.congr_of_eventuallyEq
    filter_upwards [hpre] with s hs
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)
  have hunit : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent m
      (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hv : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun s => (⟨γ s, mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)⟩ : TangentBundle I M)) t :=
    (hγ.mfderiv_const (m := (m : ℕ∞ω)) le_rfl).clm_apply_of_inCoordinates
      hunit.contMDiffAt (hγ.of_le hm)
  have hA : ContDiffAt ℝ m
      (fun s => cov.connectionForm e (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) t := by
    apply ContMDiffAt.contDiffAt
    apply (((cov.contMDiffOn_connectionForm hcov e).contMDiffAt ?_).of_le htop).comp t hv
    exact (e.open_baseSet.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds he
  have hcoord := ((hz.derivWithin le_rfl).add (hA.clm_apply (hz.of_le hm))).contMDiffAt
  have hnear := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hZ.of_le hone)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hγ.of_le hm, hcoord.congr_of_eventuallyEq ?_⟩
  filter_upwards [hpre, hnear] with s hs hZs
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hs,
    cov.derivAlongWithin_coord e hs (hZs.mdifferentiableAt (by simp)).mdifferentiableWithinAt,
    derivWithin_univ, mfderivWithin_univ]
  rfl

end CovariantDerivative
