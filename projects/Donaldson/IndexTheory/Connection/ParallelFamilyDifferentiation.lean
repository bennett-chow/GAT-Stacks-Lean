import IndexTheory.Connection.AlongCurveScalarProduct
import DifferentialGeometry.Analysis.Calculus.FiniteDimension

/-! # Differentiation of a variable vector in a parallel linear family -/
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

omit [FiniteDimensional ℝ F] in
private theorem parallel_family_coord_differentiable
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {J : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun s => (⟨γ s,T s a⟩ : TotalSpace F V)) J t) :
    let e := trivializationAt F V (γ t)
    DifferentiableWithinAt ℝ (fun s => (e.continuousLinearMapAt ℝ (γ s)).comp (T s)) J t := by
  dsimp only
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply differentiableWithinAt_clm_apply.mpr
  intro a
  have hc := (e.mdifferentiableWithinAt_totalSpace_iff I
    (fun s => (⟨γ s,T s a⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp (hT a)
  apply (mdifferentiableWithinAt_iff_differentiableWithinAt.mp hc.2).congr_of_eventuallyEq
  · filter_upwards [hc.1.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    exact e.continuousLinearMapAt_apply_of_mem ℝ hs _
  · exact e.continuousLinearMapAt_apply_of_mem ℝ he _

omit [FiniteDimensional ℝ F] in
/-- Applying a pointwise differentiable finite-dimensional linear family to a differentiable
input gives a differentiable section along the base curve. -/
theorem mdifferentiableWithinAt_linear_family_apply
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {J : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun s => (⟨γ s,T s a⟩ : TotalSpace F V)) J t)
    {a : ℝ → A} (ha : DifferentiableWithinAt ℝ a J t) :
    MDifferentiableWithinAt 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun s => (⟨γ s,T s (a s)⟩ : TotalSpace F V)) J t := by
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hγ := ((mdifferentiableWithinAt_totalSpace I _).mp (hT 0)).1
  apply (e.mdifferentiableWithinAt_totalSpace_iff I _ (e.mem_source.mpr he)).mpr
  refine ⟨hγ, ?_⟩
  have hB := parallel_family_coord_differentiable hT
  apply ((hB.clm_apply ha).mdifferentiableWithinAt).congr_of_eventuallyEq
  · filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds he)] with s hs
    exact (e.continuousLinearMapAt_apply_of_mem ℝ hs _).symm
  · exact (e.continuousLinearMapAt_apply_of_mem ℝ he _).symm

/-- A variable vector differentiates through a linear family which is covariantly constant
at the differentiation point. -/
theorem derivAlongWithin_parallel_family_apply (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {J : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun s => (⟨γ s,T s a⟩ : TotalSpace F V)) J t)
    (hpar : ∀ a, cov.derivAlongWithin γ (fun s => T s a) J t = 0)
    {a : ℝ → A} (ha : DifferentiableWithinAt ℝ a J t) :
    cov.derivAlongWithin γ (fun s => T s (a s)) J t = T t (derivWithin a J t) := by
  let e := trivializationAt F V (γ t)
  let B := fun s => (e.continuousLinearMapAt ℝ (γ s)).comp (T s)
  have he : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hB : DifferentiableWithinAt ℝ B J t := parallel_family_coord_differentiable hT
  let C := cov.connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ,ℝ) I γ J t ((NormedSpace.fromTangentSpace t).symm 1))
  have hz := hpar (a t)
  change e.symmL ℝ (γ t) (derivWithin (fun s => B s (a t)) J t + C (B t (a t))) = 0 at hz
  change e.symmL ℝ (γ t) (derivWithin (fun s => B s (a s)) J t + C (B t (a t))) = _
  rw [derivWithin_clm_apply hB (differentiableWithinAt_const (a t)),
    derivWithin_fun_const, Pi.zero_apply, map_zero, add_zero] at hz
  rw [derivWithin_clm_apply hB ha, add_right_comm, map_add, hz, zero_add]
  exact e.symmL_continuousLinearMapAt he _

/-- Differentiation of a section in a parallel linear family with inverse square-root weight.
The division-free identity is valid on any uniquely differentiable parameter set. -/
theorem derivAlongWithin_parallel_family_inv_sqrt (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {S : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
      (fun s => (⟨γ s,T s a⟩ : TotalSpace F V)) S t)
    (hpar : ∀ a, cov.derivAlongWithin γ (fun s => T s a) S t = 0)
    {a : ℝ → A} (ha : DifferentiableWithinAt ℝ a S t)
    {J : ℝ → ℝ} (hJ : DifferentiableWithinAt ℝ J S t)
    (hpos : 0 < J t) (huniq : UniqueDiffWithinAt ℝ S t) :
    J t • cov.derivAlongWithin γ (fun s => (Real.sqrt (J s))⁻¹ • T s (a s)) S t +
      (derivWithin J S t / 2) • ((Real.sqrt (J t))⁻¹ • T t (a t)) =
      Real.sqrt (J t) • T t (derivWithin a S t) := by
  let w := Real.sqrt (J t)
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : w ^ 2 = J t := Real.sq_sqrt hpos.le
  have hd := (((Real.hasDerivAt_sqrt hpos.ne').comp_hasDerivWithinAt t hJ.hasDerivWithinAt).inv hw)
  change HasDerivWithinAt (fun s : ℝ => (Real.sqrt (J s))⁻¹)
    (-(1 / (2 * w) * derivWithin J S t) / w ^ 2) S t at hd
  rw [cov.derivAlongWithin_smul hd.differentiableWithinAt
    (mdifferentiableWithinAt_linear_family_apply hT ha),
    cov.derivAlongWithin_parallel_family_apply hT hpar ha, hd.derivWithin huniq]
  change J t • (w⁻¹ • T t (derivWithin a S t) +
    (-(1 / (2 * w) * derivWithin J S t) / w ^ 2) • T t (a t)) +
    (derivWithin J S t / 2) • (w⁻¹ • T t (a t)) = w • T t (derivWithin a S t)
  rw [smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
  have hc : J t * (-(1 / (2 * w) * derivWithin J S t) / w ^ 2) +
      (derivWithin J S t / 2) * w⁻¹ = 0 := by rw [← hsq]; field_simp [hw]; ring
  have hc' : J t * w⁻¹ = w := by rw [← hsq]; field_simp [hw]
  rw [hc, zero_smul, add_zero, hc']

end CovariantDerivative
end
