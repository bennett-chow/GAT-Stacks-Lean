import Continuation.DiracParallelInput.ParallelFamily
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A variable vector in the original density-weighted parallel linear family. -/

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

/-- Differentiation of a section in a parallel linear family with inverse square-root weight.
The division-free identity is valid on any uniquely differentiable parameter set. -/
theorem derivAlongWithin_parallel_family_inv_sqrt (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {T : ∀ s, A →L[ℝ] V (γ s)} {S : Set ℝ} {t : ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, T s a⟩ : TotalSpace F V)) S t)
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
