import Continuation.DiracResidualBounds.MonomialBounds

/-! Uniform small-time compact bounds for the original Gaussian-weighted heat powers. -/

noncomputable section

open Bundle Set TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance gaussianSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance gaussianSpinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance gaussianSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance gaussianSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance gaussianSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

/-- A sufficiently high Gaussian monomial has uniformly bounded prescribed heat-operator
powers for `0 < t ≤ 1` in one compact parameter family. Nonnegativity of the phase is derived
from its eikonal equation, not supplied as another hypothesis. -/
theorem exists_compact_uniform_bound_iterate_originalHeatOperator_gaussian_monomial
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (σ z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (N r : ℕ) (hN : 2 + 2 * r ≤ N) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (∀ z ∈ U, inner ℝ (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc 0 1 → ∀ j ≤ r,
      let v := ((L^[j]) (fun x =>
        -(((4 * Real.pi * τ z.1) ^ 2)⁻¹ * τ z.1 ^ N) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x))) z.2
      (s.spinorHermitianFiber z.2 v v).re ≤ A := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro heik
  obtain ⟨A, hA, hb⟩ :=
    exists_compact_bound_iterate_originalHeatOperator_gaussian_monomial s hU he hτ hσ
      hC hCU N r hN heik
  refine ⟨A, hA, ?_⟩
  intro z hz ht j hj
  have he0 : 0 ≤ e z.1 z.2 := by
    have hi : 0 ≤ inner ℝ (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) :=
      real_inner_self_nonneg
    rw [heik z (hCU hz)] at hi
    linarith
  have hpow : τ z.1 ^ (2 * (N - 2 - 2 * j)) ≤ 1 := pow_le_one₀ ht.1.le ht.2
  have hexp : Real.exp (-e z.1 z.2 / τ z.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he0) ht.1.le)
  exact (hb z hz ht.1.ne' j hj).trans
    ((mul_le_of_le_one_right (mul_nonneg hA (pow_nonneg ht.1.le _)) hexp).trans
      (mul_le_of_le_one_right hA hpow))

end Smoothability.SpinSpinCCompatibility
