import Continuation.DiracGaussianDecay.ScalarDecay
import Continuation.DiracGaussianIteration.CompactBounds

/-! Rapid off-diagonal decay in the original Hermitian spinor pairing. -/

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

omit [T2Space M] in
private theorem hermitian_real_smul (x : M) (r : ℝ) (v : s.spinorCore.Fiber x) :
    (s.spinorHermitianFiber x (r • v) (r • v)).re =
      r ^ 2 * (s.spinorHermitianFiber x v v).re := by
  change (PositiveCliffordQuaternionic.spinorHermitian
    (r • (id (α := S) v)) (r • (id (α := S) v))).re =
      r ^ 2 * (PositiveCliffordQuaternionic.spinorHermitian
        (id (α := S) v) (id (α := S) v)).re
  simp only [PositiveCliffordQuaternionic.spinorHermitian_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

/-- A positive phase gap makes every prescribed finite range of original heat-operator
powers decay faster than any fixed real time power on a compact parameter family. -/
theorem exists_compact_bound_iterate_originalHeatOperator_gaussian_offDiagonal
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (σ z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2)
    (r : ℕ) (a b T : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (∀ z ∈ U, inner ℝ (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc 0 T → ∀ j ≤ r,
      let v := ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      τ z.1 ^ a * (s.spinorHermitianFiber z.2 v v).re ≤ A * τ z.1 ^ b := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro heik
  classical
  obtain ⟨A, hA, hb⟩ :=
    exists_compact_gaussian_bound_iterate_originalHeatOperator s hU he hτ hσ hC hCU r heik
  choose D hD hd using fun j : Fin (r + 1) =>
    Real.exists_rpow_mul_exp_neg_div_le_rpow (a - (4 * (j : ℕ) : ℕ)) b T hc
  refine ⟨A * ∑ j, D j, mul_nonneg hA (Finset.sum_nonneg (fun j _ => (hD j).le)), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let v := ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
  let n := (s.spinorHermitianFiber z.2 v v).re
  have hbz := hb z hz ht.1.ne' j hj
  change (s.spinorHermitianFiber z.2 (τ z.1 ^ (2 * j) • v)
    (τ z.1 ^ (2 * j) • v)).re ≤ _ at hbz
  rw [hermitian_real_smul] at hbz
  have hn : τ z.1 ^ (4 * j) * n ≤ A * Real.exp (-e z.1 z.2 / τ z.1) := by
    simpa only [← pow_mul, show 2 * j * 2 = 4 * j by omega] using hbz
  change τ z.1 ^ a * n ≤ _
  have hp : τ z.1 ^ a * n = τ z.1 ^ (a - (4 * j : ℕ)) * (τ z.1 ^ (4 * j) * n) := by
    rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add ht.1]
    congr 2
    ring
  rw [hp]
  calc
    τ z.1 ^ (a - (4 * j : ℕ)) * (τ z.1 ^ (4 * j) * n) ≤
        τ z.1 ^ (a - (4 * j : ℕ)) * (A * Real.exp (-e z.1 z.2 / τ z.1)) :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg ht.1.le _)
    _ = A * (τ z.1 ^ (a - (4 * j : ℕ)) * Real.exp (-e z.1 z.2 / τ z.1)) := by ring
    _ ≤ A * (D i * τ z.1 ^ b) :=
      mul_le_mul_of_nonneg_left (hd i (τ z.1) ht (e z.1 z.2) (hec z hz)) hA
    _ ≤ (A * ∑ j, D j) * τ z.1 ^ b := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ i))
        (Real.rpow_nonneg ht.1.le _)) hA

end Smoothability.SpinSpinCCompatibility
