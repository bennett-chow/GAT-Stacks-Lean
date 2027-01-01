import Continuation.DiracResidualBounds.ScalarIteration

/-! Compact bounds for the full four-dimensional Gaussian time prefactor. -/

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

private theorem prefactor_rescale {N j : ℕ} (hN : 2 + 2 * j ≤ N)
    {t : ℝ} (ht : t ≠ 0) :
    -(((4 * Real.pi * t) ^ 2)⁻¹ * t ^ N) =
      (-((4 * Real.pi) ^ 2)⁻¹ * t ^ (N - 2 - 2 * j)) * t ^ (2 * j) := by
  have hpow : t ^ N = t ^ (N - 2 - 2 * j) * t ^ (2 * j) * t ^ 2 := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow]
  field_simp [ht]

/-- The complete four-dimensional Gaussian monomial and its finite heat-operator powers
have one compact-family bound with the exact nonnegative time exponent and Gaussian decay.
The coefficient section is genuinely smooth in all parameters, including time zero. -/
theorem exists_compact_bound_iterate_originalHeatOperator_gaussian_monomial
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
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ≠ 0 → ∀ j ≤ r,
      let v := ((L^[j]) (fun x =>
        -(((4 * Real.pi * τ z.1) ^ 2)⁻¹ * τ z.1 ^ N) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x))) z.2
      (s.spinorHermitianFiber z.2 v v).re ≤
        A * τ z.1 ^ (2 * (N - 2 - 2 * j)) * Real.exp (-e z.1 z.2 / τ z.1) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro heik
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_gaussian_bound_iterate_originalHeatOperator s hU he hτ hσ hC hCU r heik
  let κ := -((4 * Real.pi) ^ 2)⁻¹
  refine ⟨κ ^ 2 * A, mul_nonneg (sq_nonneg κ) hA, ?_⟩
  intro z hz ht j hj
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let V : Set M := {x | (z.1, x) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have heV : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) V :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hsV : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ z.1 x)) V :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => Real.exp (-e z.1 x / (2 * τ z.1))) V :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (heV.neg.div_const (2 * τ z.1))
  have hsc := originalHeatOperator_iterate_const_smul s hV (hG.smul_totalSpace hsV)
    (-(((4 * Real.pi * τ z.1) ^ 2)⁻¹ * τ z.1 ^ N)) j (hCU hz)
  let v := τ z.1 ^ (2 * j) • ((L^[j])
    (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
  have hv : ((L^[j]) (fun x =>
      -(((4 * Real.pi * τ z.1) ^ 2)⁻¹ * τ z.1 ^ N) •
        (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x))) z.2 =
        (κ * τ z.1 ^ (N - 2 - 2 * j)) • v := by
    dsimp only [v]
    rw [← mul_smul, ← prefactor_rescale (show 2 + 2 * j ≤ N by omega) ht]
    exact hsc
  change (s.spinorHermitianFiber z.2 _ _).re ≤ _
  rw [hv, hermitian_real_smul]
  have hb := hbound z hz ht j hj
  have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg (κ * τ z.1 ^ (N - 2 - 2 * j)))
  convert hmul using 1
  ring

end Smoothability.SpinSpinCCompatibility
