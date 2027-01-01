import Continuation.DiracResidualPolynomial.Regularity
import Continuation.DiracGaussianDecay.OffDiagonal
import Continuation.DiracResidualBounds.Locality

/-! Rapid off-diagonal decay for the complete original finite Gaussian heat residual. -/

noncomputable section

open Bundle Set TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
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

private theorem residual_of_rescale {V : Type*} [AddCommGroup V] [Module ℝ V]
    {t : ℝ} (ht : 0 < t) (e : ℝ) (vRes vCoef : V)
    (h : t ^ 2 • vRes = ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
      Real.exp (-e / (2 * t))) • vCoef) :
    vRes = (((4 * Real.pi) ^ 2)⁻¹ / t ^ 4) • (Real.exp (-e / (2 * t)) • vCoef) := by
  have hc : (t ^ 2)⁻¹ * ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2) *
      Real.exp (-e / (2 * t))) =
      (((4 * Real.pi) ^ 2)⁻¹ / t ^ 4) * Real.exp (-e / (2 * t)) := by
    norm_num only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num]
    rw [Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t), Real.rpow_two]
    field_simp [ht.ne', Real.pi_ne_zero]
  have hh := congrArg (fun v : V => (t ^ 2)⁻¹ • v) h
  simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul, hc] using hh

private theorem prefactor_sq {t : ℝ} (ht : 0 < t) :
    ((((4 * Real.pi) ^ 2)⁻¹ / t ^ 4) ^ 2) =
      (((4 * Real.pi) ^ 2)⁻¹) ^ 2 * t ^ (-8 : ℝ) := by
  rw [Real.rpow_neg ht.le, show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [ht.ne', Real.pi_ne_zero]

/-- On a compact parameter family with positive phase gap, the full four-dimensional
finite Gaussian residual and every prescribed finite range of original heat-operator powers
decay faster than any fixed real power of time. No transport recurrence is required. -/
theorem exists_compact_bound_iterate_originalHeatOperator_gaussian_residual_offDiagonal
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {a : ℕ → P → ∀ x, s.spinorCore.Fiber x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (a k z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2) (r : ℕ) (b T : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (∀ z ∈ U, inner ℝ (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    let Q := fun p u => bundleGaussianPolynomial 4 (e p) (fun k => a k p) N u
    let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc 0 T → ∀ j ≤ r,
      let v := ((L^[j]) (R z.1)) z.2
      (s.spinorHermitianFiber z.2 v v).re ≤ A * τ z.1 ^ b := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro heik
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let Q := fun p u => bundleGaussianPolynomial 4 (e p) (fun k => a k p) N u
  let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
  let σ := fun p x => bundleGaussianResidualCoefficient s.metric s.spinConnection
    s.spinCurvatureEndomorphism 4 (e p) (fun k => a k p) N (τ p) x
  have hσ := contMDiffOn_originalGaussianResidualCoefficient_partial s hU he hτ N ha 4
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_bound_iterate_originalHeatOperator_gaussian_offDiagonal s hU he hτ
      (σ := σ) hσ hC hCU hc hec r (-8) b T heik
  let κ := ((4 * Real.pi) ^ 2)⁻¹
  refine ⟨κ ^ 2 * A, mul_nonneg (sq_nonneg κ) hA, ?_⟩
  intro z hz ht j hj
  let V : Set M := {x | (z.1, x) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have heV : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) V :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hσV : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ z.1 x)) V :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  let w := fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x
  have hG := Real.contDiff_exp.contMDiff.comp_contMDiffOn
    (heV.neg.div_const (2 * τ z.1))
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (w x)) V := hG.smul_totalSpace hσV
  have hcR : ∀ x ∈ V, (κ / τ z.1 ^ 4) • w x = R z.1 x := by
    intro x hx
    have haV (k : ℕ) (hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => TotalSpace.mk' S y (a k z.1 y)) x := by
      have h := (ha k hk).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ hy => hy : MapsTo (fun y => (z.1, y)) V U)
      exact (h.contMDiffAt (hV.mem_nhds hx)).of_le (by simp)
    let _ := s.spinConnection_contMDiff
    have h := bundleGaussianPolynomial_residual_rescale s.metric s.spinConnection
      s.spinCurvatureEndomorphism 4 (e z.1) (fun k => a k z.1) N
      ((heV.contMDiffAt (hV.mem_nhds hx)).of_le (by simp)) haV (heik (z.1, x) hx) ht.1
    exact (residual_of_rescale ht.1 (e z.1 x) (R z.1 x) (σ z.1 x) h).symm
  have hscaled := (contMDiffOn_const (c := κ / τ z.1 ^ 4)).smul_totalSpace hw
  have hlocal := originalHeatOperator_iterate_congr_of_eqOn s hV hscaled hcR j (hCU hz)
  have hscalar := originalHeatOperator_iterate_const_smul s hV hw (κ / τ z.1 ^ 4) j (hCU hz)
  have hv : ((L^[j]) (R z.1)) z.2 = (κ / τ z.1 ^ 4) • ((L^[j]) w) z.2 :=
    hlocal.symm.trans hscalar
  change (s.spinorHermitianFiber z.2 (((L^[j]) (R z.1)) z.2)
    (((L^[j]) (R z.1)) z.2)).re ≤ _
  rw [hv, hermitian_real_smul, prefactor_sq ht.1]
  calc
    κ ^ 2 * τ z.1 ^ (-8 : ℝ) * (s.spinorHermitianFiber z.2
        (((L^[j]) w) z.2) (((L^[j]) w) z.2)).re =
        κ ^ 2 * (τ z.1 ^ (-8 : ℝ) * (s.spinorHermitianFiber z.2
          (((L^[j]) w) z.2) (((L^[j]) w) z.2)).re) := by ring
    _ ≤ κ ^ 2 * (A * τ z.1 ^ b) :=
      mul_le_mul_of_nonneg_left (hbound z hz ht j hj) (sq_nonneg κ)
    _ = κ ^ 2 * A * τ z.1 ^ b := by ring

end Smoothability.SpinSpinCCompatibility
