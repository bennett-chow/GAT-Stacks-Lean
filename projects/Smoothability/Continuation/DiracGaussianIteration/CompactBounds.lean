import Continuation.DiracGaussianIteration.Iteration
import Continuation.DiracGaussianIteration.HermitianRegularity

/-! Uniform Gaussian estimates in the original Hermitian spinor pairing. -/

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

/-- One compact parameter family bounds any prescribed finite collection of rescaled
original heat-operator powers, retaining the full Gaussian factor. The constant is
independent of nonzero time, including times approaching zero within the compact family. -/
theorem exists_compact_gaussian_bound_iterate_originalHeatOperator
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (σ z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U) (r : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (∀ z ∈ U, inner ℝ (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ≠ 0 → ∀ j ≤ r,
      let v := τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      (s.spinorHermitianFiber z.2 v v).re ≤ A * Real.exp (-e z.1 z.2 / τ z.1) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro heik
  classical
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let B := fun p => eikonalGaussianConnLap s.metric s.spinConnection
    s.spinCurvatureEndomorphism (e p) (τ p)
  let a := fun j p => ((B p)^[j]) (σ p)
  have ha (j : ℕ) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (a j z.1 z.2)) U :=
    contMDiffOn_iterate_originalEikonalGaussianConnLap_partial s hU he hτ hσ j
  let f := fun j (z : P × M) => (s.spinorHermitianFiber z.2 (a j z.1 z.2) (a j z.1 z.2)).re
  have hf (j : ℕ) : ContinuousOn (f j) C := by
    intro z hz
    have hs := (ha j).contMDiffAt (hU.mem_nhds (hCU hz))
    exact (Complex.continuous_re.continuousAt.comp
      (s.contMDiffAt_spinorHermitianFiber_totalSpace hs hs).continuousAt).continuousWithinAt
  choose D hD using fun j : Fin (r + 1) => hC.exists_bound_of_continuousOn (hf j)
  refine ⟨∑ j, max (D j) 0, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hb : f j z ≤ ∑ j, max (D j) 0 := by
    have h : f j z ≤ D i := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hD i z hz)
    exact h.trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun k _ => le_max_right (D k) 0) (Finset.mem_univ i)))
  let V : Set M := {x | (z.1, x) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have heV : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) V :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hsV : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ z.1 x)) V :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hid := originalEikonalGaussianConnLap_iterate_eq s hV heV hsV
    (fun x hx => heik (z.1, x) hx) ht j (hCU hz)
  change τ z.1 ^ (2 * j) • ((L^[j])
    (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2 =
      Real.exp (-e z.1 z.2 / (2 * τ z.1)) • a j z.1 z.2 at hid
  change (s.spinorHermitianFiber z.2
    (τ z.1 ^ (2 * j) • ((L^[j])
      (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2)
    (τ z.1 ^ (2 * j) • ((L^[j])
      (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2)).re ≤ _
  rw [hid, hermitian_real_smul]
  have hexp : Real.exp (-e z.1 z.2 / (2 * τ z.1)) ^ 2 =
      Real.exp (-e z.1 z.2 / τ z.1) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (mul_comm _ _)

end Smoothability.SpinSpinCCompatibility
