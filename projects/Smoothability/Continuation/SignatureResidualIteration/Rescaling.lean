import Continuation.SignatureResidualIteration.Regularity
import Continuation.SignatureResidualIteration.Locality

/-! Exact local iteration of the rescaled Gaussian residual. -/
noncomputable section
open Bundle Set DifferentialGeometry TauCeti.Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x


variable (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
  [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (K : ∀ x, V x →L[ℝ] V x)
  (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
include hK

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

omit hK in
private theorem residual_of_rescale {W : Type*} [AddCommGroup W] [Module ℝ W]
    {t : ℝ} (ht : 0 < t) (c G : ℝ) (v w : W)
    (h : t ^ 2 • v = (c * G) • w) :
    -(t ^ 2)⁻¹ • (-c • (G • w)) = v := by
  have hh := congrArg (fun a : W => (t ^ 2)⁻¹ • a) h
  simpa only [neg_smul, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 ht.ne'), one_smul, mul_assoc, neg_mul, mul_neg] using hh.symm

/-- Every finite heat-operator power of the complete finite Gaussian residual has the
same exact rescaled-coefficient expression on the original open domain. The equality
requires no coefficient transport recurrence or regularity outside that domain. -/
theorem bundleGaussianPolynomial_residual_iterate_eq
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {a : ℕ → P → ∀ x, V x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2 (a k z.1 z.2)) U) (d : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
    let Q := fun p u => bundleGaussianPolynomial d (e p) (fun k => a k p) N u
    let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
    let σ := fun p x => bundleGaussianResidualCoefficient g cov K d (e p)
      (fun k => a k p) N (τ p) x
    ∀ z ∈ U, 0 < τ z.1 → ∀ j : ℕ,
      ((L^[j]) (R z.1)) z.2 = -(τ z.1 ^ 2)⁻¹ •
        ((L^[j]) (fun x => -((4 * Real.pi * τ z.1) ^ (-d / 2)) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x))) z.2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik
  let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
  let Q := fun p u => bundleGaussianPolynomial d (e p) (fun k => a k p) N u
  let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
  let σ := fun p x => bundleGaussianResidualCoefficient g cov K d (e p)
    (fun k => a k p) N (τ p) x
  have hσ := contMDiffOn_bundleGaussianResidualCoefficient_partial g cov K hK hU he hτ N ha d
  intro z hz ht j
  let D : Set M := {x | (z.1, x) ∈ U}
  have hD : IsOpen D := hU.preimage (continuous_const.prodMk continuous_id)
  have heD : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) D :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hσD : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (σ z.1 x)) D :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  let c := (4 * Real.pi * τ z.1) ^ (-d / 2)
  let w := fun x => -c • (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)
  have hG := Real.contDiff_exp.contMDiff.comp_contMDiffOn
    (heD.neg.div_const (2 * τ z.1))
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (w x)) D :=
    contMDiffOn_const.smul_totalSpace (hG.smul_totalSpace hσD)
  have hcR : ∀ x ∈ D, -(τ z.1 ^ 2)⁻¹ • w x = R z.1 x := by
    intro x hx
    have haD (k : ℕ) (hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
        (fun y => TotalSpace.mk' F y (a k z.1 y)) x := by
      have h := (ha k hk).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ hy => hy : MapsTo (fun y => (z.1, y)) D U)
      exact (h.contMDiffAt (hD.mem_nhds hx)).of_le (by simp)
    have h := bundleGaussianPolynomial_residual_rescale g cov K d (e z.1)
      (fun k => a k z.1) N ((heD.contMDiffAt (hD.mem_nhds hx)).of_le (by simp))
      haD (heik (z.1, x) hx) ht
    exact residual_of_rescale ht c _ (R z.1 x) (σ z.1 x) h
  have hscaled := (contMDiffOn_const (c := -(τ z.1 ^ 2)⁻¹)).smul_totalSpace hw
  have hlocal := bundleLaplacian_sub_potential_iterate_congr_of_eqOn g cov K hK
    hD hscaled hcR j hz
  have hscalar := bundleLaplacian_sub_potential_iterate_const_smul g cov K hK
    hD hw (-(τ z.1 ^ 2)⁻¹) j hz
  exact hlocal.symm.trans hscalar

end DifferentialGeometry.Analysis.HeatEquation
