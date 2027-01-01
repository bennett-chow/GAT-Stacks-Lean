import Continuation.SignatureCutoffResidual.Regularity
import Continuation.SignatureResidualIteration.Locality

/-! Exact local agreement of cut-off and uncut Gaussian residual powers. -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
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

/-- Wherever a cutoff equals one on an open joint domain, all original heat-operator
powers of the literal cutoff Gaussian residual agree with the uncut residual. No regularity
of the cutoff or Gaussian family outside that open domain is required. -/
theorem bundleGaussianResidual_iterate_cutoff_eq_of_eqOn_one
    (d : ℝ) {U : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ} {η : P × M → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    (hτpos : ∀ z ∈ U, 0 < τ z.1) (hη : ∀ z ∈ U, η z = 1)
    {a : ℕ → P → ∀ x, V x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2 (a k z.1 z.2)) U) (j : ℕ) {z : P × M} (hz : z ∈ U) :
    let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
    let Q := fun p u => bundleGaussianPolynomial d (e p) (fun k => a k p) N u
    let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
    let Rη := fun p x => deriv (fun u => η (p, x) • Q p u x) (τ p) -
      L (fun y => η (p, y) • Q p (τ p) y) x
    ((L^[j]) (Rη z.1)) z.2 = ((L^[j]) (R z.1)) z.2 := by
  let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
  let Q := fun p u => bundleGaussianPolynomial d (e p) (fun k => a k p) N u
  let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
  let Rη := fun p x => deriv (fun u => η (p, x) • Q p u x) (τ p) -
    L (fun y => η (p, y) • Q p (τ p) y) x
  have hQ := contMDiffOn_bundleGaussianPolynomial d he hτ
    (fun z hz => (hτpos z hz).ne') N ha
  have hR : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2 (R z.1 z.2)) U := by
    have h := contMDiffOn_iterate_bundleCutoffGaussianResidual_partial g cov K hK d hU hU
      he hτ hτpos (η := fun _ => 1) contMDiffOn_const inter_subset_right N ha 0
    simpa only [one_smul, Function.iterate_zero, id_eq] using h
  let D : Set M := {x | (z.1, x) ∈ U}
  have hD : IsOpen D := hU.preimage (continuous_const.prodMk continuous_id)
  have hQs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (Q z.1 (τ z.1) x)) D :=
    hQ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hRs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (R z.1 x)) D :=
    hR.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have heq : ∀ x ∈ D, R z.1 x = Rη z.1 x := by
    intro x hx
    have hq : ∀ y ∈ D, Q z.1 (τ z.1) y = η (z.1, y) • Q z.1 (τ z.1) y := by
      intro y hy
      rw [hη (z.1, y) hy, one_smul]
    have hl := bundleLaplacian_sub_potential_iterate_congr_of_eqOn g cov K hK
      hD hQs hq 1 hx
    change L (Q z.1 (τ z.1)) x = L (fun y => η (z.1, y) • Q z.1 (τ z.1) y) x at hl
    dsimp only [R, Rη]
    rw [hη (z.1, x) hx]
    simp only [one_smul]
    rw [hl]
  exact (bundleLaplacian_sub_potential_iterate_congr_of_eqOn g cov K hK hD hRs heq j hz).symm

end DifferentialGeometry.Geometry.Connection
