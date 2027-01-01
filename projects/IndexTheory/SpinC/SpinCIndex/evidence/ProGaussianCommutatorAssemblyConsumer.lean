import IndexTheory.Analysis.BundleGaussianCutoff
import IndexTheory.Connection.ConnectionGaussianCutoff

/-! Actual Gaussian polynomial cutoff terms assembled without dropping the
phase derivative. Local C² germs suffice; no global uncut extension is smooth
by assumption. No residual bound or transport identity is assumed here. -/
noncomputable section
open Bundle CovariantDerivative Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProGaussianCommutatorAssemblyConsumer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- Finite sums of C² section germs commute with the actual covariant derivative. -/
theorem covariantDerivative_finset_sum_apply
    (cov : CovariantDerivative I F V) {J : Type*} (s : Finset J)
    (σ : J → ∀ y, V y) {x : M}
    (hσ : ∀ k ∈ s, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (σ k)) x)
    (v : TangentSpace I x) :
    cov (fun y => ∑ k ∈ s, σ k y) x v = ∑ k ∈ s, cov (σ k) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change cov (0 : ∀ y, V y) x v = 0
    rw [cov.isCovariantDerivativeOnUniv.zero]
    rfl
  | @insert k s hk ih =>
    have hs : ∀ j ∈ s, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (σ j)) x :=
      fun j hj => hσ j (Finset.mem_insert_of_mem hj)
    have hf : (fun y => ∑ j ∈ insert k s, σ j y) = σ k + fun y => ∑ j ∈ s, σ j y := by
      funext y
      simp only [Finset.sum_insert hk, Pi.add_apply]
    rw [hf, cov.isCovariantDerivativeOnUniv.add
      ((hσ k (Finset.mem_insert_self k s)).mdifferentiableAt (by norm_num))
      ((ContMDiffAt.sum_section hs).mdifferentiableAt (by norm_num)),
      add_apply, ih hs, Finset.sum_insert hk]

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- The Gaussian cutoff terms retain the positive inverse-time phase term. -/
theorem gaussian_cutoff_terms
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {e χ : M → ℝ} {σ : ∀ y, V y} {x : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x) (t : ℝ) :
    (-2 : ℝ) • cov (fun y => Real.exp (-e y / (2 * t)) • σ y) x (gradientFun g χ x) -
      laplacian (LeviCivita g) g χ x • (Real.exp (-e x / (2 * t)) • σ x) =
      Real.exp (-e x / (2 * t)) •
        ((-2 : ℝ) • cov σ x (gradientFun g χ x) - laplacian (LeviCivita g) g χ x • σ x) +
      (t⁻¹ * Real.exp (-e x / (2 * t))) •
        (g.inner x (gradientFun g e x) (gradientFun g χ x) • σ x) := by
  let G := fun y => Real.exp (-e y / (2 * t))
  let b : ℝ := -(2 * t)⁻¹
  have hform (y : M) : b * e y = -e y / (2 * t) := by dsimp only [b]; ring
  have hbe : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => b * e y) x := contMDiffAt_const.mul he
  have hG : ContMDiffAt I 𝓘(ℝ, ℝ) 2 G x :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp x (he.neg.div_const (2 * t))
  have hgrad : gradientFun g G x = (G x * b) • gradientFun g e x := by
    change gradientFun g (fun y => Real.exp (-e y / (2 * t))) x = _
    simp_rw [← hform]
    rw [gradientFun_comp g Real.differentiable_exp.differentiableAt
      (hbe.mdifferentiableAt (by norm_num)), Real.deriv_exp]
    change Real.exp (b * e x) • gradientFun g (b • e) x = _
    rw [gradientFun_const_smul g b (he.mdifferentiableAt (by norm_num))]
    simp only [smul_smul, G, hform]
  have hd := congrArg (fun L : TangentSpace I x →L[ℝ] V x => L (gradientFun g χ x))
    (cov.isCovariantDerivativeOnUniv.leibniz
      (hσ.mdifferentiableAt (by norm_num)) (hG.mdifferentiableAt (by norm_num)))
  change cov (fun y => G y • σ y) x (gradientFun g χ x) =
    G x • cov σ x (gradientFun g χ x) + mvfderiv I G x (gradientFun g χ x) • σ x at hd
  rw [← inner_gradientFun, hgrad] at hd
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hd
  change (-2 : ℝ) • cov (fun y => G y • σ y) x (gradientFun g χ x) - _ = _
  rw [hd]
  dsimp only [G, b]
  match_scalars <;> ring1

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
/-- A finite Gaussian polynomial's cutoff derivative is the sum of the two
actual coefficient amplitudes with exactly their original time weights. -/
theorem gaussianPolynomial_cutoff_terms
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {e χ : M → ℝ} (a : ℕ → ∀ y, V y) (N : ℕ) {x : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e x)
    (ha : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a k)) x) (t : ℝ) :
    (-2 : ℝ) • cov (bundleGaussianPolynomial 4 e a N t) x (gradientFun g χ x) -
      laplacian (LeviCivita g) g χ x • bundleGaussianPolynomial 4 e a N t x =
      ∑ k ∈ Finset.range (N + 1),
        (((4 * Real.pi * t) ^ ((-4 : ℝ) / 2)) * t ^ k) •
          (Real.exp (-e x / (2 * t)) •
            ((-2 : ℝ) • cov (a k) x (gradientFun g χ x) -
              laplacian (LeviCivita g) g χ x • a k x) +
            (t⁻¹ * Real.exp (-e x / (2 * t))) •
              (g.inner x (gradientFun g e x) (gradientFun g χ x) • a k x)) := by
  let G := fun y => Real.exp (-e y / (2 * t))
  let w := fun k => ((4 * Real.pi * t) ^ ((-4 : ℝ) / 2)) * t ^ k
  let σ := fun k y => G y • a k y
  have hG : ContMDiffAt I 𝓘(ℝ, ℝ) 2 G x :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp x (he.neg.div_const (2 * t))
  have hσ (k : ℕ) (hk : k ∈ Finset.range (N + 1)) :
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (σ k)) x :=
    hG.smul_section (ha k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  have hform : bundleGaussianPolynomial 4 e a N t =
      fun y => ∑ k ∈ Finset.range (N + 1), w k • σ k y := by
    funext y
    unfold bundleGaussianPolynomial
    simp only [Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [w, σ, G]
    rw [smul_smul]
    congr 1
    ring
  rw [hform]
  rw [covariantDerivative_finset_sum_apply cov (Finset.range (N + 1))
    (fun k y => w k • σ k y)
    (fun k hk => (contMDiffAt_const (c := w k)).smul_section (hσ k hk))]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hc := congrArg (fun L : TangentSpace I x →L[ℝ] V x => L (gradientFun g χ x))
    (cov.isCovariantDerivativeOnUniv.smul_const (w k) ((hσ k hk).mdifferentiableAt (by norm_num)))
  change cov (fun y => w k • σ k y) x (gradientFun g χ x) =
    w k • cov (σ k) x (gradientFun g χ x) at hc
  rw [hc]
  have hg := gaussian_cutoff_terms g cov (χ := χ) he
    (ha k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) t
  change (-2 : ℝ) • (w k • cov (σ k) x (gradientFun g χ x)) -
    laplacian (LeviCivita g) g χ x • (w k • σ k x) = w k • _
  rw [← hg]
  dsimp only [σ, G]
  module

#check @covariantDerivative_finset_sum_apply
#print axioms covariantDerivative_finset_sum_apply
#check @gaussian_cutoff_terms
#print axioms gaussian_cutoff_terms
#check @gaussianPolynomial_cutoff_terms
#print axioms gaussianPolynomial_cutoff_terms
end IndexTheory.SpinCIndex.ProGaussianCommutatorAssemblyConsumer
