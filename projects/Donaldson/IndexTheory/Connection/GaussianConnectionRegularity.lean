import IndexTheory.Connection.GaussianConnectionConjugation
import IndexTheory.Connection.ConnectionPotentialLaplacianParameter
import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity

/-! # Smooth parameter dependence of the rescaled Gaussian operator -/
noncomputable section
open Bundle Manifold DifferentialGeometry Set
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : IsManifold IP 1 P := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The Gaussian-conjugated operator preserves joint smoothness, including
parameters for which its time value is zero. The phase need not satisfy an eikonal equation. -/
theorem contMDiffOn_gaussianConjugatedConnLap_partial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, gaussianConjugatedConnLap g cov K (e z.1) (τ z.1) (σ z.1) z.2⟩ :
        TotalSpace F V)) U := by
  have ht : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => τ z.1) U := (hτ.comp contMDiff_fst).contMDiffOn
  have hL := contMDiffOn_rawBundleConnLap_partial g cov hc hU hσ
  have hpot := (hK.comp contMDiff_snd).contMDiffOn.clm_bundle_apply hσ
  have hnegpot := (contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot
  have hLe := contMDiffOn_rawBundleConnLap_partial (IP := IP) g cov hc hU
    (σ := fun p x => e p x • σ p x) (he.smul_bundle hσ)
  have hg := contMDiffOn_inner_gradient_prod_of_isOpen g hU he he
  have hs := (((ht.pow 2).smul_bundle (hL.add_bundle hnegpot)).add_bundle
    ((ht.neg.div_const 2).smul_bundle hLe)).add_bundle
    (((ht.mul he).div_const 2).smul_bundle hL)
  have hall := hs.add_bundle ((hg.div_const 4).smul_bundle hσ)
  apply hall.congr
  intro z hz
  congr 1
  have hphase := ((he.contMDiffAt (hU.mem_nhds hz)).curry_right).of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)
  have hsection : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (σ z.1)) z.2 :=
    ((hσ.contMDiffAt (hU.mem_nhds hz)).comp z.2
      (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by norm_num)
  rw [rawBundleConnLap_smul g cov hphase hsection]
  simp only [gaussianConjugatedConnLap, neg_one_smul, Pi.mul_apply, Function.uncurry]
  module

/-- Each finite iterate of the rescaled Gaussian operator remains jointly smooth,
including zero time. Composition retains the order of all operator factors. -/
theorem contMDiffOn_iterate_gaussianConjugatedConnLap_partial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) U) (j : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, ((gaussianConjugatedConnLap g cov K (e z.1) (τ z.1))^[j])
        (σ z.1) z.2⟩ : TotalSpace F V)) U := by
  induction j with
  | zero => exact hσ
  | succ j ih =>
    simpa only [Function.iterate_succ_apply'] using
      contMDiffOn_gaussianConjugatedConnLap_partial g cov K hK hU he hτ
        (σ := fun p => ((gaussianConjugatedConnLap g cov K (e p) (τ p))^[j]) (σ p)) ih

end DifferentialGeometry.Geometry.Connection
