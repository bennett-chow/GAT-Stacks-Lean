import Continuation.DiracResidualRegularity.GaussianRegularity
import Continuation.DiracResidualRegularity.BundleSupport
import Continuation.DiracGaussianIteration.Regularity

/-! Joint smoothness of literal cutoff residuals and all original heat-operator iterates. -/

noncomputable section

open Bundle Set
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

/-- Every finite iterate of the original raw-minus-curvature operator preserves joint
smoothness on an open parameter domain. -/
theorem contMDiffOn_iterate_originalHeatOperator_partial
    {U : Set (P × M)} (hU : IsOpen U) {σ : P → ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (σ z.1 z.2)) U) (j : ℕ) :
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (((L^[j]) (σ z.1)) z.2)) U := by
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  induction j with
  | zero => exact hσ
  | succ j ih =>
    simpa only [Function.iterate_succ_apply'] using!
      contMDiffOn_originalHeatOperator_partial s hU
        (σ := fun p => ((L^[j]) (σ p))) ih

open DifferentialGeometry.Analysis.HeatEquation in
/-- The literal cutoff Gaussian residual and all finite original heat-operator powers
are jointly smooth wherever the cutoff glues the locally smooth positive-time family.
No extension of the phase, eikonal identity, transport equation or residual bound is assumed. -/
theorem contMDiffOn_iterate_originalCutoffGaussianResidual_partial
    (d : ℝ) {U D : Set (P × M)} (hU : IsOpen U) (hD : IsOpen D)
    {e : P → M → ℝ} {τ : P → ℝ} {η : P × M → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    (hτpos : ∀ z ∈ U, 0 < τ z.1)
    (hη : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ η D) (hs : tsupport η ∩ D ⊆ U)
    {a : ℕ → P → ∀ x, s.spinorCore.Fiber x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (a k z.1 z.2)) U) (j : ℕ) :
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    let Q := fun p u x => η (p, x) • bundleGaussianPolynomial d (e p) (fun k => a k p) N u x
    let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (((L^[j]) (R z.1)) z.2)) D := by
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let Q := fun p u x => η (p, x) • bundleGaussianPolynomial d (e p) (fun k => a k p) N u x
  have hQ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (Q z.1 (τ z.1) z.2)) D :=
    hη.smul_totalSpace_of_tsupport_inter
      (contMDiffOn_bundleGaussianPolynomial d he hτ (fun z hz => (hτpos z hz).ne') N ha)
      hU hs contMDiff_snd.contMDiffOn
  have hdt := hη.smul_totalSpace_of_tsupport_inter
    (contMDiffOn_deriv_bundleGaussianPolynomial d he hτ hτpos N ha)
    hU hs contMDiff_snd.contMDiffOn
  have htime : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (deriv (fun u => Q z.1 u z.2) (τ z.1))) D := by
    apply hdt.congr
    intro z hz
    congr 1
    exact deriv_const_smul_field (η z) _
  have hL := contMDiffOn_originalHeatOperator_partial (IP := IP) s hD
    (σ := fun p => Q p (τ p)) hQ
  have hR := htime.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hL)
  apply contMDiffOn_iterate_originalHeatOperator_partial (IP := IP) s hD
    (σ := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x) (j := j)
  simpa only [neg_one_smul, sub_eq_add_neg] using! hR

end Smoothability.SpinSpinCCompatibility
