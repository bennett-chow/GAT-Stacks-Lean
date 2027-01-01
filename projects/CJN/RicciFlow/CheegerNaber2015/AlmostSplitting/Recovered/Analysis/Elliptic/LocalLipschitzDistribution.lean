/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalManifoldViscosity
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian

/-! Local lower-test Laplacian bounds imply the actual distributional inequality. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An intrinsic Lipschitz function with upper Laplacian bounds for all smooth
lower tests satisfies the canonical distributional inequality on its open domain.
The function and the manifold need not be compactly supported or compact. -/
theorem isLaplacianLEDistributionalOn_of_lipschitz_lower_tests
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {L : ℝ≥0} {B : ℝ}
    (hu : ∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    {U : Set M} (hU : IsOpen U)
    (hlower : ∀ x ∈ U, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMin (fun y => u y - ψ y) x → laplacian (LeviCivita g) g ψ x ≤ B) :
    IsLaplacianLEDistributionalOn g u (fun _ => B) U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have huc : Continuous u := intrinsic_lip_cont g hu
  have hneg : ∀ x y, edist (-u x) (-u y) ≤ (L : ENNReal) * riemannianEDistOf g x y := by
    intro x y
    simpa only [edist_neg_neg] using hu x y
  have hupper : ∀ x ∈ U, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => -u y - ψ y) x → -B ≤ laplacian (LeviCivita g) g ψ x := by
    intro x hx ψ hψ hm
    have hmin : IsLocalMin (fun y => u y - (-ψ y)) x := by
      filter_upwards [hm] with y hy
      change -u y - ψ y ≤ -u x - ψ x at hy
      change u x - (-ψ x) ≤ u y - (-ψ y)
      linarith
    have hh := hlower x hx (fun y => -ψ y) hψ.neg hmin
    have hΔ := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g
      (contMDiffAt_const (c := (0 : ℝ))) hψ
    simp only [zero_sub, laplacian_const] at hΔ
    rw [hΔ] at hh
    linarith
  refine ⟨hU, huc.continuousOn.locallyIntegrableOn hU.measurableSet,
    continuousOn_const.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφc hφU hφ0
  have hb := integral_inner_gradFun_le_of_upper_tests_on g hneg hU hupper
    φ.contMDiff hφc hφ0 hφU
  let X := gradG g φ
  have hX : HasCompactSupport X := hasCompactSupport_grad_g g φ hφc
  have hg :=
    integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
      g X hX hu
  have hpair (x : M) : g.inner x (gradFun g (fun y => -u y) x) (gradFun g φ x) =
      -tangentSectionAction X u x := by
    rw [inner_gradFun]
    change mfderiv I 𝓘(ℝ, ℝ) (-u) x (gradFun g φ x) = _
    rw [mfderiv_neg]
    rfl
  have heq : (∫ x, g.inner x (gradFun g (fun y => -u y) x) (gradFun g φ x) ∂μ) =
      ∫ x, u x * ΔG g φ x ∂μ := by
    simp_rw [hpair]
    rw [integral_neg, hg.2, neg_neg]
    rfl
  rw [heq] at hb
  simpa only [integral_const_mul] using hb.2
end DifferentialGeometry
