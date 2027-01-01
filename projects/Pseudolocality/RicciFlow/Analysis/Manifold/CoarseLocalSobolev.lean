/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.Complete
import RicciFlow.Analysis.Sobolev.LocalGeometry.Dimension

/-! # Revision 48 coarse local Sobolev inequality on complete manifolds -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original geometric local Sobolev inequality, extended to signed compact
locally Lipschitz tests. Both integrals are on the actual reference ball; the
constant depends only on n and the prescribed exponent is three when n=2. -/
theorem coarse_local_sobolev_locallyLipschitz
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ riemannianBallOf g o r) :
    let ν : ℝ := localSobolevDimension (Module.finrank ℝ E)
    let C := coarseLocalSobolevConstant (Module.finrank ℝ E)
    let μ := riemannianVolumeMeasure I M g
    let B := riemannianBallOf g o r
    (∫ x in B, |f x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      (C * Real.exp (C * Real.sqrt κ * r) * r ^ 2 / (μ.real B) ^ (2 / ν)) *
        ∫ x in B, normGradSqFun g f x + (r⁻¹) ^ 2 * f x ^ 2 ∂μ := by
  dsimp only
  let d := localSobolevDimension (Module.finrank ℝ E)
  have hd := localSobolevDimension_bounds hn
  have hh := complete_local_sobolev g hc hn hκ hr o hRic d hd.1 hd.2 hf hfc hfs
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g o r
  have hq : 0 < 2 * (d : ℝ) / (d - 2) := by
    have hd' : (2 : ℝ) < d := by exact_mod_cast hd.1
    positivity
  have hzero {x : M} (hx : x ∉ B) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hfs h))
  have hpow : (∫ x in B, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂μ) =
      ∫ x, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hzero hx, abs_zero, Real.zero_rpow hq.ne'])
  have hmass : (∫ x in B, f x ^ 2 ∂μ) = ∫ x, f x ^ 2 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hzero hx])
  have henergy : (∫ x in B, normGradSqFun g f x ∂μ) = ∫ x, normGradSqFun g f x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change g.inner x (gradientFun g f x) (gradientFun g f x) = 0
    rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g
      (fun h => hx (hfs h)), map_zero]
  have hi := integrable_energy_mass_entropy g hf hfc
  have hgi : Integrable (normGradSqFun g f) μ := hi.1
  have hsplit : (∫ x in B, normGradSqFun g f x + (r⁻¹) ^ 2 * f x ^ 2 ∂μ) =
      (∫ x, normGradSqFun g f x ∂μ) + (r⁻¹) ^ 2 * ∫ x, f x ^ 2 ∂μ := by
    rw [integral_add hgi.integrableOn (hi.2.1.const_mul _).integrableOn,
      integral_const_mul, henergy, hmass]
  rw [show coarseLocalSobolevConstant (Module.finrank ℝ E) =
      localSobolevConstant (Module.finrank ℝ E) d from rfl]
  change (∫ x in B, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂μ) ^ (((d : ℝ) - 2) / d) ≤ _
  rw [hpow, hsplit]
  exact hh

/-- Revision 48 PSL-ANA-local-sobolev: coarse local Sobolev on a complete
smooth n-manifold, n>=2, with only the stated local Ricci lower bound, the
original ball-volume denominator, and a constant depending only on dimension. -/
theorem coarse_local_sobolev
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ riemannianBallOf g o r) :
    let ν : ℝ := localSobolevDimension (Module.finrank ℝ E)
    let C := coarseLocalSobolevConstant (Module.finrank ℝ E)
    let μ := riemannianVolumeMeasure I M g
    let B := riemannianBallOf g o r
    (∫ x in B, |f x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      (C * Real.exp (C * Real.sqrt κ * r) * r ^ 2 / (μ.real B) ^ (2 / ν)) *
        ∫ x in B, normGradSqFun g f x + (r⁻¹) ^ 2 * f x ^ 2 ∂μ :=
  coarse_local_sobolev_locallyLipschitz g hc hn hκ hr o hRic
    (chart_locallyLipschitz_of_contMDiff hf) hfc hfs

end RicciFlow.Analysis.Sobolev
