/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianPairMoment
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryIntegrated

/-! # Physical curve drift from the actual action and pair Gaussian

Only the uniform pair Gaussian and the original-reference Nash floor remain
external analytic inputs. The potential bound is derived from the genuine
moving-curve action, including its proved boundary normalization.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded physical energy along a genuine backward curve gives its actual
kernel first-moment bound, with a coefficient independent of the age below H₀.
No independent potential bound, boundary law, or Harnack inequality is assumed. -/
theorem actual_curve_kernel_first_moment_le_of_pair_gaussian
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ℓ C H₀ : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hℓ : ℓ ∈ Ioc 0 (T - a)) (hℓH : ℓ ≤ H₀) (hTb : T ≤ b)
    (p : M) (γ : ℝ → M) (hcγ : Continuous γ) (hγ₀ : γ 0 = p)
    (v : (r : ℝ) → TangentSpace I (γ r))
    (hγ : ∀ r ∈ Ico 0 ℓ,
      HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight (v r)))
    (henergy : ∀ r ∈ Ioo 0 ℓ,
      metricScalarAt (S.base.metric (T - r)) (γ r) +
        (S.base.metric (T - r)).inner (γ r) (v r) (v r) ≤ C)
    {Q Z Y : ℝ} (hQ : 0 < Q) (hZ : 0 < Z)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - ℓ) T p)
    (hpair : ∀ y : M, K p T (γ ℓ) (T - ℓ) * K p T y (T - ℓ) ≤
      Z * Real.exp (-2 * pointedNashEntropy S.base.metric K (T - ℓ) T p) *
        ℓ ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.base.metric (T - ℓ)) (γ ℓ) y).toReal ^ 2 /
          (Q * ℓ))) :
    (∫⁻ y, riemannianEDistOf (S.base.metric (T - ℓ)) (γ ℓ) y
      ∂conjugateKernelMeasure S.base.metric K T p (T - ℓ)) ≤
      ENNReal.ofReal (Real.sqrt (Q * max 0 (Real.log Z + max C 0 * H₀ / 3 + Y +
        (Module.finrank ℝ E : ℝ) / 2 +
        (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi))) * Real.sqrt ℓ) := by
  have hF := kernelPotential_backward_curve_le_of_energy_bound S hS hflow hg hK hℓ hTb
    p γ hcγ hγ₀ v hγ henergy
  have hC : C * ℓ ≤ max C 0 * H₀ :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hℓ.1.le).trans
      (mul_le_mul_of_nonneg_left hℓH (le_max_right C 0))
  have hF' : kernelPotential S.base.metric K (T - ℓ) T p (γ ℓ) ≤ max C 0 * H₀ / 3 :=
    hF.trans (div_le_div_of_nonneg_right hC (by norm_num))
  have hgap : T - (T - ℓ) = ℓ := by ring
  have has : a ≤ T - ℓ := by linarith only [hℓ.2]
  have hst : T - ℓ < T := by linarith only [hℓ.1]
  have hp := actual_kernel_first_moment_le_of_pair_gaussian_and_potential hK has hst hTb
    p (γ ℓ) hQ hZ (by simpa only [hgap] using hpair) hF' hN
  simpa only [hgap] using hp

end RicciFlow.VolumeDichotomy
