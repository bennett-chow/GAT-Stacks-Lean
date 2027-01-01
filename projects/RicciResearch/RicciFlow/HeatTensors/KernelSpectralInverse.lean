/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedSpectralInverse
import RicciFlow.HeatTensors.KernelPoissonInverse

/-! Higher Sobolev invertibility for the actual heat-weighted Poisson operator. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

include hg hSR in
/-- The actual normalized heat-weighted operator is bijective at every
integer Sobolev order. Positivity, mass and Poincaré are derived from the kernel. -/
theorem kernelPoissonHsOperator_bijective (x : M) (k : ℕ) :
    Function.Bijective
      (weightedPoissonHsOperator (g s) (kernelLogWeight hK has hst htb x) k) := by
  apply weightedPoissonHsOperator_bijective_of_coercive
  rw [← kernelDensity_eq_expNeg hK has hst htb x]
  obtain ⟨m, hm, hmin⟩ := kernelDensity_lower_bound hK has hst htb x
  exact weightedPoissonForm_coercive (g s) (kernelDensity hK has hst htb x)
    (kernelDensity_mass hK has hst htb x) hm hmin (by positivity : 0 ≤ 2 * (t - s))
    (kernelDensity_poincare_H1 hK has hst htb hg hSR x)

/-- The bounded Sobolev isomorphism of the actual operator `L_tau + Pi_tau`.
The spaces are the canonical ones for the fixed earlier metric. -/
def kernelPoissonHsEquiv (x : M) (k : ℕ) :
    TensorHs (g s) 0 0 ((k + 2 : ℕ) : ℝ) ≃L[ℝ] TensorHs (g s) 0 0 (k : ℝ) :=
  ContinuousLinearEquiv.ofBijective
    (weightedPoissonHsOperator (g s) (kernelLogWeight hK has hst htb x) k)
    (LinearMap.ker_eq_bot.mpr
      (kernelPoissonHsOperator_bijective hK has hst htb hg hSR x k).1)
    (LinearMap.range_eq_top.mpr
      (kernelPoissonHsOperator_bijective hK has hst htb hg hSR x k).2)

/-- The constructed isomorphism is the specified differential operator. -/
theorem kernelPoissonHsEquiv_apply (x : M) (k : ℕ)
    (u : TensorHs (g s) 0 0 ((k + 2 : ℕ) : ℝ)) :
    kernelPoissonHsEquiv hK has hst htb hg hSR x k u =
      weightedPoissonHsOperator (g s) (kernelLogWeight hK has hst htb x) k u := rfl

/-- At every Sobolev order the existing transport potential is obtained by
the constructed bounded inverse applied to its actual source score. -/
theorem kernelPotentialHs_eq_inverse [ConnectedSpace M] (x : M)
    (v : TangentSpace I x) (k : ℕ) :
    smoothScalarToHs (g s) ((k + 2 : ℕ) : ℝ) (kernelPotential hK has hst htb hg hSR x v) =
      (kernelPoissonHsEquiv hK has hst htb hg hSR x k).symm
        (smoothScalarToHs (g s) (k : ℝ) (kernelScoreMeanZero hK has hst htb x v).val) := by
  let φ := kernelPotential hK has hst htb hg hSR x v
  let f := kernelLogWeight hK has hst htb x
  let e := kernelPoissonHsEquiv hK has hst htb hg hSR x k
  have hm : (∫ y, expNegDensity f y * φ y
      ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M (g s)) = 0 := by
    rw [← kernelDensity_eq_expNeg hK has hst htb x,
      ← integral_kernel_weightedVolume, weightedVolume_kernelLogWeight]
    exact kernelPotential_centered hK has hst htb hg hSR x v
  have hL : positiveWeightedLaplacianLinear (g s) f φ =
      (kernelScoreMeanZero hK has hst htb x v).val := by
    ext y
    exact positiveWeightedLaplacian_kernelPotential hK has hst htb hg hSR x v y
  apply e.injective
  change e (smoothScalarToHs (g s) ((k + 2 : ℕ) : ℝ) φ) = e (e.symm _)
  rw [e.apply_symm_apply]
  change weightedPoissonHsOperator (g s) f k (smoothScalarToHs (g s) _ φ) = _
  rw [weightedPoissonHsOperator_smooth, hm, zero_smul, add_zero, hL]

end RicciFlow.HeatTensors
