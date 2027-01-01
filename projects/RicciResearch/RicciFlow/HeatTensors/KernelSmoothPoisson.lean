/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPoisson
import RicciFlow.Analysis.Elliptic.WeightedSmoothPoisson
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity

/-! # The smooth normalized Poisson theorem for the actual heat-kernel weight -/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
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

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The smooth Sobolev density is exactly the exponential of the negative log weight. -/
theorem kernelDensity_eq_expNeg (x : M) :
    kernelDensity hK has hst htb x = expNegDensity (kernelLogWeight hK has hst htb x) := by
  ext y
  change K x t y s = Real.exp (- -Real.log (K x t y s))
  rw [neg_neg, Real.exp_log (hK.positive s t has hst htb x y)]

/-- Every smooth datum with zero heat-kernel mean has a unique smooth normalized
solution of the actual positive weighted Laplace equation. -/
theorem existsUnique_kernelPoissonSmooth [ConnectedSpace M]
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x : M) (h : C^∞⟮I, M; ℝ⟯)
    (hh : (∫ y, h y ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x)) = 0) :
    ∃! u : C^∞⟮I, M; ℝ⟯,
      (∫ y, u y ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x)) = 0 ∧
        ∀ y, positiveWeightedLaplacian (g s) (kernelLogWeight hK has hst htb x) u y = h y := by
  let f := kernelLogWeight hK has hst htb x
  let ρ := kernelDensity hK has hst htb x
  let hₛ : SmoothScalar (g s) := ⟨h, h.contMDiff⟩
  have hρ : ρ = expNegDensity f := kernelDensity_eq_expNeg hK has hst htb x
  have hhₛ : weightedMean (g s) ρ (smoothToH1Compl (g s) hₛ) = 0 := by
    rw [hρ, weightedMean_expNeg_smooth]
    exact hh
  obtain ⟨u, hu, _⟩ := existsUnique_kernelPoissonWeak hK has hst htb hg hSR x
    (smoothToH1Compl (g s) hₛ) hhₛ
  have huweak : ∀ v : H1Compl (g s),
      weightedDirichletForm (g s) (expNegDensity f) u v =
        weightedL2Form (g s) (expNegDensity f) (smoothToH1Compl (g s) hₛ) v := by
    simpa only [← hρ] using hu.2
  obtain ⟨w, hw⟩ := weightedWeak_eq_smooth (g s) f hₛ u huweak
  have hwmean : (∫ y, w.toFun y ∂weightedVolume (g s) f) = 0 := by
    have he : weightedMean (g s) ρ u = 0 := hu.1
    rw [hw, hρ, weightedMean_expNeg_smooth] at he
    exact he
  have hweq : ∀ y, positiveWeightedLaplacian (g s) f w.toContMDiffMap y = h y := by
    apply positiveWeightedLaplacian_eq_of_weak
    intro v
    have he := huweak (smoothToH1Compl (g s) ⟨v, v.contMDiff⟩)
    rw [hw, weightedDirichletForm_symm, weightedDirichletForm_expNeg_smooth,
      weightedL2Form_expNeg_smooth] at he
    exact he.trans (integral_congr_ae (Filter.Eventually.of_forall (fun y => mul_comm (h y) (v y))))
  let : IsProbabilityMeasure (weightedVolume (g s) f) := by
    dsimp only [f]
    rw [weightedVolume_kernelLogWeight]
    exact hK.isProbabilityMeasure_conjugate has hst.le htb x
  refine ⟨w.toContMDiffMap, ⟨hwmean, hweq⟩, ?_⟩
  intro v hv
  exact eq_of_positiveWeightedLaplacian_eq_of_integral_eq (g s) f v w.toContMDiffMap
    (fun y => (hv.2 y).trans (hweq y).symm) (hv.1.trans hwmean.symm)

/-- The normalized smooth Poisson theorem for an actual Ricci-flow solution.
The super-Ricci inequality is derived from its evolution equation. -/
theorem ricci_existsUnique_kernelPoissonSmooth [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (hreg : Ioo s t ⊆ D.regular)
    (x : M) (h : C^∞⟮I, M; ℝ⟯)
    (hh : (∫ y, h y ∂weightedVolume (S.base.metric s)
      (kernelLogWeight hK has hst htb x)) = 0) :
    ∃! u : C^∞⟮I, M; ℝ⟯,
      (∫ y, u y ∂weightedVolume (S.base.metric s) (kernelLogWeight hK has hst htb x)) = 0 ∧
        ∀ y, positiveWeightedLaplacian (S.base.metric s)
          (kernelLogWeight hK has hst htb x) u y = h y := by
  apply existsUnique_kernelPoissonSmooth hK has hst htb hg _ x h hh
  intro q hq y V
  have hd := metricDerivAt S hS ⟨q, hreg hq⟩ y V V
  change HasDerivAt (fun r => (S.base.metric r).inner y V V)
    (-2 * S.ricciAt q y (vec2 V V)) q at hd
  have he : deriv (fun r => (S.base.metric r).inner y V V) q =
      -2 * ricciTensor (S.base.metric q) y V V := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hd.deriv
  exact he.symm.le

end RicciFlow.HeatTensors
