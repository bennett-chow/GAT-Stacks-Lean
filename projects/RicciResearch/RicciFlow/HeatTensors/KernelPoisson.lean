/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPoincare
import RicciFlow.Analysis.Elliptic.WeightedPoisson

/-!
# Construction of the normalized heat-weighted weak Poisson solution

The density, Sobolev space, bilinear form and load are all the actual geometric
objects. Positivity, normalization and Poincaré follow from the same evolving
heat kernel. No Poisson solvability assumption occurs in the application.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

/-- The earlier smooth density of the actual conjugate heat measure. -/
def kernelDensity (x : M) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y => K x t y s, (hK.smooth.contMDiff_spatial has hst htb).comp
    (contMDiff_const.prodMk contMDiff_id (I := I))⟩

omit [I.Boundaryless] in
/-- The density used in the Sobolev form has mass one. -/
theorem kernelDensity_mass (x : M) :
    (∫ y, kernelDensity hK has hst htb x y ∂riemannianVolumeMeasure I M (g s)) = 1 :=
  hK.mass s t has hst htb x

omit [I.Boundaryless] in
/-- Compactness and strict kernel positivity give a positive uniform lower bound. -/
theorem kernelDensity_lower_bound (x : M) :
    ∃ m : ℝ, 0 < m ∧ ∀ y, m ≤ kernelDensity hK has hst htb x y := by
  let : Nonempty M := ⟨x⟩
  obtain ⟨y₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (kernelDensity hK has hst htb x).contMDiff.continuous.continuousOn
  exact ⟨K x t y₀ s, hK.positive s t has hst htb x y₀, fun y => hmin (Set.mem_univ y)⟩

omit [I.Boundaryless] in
/-- The density in the Sobolev form agrees with the logarithmic elliptic weight. -/
theorem integral_kernel_weightedVolume (x : M) (h : M → ℝ) :
    (∫ y, h y ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x)) =
      ∫ y, kernelDensity hK has hst htb x y * h y
        ∂riemannianVolumeMeasure I M (g s) := by
  rw [integral_weightedVolume]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change h y * Real.exp (- -Real.log (K x t y s)) = K x t y s * h y
  rw [neg_neg, Real.exp_log (hK.positive s t has hst htb x y), mul_comm]

/-- The sharp heat Poincaré inequality in the fixed geometric Sobolev space. -/
theorem kernelDensity_poincare_H1 (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x : M) (u : H1Compl (g s))
    (hu : weightedMean (g s) (kernelDensity hK has hst htb x) u = 0) :
    weightedL2Form (g s) (kernelDensity hK has hst htb x) u u ≤
      2 * (t-s) * weightedDirichletForm (g s) (kernelDensity hK has hst htb x) u u := by
  apply weightedPoincare_H1 (g s) (kernelDensity hK has hst htb x)
    (kernelDensity_mass hK has hst htb x) (2 * (t-s)) _ u hu
  intro w hw
  have hwmean : (∫ y, w.toFun y
      ∂weightedVolume (g s) (kernelLogWeight hK has hst htb x)) = 0 := by
    rw [integral_kernel_weightedVolume]
    exact hw
  have hp := kernel_weighted_poincare hK hg has hst htb hSR x w.toContMDiffMap hwmean
  rw [integral_kernel_weightedVolume, integral_kernel_weightedVolume] at hp
  simpa only [SmoothScalar.coe_toContMDiffMap, pow_two] using hp

/-- Every mean-zero Sobolev datum has a unique normalized weak Poisson solution
for the actual heat-kernel density. All Sobolev functions are valid tests. -/
theorem existsUnique_kernelPoissonWeak (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x : M) (h : H1Compl (g s))
    (hh : weightedMean (g s) (kernelDensity hK has hst htb x) h = 0) :
    ∃! u : H1Compl (g s),
      weightedMean (g s) (kernelDensity hK has hst htb x) u = 0 ∧
        ∀ v : H1Compl (g s),
          weightedDirichletForm (g s) (kernelDensity hK has hst htb x) u v =
            weightedL2Form (g s) (kernelDensity hK has hst htb x) h v := by
  obtain ⟨m, hm, hmin⟩ := kernelDensity_lower_bound hK has hst htb x
  exact existsUnique_weightedPoissonWeak_of_poincare (g s) (kernelDensity hK has hst htb x)
    (kernelDensity_mass hK has hst htb x) hm hmin (by positivity : 0 ≤ 2 * (t-s))
    (kernelDensity_poincare_H1 hK has hst htb hg hSR x) h hh

/-- The actual source logarithmic derivative viewed in the earlier Sobolev space. -/
def kernelScoreH1 (x : M) (v : TangentSpace I x) : H1Compl (g s) :=
  smoothToH1Compl (g s) ⟨RicciFlow.Bamler.Score.kernelScore K t s x v,
    RicciFlow.Bamler.Score.kernelScore_contMDiff hK has hst htb x v⟩

/-- Score centering supplies the compatibility condition for the Sobolev inverse. -/
theorem weightedMean_kernelScoreH1 (x : M) (v : TangentSpace I x) :
    weightedMean (g s) (kernelDensity hK has hst htb x)
      (kernelScoreH1 hK has hst htb x v) = 0 := by
  rw [kernelScoreH1, weightedMean_smooth]
  change (∫ y, kernelDensity hK has hst htb x y *
    RicciFlow.Bamler.Score.kernelScore K t s x v y ∂riemannianVolumeMeasure I M (g s)) = 0
  rw [← integral_kernel_weightedVolume]
  exact kernelScore_weighted_centered hK has hst htb x v

/-- The source score has a unique normalized weak transport potential, constructed
from the same kernel, with no assumed Poisson solution. -/
theorem existsUnique_kernelScorePoissonWeak (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x : M) (v : TangentSpace I x) :
    ∃! u : H1Compl (g s),
      weightedMean (g s) (kernelDensity hK has hst htb x) u = 0 ∧
        ∀ w : H1Compl (g s),
          weightedDirichletForm (g s) (kernelDensity hK has hst htb x) u w =
            weightedL2Form (g s) (kernelDensity hK has hst htb x)
              (kernelScoreH1 hK has hst htb x v) w :=
  existsUnique_kernelPoissonWeak hK has hst htb hg hSR x (kernelScoreH1 hK has hst htb x v)
    (weightedMean_kernelScoreH1 hK has hst htb x v)

end RicciFlow.HeatTensors
