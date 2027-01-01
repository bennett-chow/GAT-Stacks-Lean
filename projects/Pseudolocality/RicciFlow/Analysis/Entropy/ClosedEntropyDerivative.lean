/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedRicciPairing
import RicciFlow.Analysis.Entropy.ConjugateEntropySource
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Exact signed entropy derivative for arbitrary conjugate densities -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original entropy derivative holds for any positive actual conjugate
density and any signed backward heat weight, without kernel or mass assumptions. -/
theorem closed_entropy_pairing_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn g (Icc a b)) (u h : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioo 0 (b - a) ×ˢ univ))
    (hpos : ∀ τ ∈ Ioo 0 (b - a), ∀ x, 0 < u τ x)
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    (hheq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) :
    let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    HasDerivAt (backwardEntropyPairing g b u h)
      ((∫ x, ((g (b - τ)).inner x (gradientFun (g (b - τ)) f x)
        (gradientFun (g (b - τ)) f x) + metricScalarAt (g (b - τ)) x) * u τ x * h τ x
        ∂riemannianVolumeMeasure I M (g (b - τ))) -
        (Module.finrank ℝ E : ℝ) / (2 * τ) * backwardMassPairing g b u h τ) τ := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hU := isHeatPotOn_of_conjugate_equation S hτ u hu hueq
  let f := fun r => perelmanPotential (Module.finrank ℝ E) r (u r)
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f)
      (Ioo 0 (b - a) ×ˢ univ) :=
    contMDiffOn_perelmanPotential_of_time_parameter hu hpos contDiffOn_id
      (fun _ ht => ht.1) _
  have hp := closed_ricci_weighted_pairing_hasDerivAt g hflow
    (fun r x => f r x * u r x) h (hf.mul hu) hh hheq hτ
  have hfu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f τ) :=
    hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hτ, mem_univ x⟩)
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u τ) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hτ, mem_univ x⟩)
  have hhs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (h τ) :=
    hh.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hτ, mem_univ x⟩)
  let μ := riemannianVolumeMeasure I M (g (b - τ))
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hi {w : M → ℝ} (hw : Continuous w) : Integrable w μ :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hM := hi (hus.continuous.mul hhs.continuous)
  have hE := hi ((((normGradSqFun_continuous (g (b - τ)) hfu).add
    (metricScalar_smooth (g (b - τ))).continuous).mul hus.continuous).mul hhs.continuous)
  apply hp.congr_deriv
  calc
    _ = ∫ x, (((g (b - τ)).inner x (gradientFun (g (b - τ)) (f τ) x)
        (gradientFun (g (b - τ)) (f τ) x) + metricScalarAt (g (b - τ)) x) * u τ x * h τ x) -
        ((Module.finrank ℝ E : ℝ) / (2 * τ)) * (u τ x * h τ x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      have he := perelman_entropy_source S b u hU hτ hτ.1 (hpos τ hτ) x
      change deriv (fun r => f r x * u r x) τ -
        laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (fun y => f τ y * u τ y) x +
        metricScalarAt (g (b - τ)) x * (f τ x * u τ x) = _ at he
      rw [he]
      ring
    _ = _ := by
      change Integrable (fun x => ((g (b - τ)).inner x (gradientFun (g (b - τ)) (f τ) x)
        (gradientFun (g (b - τ)) (f τ) x) + metricScalarAt (g (b - τ)) x) *
          u τ x * h τ x) μ at hE
      change Integrable (fun x => u τ x * h τ x) μ at hM
      rw [integral_sub hE (hM.const_mul _), integral_const_mul]
      rfl

end RicciFlow.Analysis.Entropy
