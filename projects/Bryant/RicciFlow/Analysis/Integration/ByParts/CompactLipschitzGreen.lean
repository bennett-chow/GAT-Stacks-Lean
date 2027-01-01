/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompactLeftGreen
import RicciFlow.Analysis.Sobolev.CompactGradientPairing
import RicciFlow.Analysis.Sobolev.CompactEnergy
import RicciFlow.Analysis.Entropy.WeightedContinuity

/-! # Green identity for a compact locally Lipschitz test -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A nonnegative compact locally Lipschitz test satisfies the actual first
Green identity. One common-support approximation is retained in both limits;
the smooth second function need not have finite global energy or compact support. -/
theorem green_identity_of_compact_nonneg_locallyLipschitz
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g h x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x * laplacian (LeviCivita g) g h x)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (gradientFun g f x) (gradientFun g h x)
      ∂riemannianVolumeMeasure I M g) =
      -∫ x, f x * laplacian (LeviCivita g) g h x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcont := Sobolev.continuous_of_chart_locallyLipschitz hf
  have henergy := Sobolev.integrable_gradient_energy_of_chart_locallyLipschitz g hf hfc
  obtain ⟨K, hK, _, hfK, v, hv, hvl, hei, hel⟩ :=
    RicciFlow.Analysis.Manifold.exists_nonneg_smooth_compactSupport_uniform_gradient_approx
      g hf hfc hf0 isOpen_univ (subset_univ _)
  have hpair := Sobolev.integrable_gradient_pairing_of_compact_support g hK hfK hh henergy
  obtain ⟨_, hpairLimit⟩ := Sobolev.integral_gradient_pairing_tendsto_of_common_support g hK
    (fun j => (hv j).2.1) hfK hh henergy hei hel
  obtain ⟨_, _, hscalarLimit⟩ :=
    Entropy.integral_weight_mul_continuous_tendsto_of_uniform_compact_support (μ := μ)
      (F := id) hK (contMDiff_laplacian_leviCivita g hh).continuous continuous_id rfl
      (fun j => (hv j).1.continuous) hcont (fun j => (hv j).2.1) hfK hvl
  simp only [id_eq] at hscalarLimit
  have hscalar : Integrable (fun x => f x * laplacian (LeviCivita g) g h x) μ :=
    (hcont.mul (contMDiff_laplacian_leviCivita g hh).continuous)
      |>.integrable_of_hasCompactSupport hfc.mul_right
  refine ⟨hpair, hscalar, ?_⟩
  have he (z : M → ℝ) : (fun x => z x * laplacian (LeviCivita g) g h x) =
      (fun x => laplacian (LeviCivita g) g h x * z x) := funext fun x => mul_comm _ _
  rw [he f]
  apply tendsto_nhds_unique hpairLimit
  apply hscalarLimit.neg.congr'
  apply Eventually.of_forall
  intro j
  have hvc : HasCompactSupport (v j) := hK.of_isClosed_subset (isClosed_tsupport _) (hv j).2.1
  have hg := integral_gradient_pairing_eq_neg_laplacian_of_compact_left g (hv j).1 hh hvc
  rw [he (v j)] at hg
  exact hg.symm

end RicciFlow.Analysis.Integration.ByParts
