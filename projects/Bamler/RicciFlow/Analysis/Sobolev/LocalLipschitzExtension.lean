/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.UniformSupportedComposition
import RicciFlow.Analysis.Sobolev.CompactEnergy

/-! # Local Sobolev extension with an independent exponent dimension -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A local smooth-test Sobolev inequality extends to all compact chartwise
locally Lipschitz tests, including signed tests. The exponent dimension is an
independent real number greater than two, so dimension two can use exponent
three without changing the actual manifold or volume. -/
theorem local_sobolev_of_smooth_tests
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {ν S R : ℝ} (hν : 2 < ν)
    (hsob : ∀ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
      tsupport v ⊆ U →
      (∫ x, |v x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M g) ^ ((ν - 2) / ν) ≤
        S * ((∫ x, g.inner x (gradientFun g v x) (gradientFun g v x)
          ∂riemannianVolumeMeasure I M g) +
          R * ∫ x, v x ^ 2 ∂riemannianVolumeMeasure I M g))
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (f ∘ (extChartAt I α).symm)) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U) :
    (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M g) ^ ((ν - 2) / ν) ≤
      S * ((∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
        ∂riemannianVolumeMeasure I M g) +
        R * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hν0 : 0 < ν := by linarith
  have hq : 0 < 2 * ν / (ν - 2) := div_pos (mul_pos (by norm_num) hν0) (by linarith)
  have ha : 0 ≤ (ν - 2) / ν := div_nonneg (by linarith) hν0.le
  have haf (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun y => |f y|) ∘ (extChartAt I α).symm) :=
    RicciFlow.Analysis.Manifold.locallyLipschitzOn_abs (hf α)
  have hac : HasCompactSupport (fun x => |f x|) :=
    hfc.comp_left (g := fun z : ℝ => |z|) (by simp)
  have has : tsupport (fun x => |f x|) = tsupport f := by
    apply congrArg closure
    ext x
    simp [Function.mem_support]
  obtain ⟨K, hK, hKU, hfK, v, hv, hvl, hei, hel⟩ :=
    RicciFlow.Analysis.Manifold.exists_nonneg_smooth_compactSupport_uniform_gradient_approx
      g haf hac (fun x => abs_nonneg _) hU (has ▸ hfs)
  have hcont := continuous_of_chart_locallyLipschitz haf
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hlimit (F : ℝ → ℝ) (hF : Continuous F) (hF0 : F 0 = 0) :=
    Integration.Integral.integral_comp_tendsto_of_uniform_common_support
      (μ := μ) hK.measurableSet hK.measure_ne_top
      (fun j => (hv j).1.continuous.aestronglyMeasurable)
      (fun j x hx => image_eq_zero_of_notMem_tsupport (fun h => hx ((hv j).2.1 h)))
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))) hB hvl hF hF0
  have hlq := hlimit (fun z => |z| ^ (2 * ν / (ν - 2)))
    ((Real.continuous_rpow_const hq.le).comp continuous_abs) (by simp [hq.ne'])
  have hl2 := hlimit (fun z => z ^ 2) (continuous_id.pow 2) (by simp)
  obtain ⟨_, _, hle⟩ := integral_weighted_gradient_energy_tendsto_of_common_support g hK
    (w := fun _ => (1 : ℝ)) continuous_const (Eventually.of_forall fun _ => zero_le_one)
    (fun j => (hv j).1) (fun j => (hv j).2.1) hfK hei hel
  simp only [one_mul] at hle
  have hea := integral_congr_ae (RicciFlow.Analysis.Manifold.ae_gradient_energy_abs_eq g hf)
  rw [hea] at hle
  simp only [abs_abs] at hlq
  simp only [sq_abs] at hl2
  have hlleft := (Real.continuous_rpow_const ha).continuousAt.tendsto.comp hlq
  have hlright := (hle.add (hl2.const_mul R)).const_mul S
  apply le_of_tendsto_of_tendsto hlleft hlright
  apply Eventually.of_forall
  intro j
  exact hsob (v j) (hv j).1
    (hK.of_isClosed_subset (isClosed_tsupport _) (hv j).2.1) ((hv j).2.1.trans hKU)

end RicciFlow.Analysis.Sobolev
