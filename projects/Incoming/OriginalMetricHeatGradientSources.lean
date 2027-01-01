/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatGradient
import OriginalChartHeatDualSources

/-! # Gradient control in the original Ricci flow chart -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Y" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "P" => ℝ × Y
local notation "F" => P → ℝ
local notation "e" => (fun i : Fin (Module.finrank ℝ E) => jetDirection (some i))
local notation "ν" => (volume.prod (volume : Measure Y))

/-- The coefficient lower bound and test constant come from the original metric family.
The derivative on the left is the difference of the original spatial derivatives. -/
def nativeMetricHeatGradientContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a b : ℝ, Icc a b ⊆ D.regular →
    ∀ (α : M) (O : Set Y), IsOpen O → IsCompact (closure O) →
      closure O ⊆ Chart.chartTargetEuclid (I := I) α →
    let Ω := Ioo a b ×ˢ O
    let ρ := fun p : P => densityOnEuclid (S.family.metric p.1) α p.2
    let A := fun i j (p : P) => weightedInvGramOnEuclid (S.family.metric p.1) α i j p.2
    ∀ V : Set P, IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
      ∃ C : ℝ, 0 < C ∧ ∀ u v : F, ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
        (∀ p ∈ Ω, nativeChartHeatResidual ρ A u p = 0) →
        (∀ p ∈ Ω, nativeChartHeatResidual ρ A v p = 0) →
        IntegrableOn (fun p => (u p - v p) ^ 2) Ω ν →
        ∀ i, (∫ p in V, (fderiv ℝ u p (e i) - fderiv ℝ v p (e i)) ^ 2 ∂ν) ≤
          C * ∫ p in Ω, (u p - v p) ^ 2 ∂ν

open private chart_uniform_bounds chart_density_smooth chart_weighted_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation

omit [SigmaCompactSpace M] in
/-- The coefficient bound comes from the compact metric cylinder itself. -/
theorem native_metric_heat_gradient {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeMetricHeatGradientContract S := by
  intro hS a b hr α O ho hc hs Ω ρ A V hv hvc hvs
  have hd (t : ℝ) (ht : t ∈ Icc a b) (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun r => (S.family.metric r).inner x v w)
        (-2 * ricciTensor (S.family.metric t) x v w) t := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using metricDerivAt S hS ⟨t, hr ht⟩ x v w
  obtain ⟨N, hN, _, _, hco, _⟩ := chart_uniform_bounds hS.smoothMetric hr hd α hc hs 0
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hΩ : IsOpen Ω := isOpen_Ioo.prod ho
  have hsub : Ω ⊆ D.regular ×ˢ closure O :=
    prod_mono (Ioo_subset_Icc_self.trans hr) subset_closure
  have hρ : ContDiffOn ℝ ∞ ρ Ω := (chart_density_smooth hS.smoothMetric α hs).mono hsub
  have hA (i j) : ContDiffOn ℝ ∞ (A i j) Ω :=
    (chart_weighted_smooth hS.smoothMetric α hs i j).mono hsub
  obtain ⟨C, hC, he⟩ := native_chart_heat_gradient Ω hΩ V hv hvc hvs ρ A N⁻¹
    (inv_pos.mpr hn) hρ hA (fun p hp =>
      hco p.1 (Ioo_subset_Icc_self hp.1) p.2 (subset_closure hp.2))
  refine ⟨C, hC, ?_⟩
  intro u v hu hvc' h₁ h₂ hi i
  obtain ⟨_, hw⟩ := native_chart_heat_square Ω hΩ ρ A hρ hA u v hu hvc' h₁ h₂
  have h := he (fun q => u q - v q) (hu.sub hvc') hi
    (fun φ hp hpc hps => (hw φ hp hpc hps).2) i
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [ae_restrict_mem hv.measurableSet] with p hp
  have hh := hΩ.mem_nhds (hvs (subset_closure hp))
  rw [fderiv_fun_sub ((hu.contDiffAt hh).differentiableAt (by simp))
    ((hvc'.contDiffAt hh).differentiableAt (by simp)), sub_apply]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_metric_heat_gradient))

end DifferentialGeometry.PDE.RicciFlow
end
