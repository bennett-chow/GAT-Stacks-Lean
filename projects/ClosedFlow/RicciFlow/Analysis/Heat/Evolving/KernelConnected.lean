/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Strict positivity of a full heat kernel forces preconnectedness

A clopen indicator is a stationary heat solution. Uniqueness identifies its
heat evolution, while strict positivity of the actual kernel and full support
of the Riemannian volume forbid two nonempty clopen pieces. The conclusion
allows the empty manifold and adds no connectedness premise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A full strictly positive kernel on a nondegenerate time slab forces the
underlying manifold to be preconnected, including the empty case. -/
theorem IsEvolvingHeatKernel.preconnectedSpace
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b) : PreconnectedSpace M := by
  classical
  apply preconnectedSpace_iff_clopen.mpr
  intro S hS
  rcases eq_empty_or_nonempty S with he | ⟨y, hy⟩
  · exact Or.inl he
  right
  apply eq_univ_of_forall
  intro x
  by_contra hx
  let φ : LocallyConstant M ℝ := (LocallyConstant.const M 1).indicator hS
  have he (z : M) : (φ : M → ℝ) =ᶠ[𝓝 z] fun _ => φ z :=
    φ.isLocallyConstant.eventually_eq z
  have hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ : M → ℝ) :=
    fun z => contMDiffAt_const.congr_of_eventuallyEq (he z)
  have hzero (t : ℝ) (z : M) : sliceLaplacian g t φ z = 0 :=
    (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t)) (g t) (he z)).1
  have hu : IsHeatSolution g a b φ (fun _ => φ) := by
    refine ⟨(φ.continuous.comp continuous_snd).continuousOn,
      fun _ _ => hφ.of_le (by simp), ?_, fun _ => rfl⟩
    intro t _ z
    rw [hzero]
    exact hasDerivAt_const t (φ z)
  have hvalue := hK.uniqueContinuousData a ⟨le_rfl, hab⟩ φ φ.continuous
    (fun _ => φ) hu b ⟨hab.le, le_rfl⟩ x
  have hφx : φ x = 0 := LocallyConstant.indicator_of_notMem _ hS hx
  have hφy : φ y = 1 := LocallyConstant.indicator_of_mem _ hS hy
  have hz : (∫ z, K x b z a * φ z ∂sliceVolume g a) = 0 := by
    simpa only [kernelEvolution, ite_eq_right hab.ne', hφx] using hvalue.symm
  let : (sliceVolume g a).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g a)
  have hc : Continuous (fun z => K x b z a * φ z) :=
    ((hK.classicalCore.continuousPoles a b le_rfl hab le_rfl).comp
      (continuous_id.prodMk continuous_const)).mul φ.continuous
  have hp : 0 < ∫ z, K x b z a * φ z ∂sliceVolume g a :=
    integral_pos_of_integrable_nonneg_nonzero hc
      (hK.integrableEarlier a b le_rfl hab le_rfl x φ φ.continuous)
      (fun z => mul_nonneg (hK.positive a b le_rfl hab le_rfl x z).le (by
        change 0 ≤ S.indicator (fun _ => (1 : ℝ)) z
        exact indicator_nonneg (fun _ _ => zero_le_one) z))
      (by rw [hφy, mul_one]; exact (hK.positive a b le_rfl hab le_rfl x y).ne')
  rw [hz] at hp
  exact (lt_irrefl _ hp)

end RicciFlow.Analysis.Heat.Evolving
