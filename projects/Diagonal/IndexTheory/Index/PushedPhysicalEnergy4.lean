import IndexTheory.Index.CoulombCutoffSupport4
import IndexTheory.Index.SpinorConnectionH1Bound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.PushedPhysicalEnergy4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionChartL2 Spin4.ConnectionH1Comparison4
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- Actual density comparison in squared-integral form, with its constant
chosen before every supported smooth vector-valued function. -/
theorem exists_pushed_energy_le (g : SmoothRiemannianMetric I M)
    (a : M) {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ A : ℝ, 0≤A ∧ ∀ u : M → F, ContMDiff I 𝓘(ℝ,F) ∞ u → tsupport u ⊆ K →
      (∫ y, ‖pushed I a u y‖^2) ≤ A*(∫ x, ‖u x‖^2 ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨C,hC,hbound⟩ := exists_pushed_eLpNorm_le (F := F) I g a hK hKa
  refine ⟨C ^ 2,sq_nonneg C,?_⟩
  intro u hu hus
  have hm : MemLp u 2 (riemannianVolumeMeasure I M g) :=
    hu.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hp := pushed_memLp I a hK hKa hus hu
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hm.ne) (hbound u hu hus)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hp,
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hm] at hn
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg hC.le (Real.sqrt_nonneg _))).mpr hn
  rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hs
  exact hs

end IndexTheory.Index.PushedPhysicalEnergy4
#print axioms IndexTheory.Index.PushedPhysicalEnergy4.exists_pushed_energy_le
#lint- only unusedArguments simpNF synTaut
