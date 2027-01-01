/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualTest
import RicciFlow.Analysis.Heat.Evolving.KernelExpectation
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # The exact forced pairing against the original adjoint dual test

The ratio cancels the distinguished density, so the true original
terminal-data adjoint law gives the pairing derivative directly. No
separate dual solution, entropy floor or integrability premise is supplied.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Multiplying by the literal dual changes the actual distinguished
probability pairing into the original adjoint-terminal-density pairing.
No regularity or integrability of the signed factor is needed. -/
theorem closedTangent_doob_dual_integral_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b r T d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (har : a ≤ r) (hrT : r < T) (hTb : T ≤ b)
    (p : M) (ψ χ : M → ℝ) :
    (∫ x, χ x*closedTangentDoobDualTest g K T p d ψ r x
      ∂conjugateKernelMeasure g K T p r) =
      ∫ x, χ x*adjointEvolution g K d (fun y => ψ y*K p T y d) r x ∂sliceVolume g r := by
  rw [conjugateKernelMeasure_of_lt g K hrT]
  have hρ : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y r) :=
    (hK.smooth.contMDiff_spatial har hrT hTb).comp
      (contMDiff_const.prodMk contMDiff_id)
  rw [integral_withDensity_eq_integral_toReal_smul
    hρ.continuous.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with x
  have hp := hK.positive r T har hrT hTb p x
  simp only [ENNReal.toReal_ofReal hp.le,smul_eq_mul,closedTangentDoobDualTest]
  field_simp [hp.ne']

/-- A genuinely smooth signed field paired with the same original Doob
dual differentiates to its actual heat residual against that dual.
The derivative is an ordinary two-sided derivative at every interior time. -/
theorem closedTangent_doob_dual_forced_pairing_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c d T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (ht : t ∈ Ioo c d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Z : ℝ → M → ℝ)
    (hZ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Z) (Ioo c d ×ˢ univ)) :
    let v := closedTangentDoobDualTest g K T p d ψ
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    HasDerivAt (fun r => ∫ x, Z r x*v r x ∂ν r)
      (∫ x, (deriv (fun r => Z r x) t-sliceLaplacian g t (Z t) x)*v t x ∂ν t) t := by
  intro v ν
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  let η := adjointEvolution g K d (fun y => ψ y*K p T y d)
  have had : a < d := hac.trans_lt (ht.1.trans ht.2)
  have hρd : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y d) :=
    (hK.smooth.contMDiffOn_fixed_pole hTb p).comp_contMDiff
      (f := fun y : M => (d,y)) (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨had.le,hdT⟩,mem_univ _⟩)
  have hA := hK.adjointTerminalDataLaw hg d ⟨had,hdT.le.trans hTb⟩
    (fun y => ψ y*K p T y d) (hψ.mul hρd).continuous
  have hη : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry η) (Ioo c d ×ˢ univ) :=
    hA.2.1.mono (prod_mono (fun r hr => ⟨hac.trans hr.1.le,hr.2⟩) Subset.rfl)
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Ioo c d ⊆ Icc a b from fun r hr => ⟨hac.trans hr.1.le,hr.2.le.trans (hdT.le.trans hTb)⟩)
    Subset.rfl)
  have hadjoint (x : M) : HasDerivAt (fun r => η r x)
      (-sliceLaplacian g t (η t) x-(1/2)*traceTimeDerivMetric I g t x*η t x) t := by
    have hd := (hA.2.2.1 t ⟨hac.trans ht.1.le,ht.2⟩ x).hasDerivAt
      (Icc_mem_nhds (hac.trans_lt ht.1) ht.2)
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g
      ⟨hac.trans_lt ht.1,ht.2.trans_le (hdT.le.trans hTb)⟩ x] at hd
    exact hd
  have hd := integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo ht g
    (chartGramMatrix_joint_contMDiffOn g (Ioo c d) hm) hZ hη hadjoint
  have he := hd.congr_deriv
    (closedTangent_doob_dual_integral_eq hK (hac.trans ht.1.le) (ht.2.trans hdT) hTb p ψ
      (fun x => deriv (fun r => Z r x) t-sliceLaplacian g t (Z t) x)).symm
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact closedTangent_doob_dual_integral_eq hK (hac.trans hr.1.le) (hr.2.trans hdT) hTb p ψ (Z r)

end RicciFlow.VolumeDichotomy
