/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalPastGlue
import RicciFlow.VolumeDichotomy.MinimalConjugatePastExtension
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassFlow
import Mathlib.Probability.Kernel.WithDensity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ChartGramContinuity

/-! # A measurable time kernel from one strict-past fundamental density -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle 𝓘(ℝ, E) M)] [ConnectedSpace M] in
/-- Fundamental regularity on every finite past slab implies joint strict-past smoothness. -/
theorem past_density_joint_smooth
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {p : M} {k : ℝ → M → ℝ}
    (hfund : ∀ l < 0, IsConjugateFundamentalDensity G l 0 p k) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry k)
      (Iio 0 ×ˢ (univ : Set M)) := by
  intro z hz
  have hneg : z.1 < 0 := hz.1
  have hl : z.1-1 < 0 := by linarith
  have hsmall : z ∈ Ioo (z.1-1) 0 ×ˢ (univ : Set M) :=
    ⟨⟨by linarith,hz.1⟩,mem_univ _⟩
  exact (((hfund _ hl).smooth z hsmall).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hsmall)).contMDiffWithinAt

/-- The literal represented densities form a measurable time kernel. Future
rows are the pole Dirac measure; mass one is proved from subprobability. -/
theorem exists_canonical_past_density_kernel
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (p : M) (k : ℝ → M → ℝ)
    (hfund : ∀ l < 0, IsConjugateFundamentalDensity
      (localSignScaledMetric hn 1 zero_lt_one) l 0 p k)
    (hm : ∀ t < 0, ∫⁻ x, ENNReal.ofReal (k t x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localSignScaledMetric hn 1 zero_lt_one t) ≤ 1) :
    ∃ κ : Kernel ℝ M, IsMarkovKernel κ ∧
      (∀ t < 0, κ t = (riemannianVolumeMeasure 𝓘(ℝ, E) M
        (localSignScaledMetric hn 1 zero_lt_one t)).withDensity
          (fun x => ENNReal.ofReal (k t x))) ∧
      ∀ t, 0 ≤ t → κ t = Measure.dirac p := by
  let G := localSignScaledMetric hn 1 zero_lt_one
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let D := RealTimeInterval.infiniteOpen 1 0 zero_lt_one
  have hsol := scalarBlowupMetric_isSolutionOn hn zero_lt_one D (fun _ ht => ht)
  have hmetric : tensor0SFamilyContinuousOnSet 2 (Iio (0 : ℝ))
      (fun t x => Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, E)) (G t) x) :=
    hsol.smoothMetric.metricTensor_cont.mono
    (show Iio (0 : ℝ) ⊆ D.carrier from fun t ht =>
      show t < 1 from ht.trans zero_lt_one)
  have hρ := riemannianVolumeDensity_family_continuousOn g G hmetric.continuousOn_chartGram
  let d := fun t x => ENNReal.ofReal (riemannianVolumeDensity g (G t) x*k t x)
  have hdc : ContinuousOn (Function.uncurry d) (Iio 0 ×ˢ (univ : Set M)) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (hρ.mul (past_density_joint_smooth hfund).continuousOn)
  let d₀ := fun t x => if t < 0 then d t x else 0
  have hd₀ : Measurable (Function.uncurry d₀) := by
    convert hdc.measurable_piecewise
      (show ContinuousOn (fun _ : ℝ × M => (0 : ℝ≥0∞)) _ from continuousOn_const)
      (measurableSet_Iio.prod MeasurableSet.univ) using 1
    ext z
    simp only [d₀,Function.uncurry,Set.piecewise,mem_prod,mem_Iio,mem_univ,and_true]
  let κ₀ := (Kernel.const ℝ μ).withDensity d₀
  have hrep (t : ℝ) (ht : t < 0) : κ₀ t =
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (G t)).withDensity
        (fun x => ENNReal.ofReal (k t x)) := by
    rw [Kernel.withDensity_apply _ hd₀]
    simp only [Kernel.const_apply,d₀,ite_eq_left ht]
    have hρm := (riemannianVolumeDensity_contMDiff g (G t)).continuous.measurable
    have hkm := ((hfund (t-1) (by linarith)).continuous_slice
      (show t ∈ Ioo (t-1) 0 from ⟨by linarith,ht⟩)).measurable
    have hd : d t = (fun x => ENNReal.ofReal (riemannianVolumeDensity g (G t) x)) *
        (fun x => ENNReal.ofReal (k t x)) := by
      funext x
      exact ENNReal.ofReal_mul (riemannianVolumeDensity_pos g (G t) x).le
    rw [hd,withDensity_mul _
      (f := fun x => ENNReal.ofReal (riemannianVolumeDensity g (G t) x))
      (g := fun x => ENNReal.ofReal (k t x)) (ENNReal.measurable_ofReal.comp hρm)
      (ENNReal.measurable_ofReal.comp hkm),← riemannianVolumeMeasure_eq_withDensity g (G t)]
  have hprob : ∀ t < 0, IsProbabilityMeasure (κ₀ t) := by
    intro t ht
    rw [hrep t ht]
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (hfund (t-1) (by linarith)).lintegral_eq_one_of_subprobability hdim zero_lt_one
      (fun s hs => hm s hs.2) zero_lt_one ⟨by linarith,ht⟩
  refine ⟨pastDiracKernel κ₀ p,pastDiracKernel_isMarkov κ₀ p hprob,?_,?_⟩
  · intro t ht
    rw [pastDiracKernel_apply_of_neg κ₀ p ht,hrep t ht]
  · intro t ht
    simp [pastDiracKernel,Kernel.piecewise_apply,not_lt.mpr ht]

end RicciFlow.VolumeDichotomy
