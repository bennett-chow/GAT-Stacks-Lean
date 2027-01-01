/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWholeCapRetention
import RicciFlow.Analysis.Heat.Evolving.KernelMassConservation
import RicciFlow.Topology.Manifold.CanonicalCompactTests
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelRetentionInputs
import RicciFlow.Analysis.Integration.Measure.UniformMassTests
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable
import RicciFlow.Analysis.Integration.Measure.UniformTestIntegralLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests
import RicciFlow.Analysis.Integration.Measure.UniformMovingTestLimit

/-! # Uniform eventual deficits for the same actual retained sequence -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- Conservation and eventual retention for the actual closed-approximation
limit on a complete Ricci flow. The mass equation is first proved by local
compactness; bounded uniqueness gives mass one; Dini and fixed-test convergence
then give locally uniform retention for the same kernel, caps and core maps.
No conservation or retention premise occurs. -/
theorem exists_conserved_kernel_retention_tests_of_complete
    {D : RealTimeInterval} (R : SolutionOn (I := I) (M := M) D) (hR : IsSolutionOn R)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (R.base.metric t))
    (hg : LocallySmoothOn R.base.metric (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J R.base.metric a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (K : KernelFunction M)
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    (hforward : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
      HasDerivWithinAt (fun r => K x r y s)
        (laplacian (LeviCivita (R.base.metric t)) (R.base.metric t)
          (fun z => K z t y s) x) (Icc s b) t)
    (hbarrier : ∀ s ∈ Ico a b, ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∃ B : ℝ, ∀ t ∈ Ioc s b, ∀ x,
        |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (R.base.metric s)) - f x| ≤
          B * (t - s)) :
    (∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (R.base.metric s)) = 1) ∧
    ∃ f : ℕ → M → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n) ∧ HasCompactSupport (f n) ∧
        ∀ x, f n x ∈ Icc 0 1) ∧
      (∀ x, Monotone (fun n => f n x)) ∧
      (∀ Q : Set M, IsCompact Q → ∃ k, ∀ n ≥ k, f n =ᶠ[𝓝ˢ Q] 1) ∧
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 1)) ∧
      (∀ Q : Set ((ℝ × M) × ℝ), IsCompact Q →
        (∀ z ∈ Q, a ≤ z.2 ∧ z.2 < z.1.1 ∧ z.1.1 ≤ b) →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∃ j₀, ∀ j ≥ j₀, ∀ z ∈ Q,
          0 ≤ 1 - ∫ y, (A j).pullbackKernel z.1.2 z.1.1 y z.2 * f n y
            ∂riemannianVolumeMeasure I M (R.base.metric z.2) ∧
          (1 - ∫ y, (A j).pullbackKernel z.1.2 z.1.1 y z.2 * f n y
            ∂riemannianVolumeMeasure I M (R.base.metric z.2)) < ε) ∧
      ∀ Q : Set ((ℝ × M) × ℝ), IsCompact Q →
        (∀ z ∈ Q, a ≤ z.2 ∧ z.2 < z.1.1 ∧ z.1.1 ≤ b) →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∃ j₀, ∀ j ≥ j₀,
          tsupport (f n) ⊆ (A j).source ∧
          ∀ z ∈ Q, ∃ x : (A j).source, x.val = z.1.2 ∧
            let q := (Subtype.val : (A j).target → (A j).N).extend
              (fun y : (A j).target => f n ((A j).core.symm y).val) 0
            let tail := ∫ y, (A j).kernel ((A j).core x).val z.1.1 y z.2 * (1 - q y)
              ∂sliceVolume (A j).metric z.2
            tail ∈ Ico 0 ε ∧ tail = 1 - ∫ y, (A j).pullbackKernel z.1.2 z.1.1 y z.2 * f n y
              ∂riemannianVolumeMeasure I M (R.base.metric z.2) := by
  have hdata s t has hst htb x := kernel_limit_earlier_integrable_mass_le_one
    L A has hst htb x (fun y => K x t y s)
    (fun y => hlim.tendsto_at (a := ((t, x), (s, y))) ⟨has, hst, htb⟩)
  have hmass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (R.base.metric s)) = 1 := by
    intro s t has hst htb x
    have hsb : s < b := hst.trans_le htb
    have hsSlab : Icc s b ⊆ D.carrier := fun r hr => hslab ⟨has.trans hr.1, hr.2⟩
    have hsRegular : Ioo s b ⊆ D.regular := fun r hr => hregular ⟨has.trans_lt hr.1, hr.2⟩
    have hsComplete : ∀ r ∈ Icc s b, RiemannianMetricComplete (I := I) (R.base.metric r) :=
      fun r hr => hcomplete r ⟨has.trans hr.1, hr.2⟩
    exact kernel_earlier_mass_eq_one_of_complete R hR has hsb.le hsSlab hsRegular hsComplete
      hg K hK (fun r hr => hforward s r has hr.1 hr.2.le)
      (fun r hr x y => (hdata s r has hr.1 hr.2 x).2.1 y)
      (fun r hr x => (hdata s r has hr.1 hr.2 x).2.2)
      (hbarrier s ⟨has, hsb⟩) t ⟨hst, htb⟩ x
  obtain ⟨f, hf, hmono, hplateau, hflim⟩ :=
    RicciFlow.Topology.Manifold.exists_smooth_compact_unit_tests (I := I) (M := M)
  refine ⟨hmass, f, hf, hmono, hplateau, hflim, ?_, ?_⟩
  · intro Q hQ hdom
    exact retained_kernel_eventual_uniform_test_deficit hg L A K hK.continuousOn hlim hmass
      f (fun n => (hf n).1.continuous) (fun n => (hf n).2.1) (fun n => (hf n).2.2)
      hmono hflim hQ hdom
  · intro Q hQ hdom
    exact retained_kernel_eventual_uniform_whole_cap_retention hg L A hcover K hK.continuousOn
      hlim hmass f (fun n => (hf n).1) (fun n => (hf n).2.1) (fun n => (hf n).2.2)
      hmono hflim hQ hdom

end RicciFlow.Analysis.Heat.Evolving
