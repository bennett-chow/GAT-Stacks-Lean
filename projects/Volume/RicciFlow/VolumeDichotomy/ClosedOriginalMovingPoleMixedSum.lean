/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactTestHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalPrescribedContinuousHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingPoleProbability
import RicciFlow.VolumeDichotomy.ClosedMovingMeasureCompactSeed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # Mixed finite compact seeds on the original moving-pole transitions -/

noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open MeasureTheory DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A uniformly continuous height observable, in particular cosine, multiplies
the whole physical compact partition sum before heat integration. The same
coordinate, row maps, subsequence and moving poles occur on both sides. -/
theorem original_moving_pole_mixed_chart_sum (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {J : Type*} [Fintype J]
    (K : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∃ off : ℕ, ∀ (θ : ℕ → ℕ), StrictMono θ →
      let row i := θ (i + off)
      ∀ (τ : (R none).times) (ht : ∀ j, τ.val ∈ interior (K j).lim.times)
        (_p : ∀ j, (K j).lim.Carrier) (a : ∀ j, ℕ → (K j).lim.Carrier → N),
      (∀ j, ∀ᶠ i in atTop, ∃ hi : τ.val ∈ ((K j).chart (row i)).times, ∀ x,
        a j i x = (((K j).chart (row i)).slice ⟨τ.val,hi⟩ ((K j).toCarrier (row i) x)).val) →
      ∀ (_da : ∀ j i, IsLocalDiffeomorph (𝓡 (K j).lim.dim) 𝓘(ℝ, E) ∞ (a j i))
        (_ia : ∀ j i, Injective (a j i)) (f : ∀ j, (K j).lim.Carrier → ℝ),
      (∀ j, ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ (f j)) →
      (∀ j, HasCompactSupport (f j)) →
      ∀ (Y : ℕ → N → ℝ) (u : ∀ j, (K j).lim.Carrier → ℝ),
      (∀ᶠ i in atTop, Continuous (Y i)) →
      (∀ j, TendstoLocallyUniformly (fun i => Y i ∘ a j i) (u j) atTop) →
      ∀ (χ : ℝ → ℝ), UniformContinuous χ →
      ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
      C.PointConvergesWithin (fun o => (extend x xs o).time)
        (fun o => (extend x xs o).point) S → ∀ bt : τ.val < (x.time : ℝ),
      let μ := (R none).flow.kernel τ x.time bt.le x.point
      let ν i := conjugateKernelMeasure (P.metric (σ (row i)))
        (P.originalKernel (σ (row i))) (xs (row i)).time (xs (row i)).point.val τ.val
      let b j := (K j).lim.slice ⟨τ.val,interior_subset (ht j)⟩
      let F i z := ∑ j, (a j i).extend (f j) 0 z
      Tendsto (fun i => ∫ z, F i z * χ (Y i z) ∂ν i) atTop
        (𝓝 (∫ z, ∑ j, (b j).extend (fun y => f j y * χ (u j y)) 0 z ∂μ)) := by
  classical
  intro R C
  obtain ⟨off,heat⟩ := P.original_heat_of_prescribed_continuous_chart_seed full conc σ hσ K
  refine ⟨off,?_⟩
  intro θ hθ row τ ht p a arow da ia f sf cf Y u cY cv χ cχ x xs S conv bt μ ν b F
  let : BorelSpace N := ⟨rfl⟩
  have strict : StrictMono row := hθ.comp fun _ _ lt => Nat.add_lt_add_right lt off
  have prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i) :=
    P.original_moving_pole_transition_probability σ row hσ strict τ x xs S conv bt
  have pullContinuous j : ∀ᶠ i in atTop, Continuous (Y i ∘ a j i) := by
    filter_upwards [cY] with i ci
    exact ci.comp (da j i).contMDiff.continuous
  have cu j : Continuous (u j) := (cv j).continuous (pullContinuous j).frequently
  let v j y := f j y * χ (u j y)
  have cvj j : Continuous (v j) := (sf j).continuous.mul (cχ.continuous.comp (cu j))
  have hv j : HasCompactSupport (v j) := (cf j).mul_right
  have one j : Tendsto (fun i => ∫ z, (a j i).extend (f j) 0 z * χ (Y i z) ∂ν i) atTop
      (𝓝 (∫ z, (b j).extend (v j) 0 z ∂μ)) := by
    let : BorelSpace (K j).lim.Carrier := ⟨rfl⟩
    let ψ i y := f j y * χ (Y i (a j i y))
    have identity i : (a j i).extend (ψ i) 0 =
        fun z => (a j i).extend (f j) 0 z * χ (Y i z) := by
      funext z
      by_cases hit : z ∈ range (a j i)
      · obtain ⟨y,rfl⟩ := hit
        simp only [(ia j i).extend_apply,ψ]
      · simp only [extend_apply' _ (0 : N → ℝ) _ hit,Pi.zero_apply,zero_mul]
    have fixedWeight : TendstoLocallyUniformly (fun _ : ℕ => f j) (f j) atTop :=
      fun U hU _ => ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hU⟩
    have convergence : TendstoLocallyUniformly ψ (v j) atTop := fixedWeight.mul₀
      (cχ.comp_tendstoLocallyUniformly (cv j)) (sf j).continuous
      (cχ.continuous.comp (cu j))
    have error := closedSeed_uniform_error_of_compact_support ψ (v j) (cf j) convergence
      (.of_forall fun i y hy => by
        dsimp only [ψ]
        rw [show f j y = 0 from image_eq_zero_of_notMem_tsupport hy,zero_mul])
      (fun y hy => by
        dsimp only [v]
        rw [show f j y = 0 from image_eq_zero_of_notMem_tsupport hy,zero_mul])
    have intψ : ∀ᶠ i in atTop, Integrable ((a j i).extend (ψ i) 0) (ν i) := by
      filter_upwards [prob,cY] with i hp ci
      let : IsProbabilityMeasure (ν i) := hp
      rw [identity]
      exact ((closedLine_compact_chart_seed_smooth (a j i) (da j i) (ia j i)
        (sf j) (cf j)).continuous.mul (cχ.continuous.comp ci)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have intv : ∀ᶠ i in atTop, Integrable ((a j i).extend (v j) 0) (ν i) := by
      filter_upwards [prob] with i hp
      let : IsProbabilityMeasure (ν i) := hp
      exact closedKernel_integrable_extended_compact_seed (a j i)
        (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
          (da j i).contMDiff.continuous (ia j i) (da j i).isOpenMap).measurableEmbedding
        (v j) (cvj j) (hv j) (ν i)
    have limit := closedKernel_varying_seed_integral_of_uniform_error (a j) (ia j) ν ψ (v j)
      (∫ z, (b j).extend (v j) 0 z ∂μ) prob intψ intv error
      (heat θ hθ j τ.val (ht j) ⟨p j⟩ (a j) (arow j) (v j) (cvj j) (hv j) x xs S conv bt)
    simpa only [identity] using limit
  have itg j : Integrable ((b j).extend (v j) 0) μ := by
    let : BorelSpace (K j).lim.Carrier := ⟨rfl⟩
    exact closedKernel_integrable_extended_compact_seed (b j)
      ((K j).lim.measurableEmbedding_slice_of_sigmaCompact (interior_subset (ht j)))
      (v j) (cvj j) (hv j) μ
  rw [integral_finsetSum _ (fun j _ => itg j)]
  apply (tendsto_finsetSum Finset.univ (fun j _ => one j)).congr'
  filter_upwards [prob,cY] with i hp ci
  let : IsProbabilityMeasure (ν i) := hp
  have ints j : Integrable (fun z => (a j i).extend (f j) 0 z * χ (Y i z)) (ν i) :=
    ((closedLine_compact_chart_seed_smooth (a j i) (da j i) (ia j i) (sf j) (cf j)).continuous.mul
      (cχ.continuous.comp ci)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ (fun j _ => ints j)]
  exact integral_congr_ae (.of_forall fun z => (Finset.sum_mul _ _ _).symm)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
