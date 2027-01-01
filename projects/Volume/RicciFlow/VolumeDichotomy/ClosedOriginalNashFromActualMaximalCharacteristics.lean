/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalTwoPointHeatDilation
import RicciFlow.VolumeDichotomy.ClosedOriginalCharacteristicDensityDilation
import RicciFlow.VolumeDichotomy.ClosedOriginalNashFromSimultaneousDensityDilation

/-! # The actual two-density input on one original full-measure characteristic domain -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual ordinary and distinguished dilation producers supply both
inputs to the original Nash consumer on the same full-measure native
characteristics. The hypotheses specify genuine surviving trajectories and
probability pushforwards and the exact atlas image. Every smooth witness
is recovered on the selected original presentation; no kernel or density
scaling is assumed. -/
theorem original_pointed_nash_eq_on_actual_common_maximal_characteristics
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (τ : ℕ → ℕ) (monoτ : StrictMono τ)
    (σ : ℕ → ℕ) (monoσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (image : (⋃ i, range (K i).lim.toSpaceTime) =
      P.originalSelectedSmoothLocus full conc τ) (W : ℝ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
      IsHConcentrated.restrict Q.flow conc inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    ∀ (Z : (p : X) → TangentSpace J p)
      (smooth : ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)))
      (unit : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2))
      (p : X) (s t : R.times) (sp : (s : ℝ) < CoveredSpacetime.clock p)
      (r : ℝ) (positive : 0 < r) (sampleClock : (t : ℝ) = r*(s : ℝ))
      (aliveP : r*CoveredSpacetime.clock p-CoveredSpacetime.clock p ∈
        maximalIntegralCurveInterval Z p)
      {U : Type*} [MeasurableSpace U] (law : Measure U)
      (e : U → SliceManifold R.flow s 4) (j : U → SliceManifold R.flow t 4)
      (_ : Measurable e) (_ : Measurable j) (x : U → X)
      (_ : ∀ u, CoveredRegularSpacetime.nativePoint (x u) = (e u : R.flow.regularPart))
      (_ : ∀ᵐ u ∂law, r*(s : ℝ)-s ∈ maximalIntegralCurveInterval Z (x u))
      (_ : ∀ᵐ u ∂law, CoveredRegularSpacetime.nativePoint
        (maximalIntegralCurve Z (x u) (r*(s : ℝ)-s)) = (j u : R.flow.regularPart))
      (_ : law.map ((SliceManifold.toSlice (F := R.flow) (n := 4) s.2) ∘ e) =
        (R.conjugate.probability s : Measure _))
      (_ : law.map ((SliceManifold.toSlice (F := R.flow) (n := 4) t.2) ∘ j) =
        (R.conjugate.probability t : Measure _)),
      let q := maximalIntegralCurve Z p
        (r*CoveredSpacetime.clock p-CoveredSpacetime.clock p)
      ambientPointedNashBefore Q full
        (P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint p).val) ⟨s,sp⟩ =
      ambientPointedNashBefore Q full
        (P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint q).val)
        ⟨t,by
          have cq := maximal_characteristic_physical_clock Z smooth CoveredSpacetime.clock
            (CoveredRegularSpacetime.contMDiff_clock c) unit p aliveP
          change (t : ℝ) < CoveredSpacetime.clock q
          rw [cq,sampleClock]
          nlinarith [mul_lt_mul_of_pos_left sp positive]⟩ := by
  intro R ord n A X J c F Z smooth unit field p s t sp r positive sampleClock
    aliveP U mU law e j me mj x nativeSource aliveSource nativeTarget source target q
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let D := P.subsequence τ monoτ.tendsto_atTop
  have smoothD (z : X) : (CoveredRegularSpacetime.nativePoint z).val ∈
      D.originalOpenSmoothLocus full conc := by
    apply P.originalSelectedSmoothLocus_mem_subsequence full conc τ monoτ
    rw [← image]
    obtain ⟨φ,⟨i,rfl⟩,hn,p,rfl⟩ :=
      CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
    exact mem_iUnion.mpr ⟨i,⟨(p.2,⟨p.1,(interior_subset p.1.property).1⟩),rfl⟩⟩
  have goodD : ∀ᶠ i in atTop, D.rowAlmostSelfsimilar i 0 (D.pole i) (ε (τ i)) 1 := by
    filter_upwards [monoτ.tendsto_atTop.eventually good] with i hi
    simpa only [D,subsequence,rowAlmostSelfsimilar] using hi
  have poleClock : CoveredSpacetime.clock q = r*CoveredSpacetime.clock p := by
    rw [maximal_characteristic_physical_clock Z smooth CoveredSpacetime.clock
      (CoveredRegularSpacetime.contMDiff_clock c) unit p aliveP]
    ring
  have sourceClock (u : U) : CoveredSpacetime.clock (x u) = (s : ℝ) :=
    (congrArg (fun z : R.flow.regularPart => (z.val.time : ℝ)) (nativeSource u)).trans
      (SliceManifold.time_val (e u))
  apply P.original_pointed_nash_eq_of_common_simultaneous_density_dilation
    full (CoveredRegularSpacetime.nativePoint p).val (CoveredRegularSpacetime.nativePoint q).val
    s t sp positive poleClock sampleClock law e j me mj source target
  · filter_upwards [aliveSource,nativeTarget] with u alive hit
    have prior : CoveredSpacetime.clock (x u) < CoveredSpacetime.clock p :=
      (sourceClock u).symm ▸ sp
    have alive' : r*CoveredSpacetime.clock (x u)-CoveredSpacetime.clock (x u) ∈
        maximalIntegralCurveInterval Z (x u) := by rw [sourceClock]; exact alive
    have ordinary := D.original_maximal_characteristic_two_point_heat_dilation
      (vanish.comp monoτ.tendsto_atTop) goodD dim full conc A W smoothD
      Z smooth unit field (x u) p prior r
      positive alive' aliveP
    rw [sourceClock u] at ordinary
    simp only [nativeSource u,hit] at ordinary
    change R.flow.regularPartHeatKernel (CoveredRegularSpacetime.nativePoint p).val
      (⟨s,SliceManifold.toSlice s.2 (e u)⟩ : R.flow.SpaceTime) = r^2 *
        R.flow.regularPartHeatKernel (CoveredRegularSpacetime.nativePoint q).val
          (⟨t,SliceManifold.toSlice t.2 (j u)⟩ : R.flow.SpaceTime)
    rw [SliceManifold.mk_toSlice s.2 (e u),SliceManifold.mk_toSlice t.2 (j u)]
    exact ordinary
  · filter_upwards [aliveSource,nativeTarget] with u alive hit
    have density := P.original_maximal_characteristic_four_dimensional_density_dilation
      dim full conc vanish good σ monoσ K W Z smooth field (x u) (r*(s : ℝ)-s) alive
      r positive
    have clock : CoveredSpacetime.clock
        (maximalIntegralCurve Z (x u) (r*(s : ℝ)-s)) = r*CoveredSpacetime.clock (x u) := by
      rw [maximal_characteristic_physical_clock Z smooth CoveredSpacetime.clock
        (CoveredRegularSpacetime.contMDiff_clock c) unit (x u) alive,sourceClock u]
      ring
    have distinguished := density clock
    simpa only [nativeSource u,hit] using distinguished

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
