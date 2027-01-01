/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularMetricHomothetiesFromPhysicalEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalProportionalAgeNashFromNativeLaw
import RicciFlow.VolumeDichotomy.ClosedPrescribedNativeMaximalCommonLaw

/-! # The original metric-homothety consumer with the actual proportional heat law -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry MeasureTheory
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual two-point heat and distinguished-density laws fill the
proportional-age entropy input of the original regular metric-homothety
consumer. Survivor-law production is independent and remains explicit at
only the exact two sample ages used. -/
theorem original_regular_metric_homotheties_from_prescribed_native_laws
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) (σ ∘ κ) =
        P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ)
    {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ j, ∃ y : (K j).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
        (K j).lim.toSpaceTime (y,⟨_,interior_subset ht⟩) = z)
    (image : (⋃ i,range (K i).lim.toSpaceTime) =
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let A : Set R.flow.RegularChart := range fun j => (K j).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (bamlerHn n) :=
      IsHConcentrated.restrict Q.flow
        (show Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) from
          dim.symm ▸ conc)
        inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    let V (s : Iio (0 : ℝ)) : Opens (SliceManifold R.flow s n) :=
      P.originalAtlasSliceDomain σ K s n
    (∀ (s t : R.times) (before : s < t) (y : R.flow.Slice t),
      R.flow.kernel s t before.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1) →
    ∀ (G : SmoothRiemannianMetric J X), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G F
      ∀ (e : (s : Iio (0 : ℝ)) → V s → X)
        (_ : ∀ s z, CoveredRegularSpacetime.nativePoint (e s z) = (z.val : R.flow.regularPart))
        (_ : ∀ s,range (e s) = {z | CoveredSpacetime.clock z = s}),
        let Vr (a : R.times) : Opens (SliceManifold R.flow a n) :=
          P.originalAtlasSliceDomain σ K a n
        let er (a : R.times) : Vr a → X := e ⟨a,a.property.1⟩
        let earlier (z : X) (θ : ℝ) (positive : 0 < θ) : R.times :=
          ⟨(1+θ)*CoveredSpacetime.clock z,by
            have neg : CoveredSpacetime.clock z < 0 := (interior_subset z.property.1).1
            have hn := mul_neg_of_pos_of_neg (by linarith : 0 < 1+θ) neg
            exact ⟨hn,full.ge (mem_Iic.mpr hn.le)⟩⟩
        (∀ (x : X) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1)
          (q : ℝ) (_ : q ∈ maximalIntegralCurveInterval Z x),
          HasPrescribedNativeMaximalCommonLaw R n Vr er Z
            (earlier x θ hθ.1) (earlier (maximalIntegralCurve Z x q) θ hθ.1)) →
        ∃ D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n,𝓡 n⟯ V t,
          (∀ s t x,e t (D s t x) = maximalIntegralCurve Z (e s x) ((t : ℝ)-s)) ∧
          (∀ r s t x,D s t (D r s x) = D r t x) ∧
          ∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
            ((SliceManifold.metric R.flow t n).restrictOpen (V t)) (D s t) =
            scaleMetric ((-(t : ℝ))/(-(s : ℝ)))
              (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
              ((SliceManifold.metric R.flow s n).restrictOpen (V s)) := by
  intro R ord n A X J c F V mass G prod Z e native fiber Vr er earlier common
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have consumer := P.original_regular_metric_homotheties_of_proportional_entropy
    dim full pole conc h17 hthree vanish good W anchor polePoint σ mono stable K cover
  apply consumer mass G prod e native fiber
  intro x θ hθ q alive y prior later
  obtain ⟨U,v,law,smooth,domain,hit,source,target⟩ := common x θ hθ q alive
  exact (P.original_proportional_age_nash_eq_of_prescribed_native_law
    vanish good dim full conc σ mono K image W er
    (fun a z => native ⟨a,a.property.1⟩ z) G prod x θ hθ q alive
    U v law smooth domain hit source target prior later).le

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
