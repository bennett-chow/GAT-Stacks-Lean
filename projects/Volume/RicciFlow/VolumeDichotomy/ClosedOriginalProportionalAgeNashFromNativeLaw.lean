/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCalibratedCharacteristicNativeData
import RicciFlow.VolumeDichotomy.ClosedOriginalCommonNativeTrajectoryLaw
import RicciFlow.VolumeDichotomy.ClosedNativeSliceDimensionTransport

/-! # Proportional-age original entropy on the prescribed surviving native law -/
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

private theorem proportional_pointedNash_equal_arguments {h : ℝ}
    {S : MetricFlowPair.{u} (Iic h)} (full : S.times = Iic h)
    {p q : S.flow.SpaceTime} {s : Iio (p.time : ℝ)} {t : Iio (q.time : ℝ)}
    (poles : p = q) (times : (s : ℝ) = t) :
    ambientPointedNashBefore S full p s = ambientPointedNashBefore S full q t := by
  subst q
  exact congrArg (ambientPointedNashBefore S full p) (Subtype.ext times)

/-- The original pointed entropy is equal at the two exact proportional
sample ages. The only measure input is the output of the prescribed native
survivor-law interface at those very sample clocks. The actual characteristic
is derived from the same time-product metric and distinguished potential.
No global maps, continuation, metric homothety, or entropy law is assumed. -/
theorem original_proportional_age_nash_eq_of_prescribed_native_law
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (image : (⋃ i, range (K i).lim.toSpaceTime) =
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ) (W : ℝ) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n := Module.finrank ℝ E
    let A : Set R.flow.RegularChart := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn n) :=
      IsHConcentrated.restrict Q.flow
        (show Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)) from
          dim.symm ▸ conc)
        inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    let V (a : R.times) : Opens (SliceManifold R.flow a n) :=
      P.originalAtlasSliceDomain σ K a n
    ∀ (emb : (a : R.times) → V a → X)
      (_ : ∀ a z, CoveredRegularSpacetime.nativePoint (emb a z) = (z.val : R.flow.regularPart))
      (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G),
      let Z := CoveredSpacetime.characteristic G F
      ∀ (p : X) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1)
        (q : ℝ) (_ : q ∈ maximalIntegralCurveInterval Z p),
        let y := maximalIntegralCurve Z p q
        let s : R.times := ⟨(1+θ)*CoveredSpacetime.clock p, by
          have neg : CoveredSpacetime.clock p < 0 := (interior_subset p.property.1).1
          have hn := mul_neg_of_pos_of_neg (by linarith [hθ.1] : 0 < 1+θ) neg
          exact ⟨hn,full.ge (mem_Iic.mpr hn.le)⟩⟩
        let t : R.times := ⟨(1+θ)*CoveredSpacetime.clock y, by
          have neg : CoveredSpacetime.clock y < 0 := (interior_subset y.property.1).1
          have hn := mul_neg_of_pos_of_neg (by linarith [hθ.1] : 0 < 1+θ) neg
          exact ⟨hn,full.ge (mem_Iic.mpr hn.le)⟩⟩
        ∀ (U : Opens (V s)) (v : U → V t) (law : Measure U),
          ContMDiff (𝓡 n) (𝓡 n) ∞ v →
          (∀ z, z ∈ U ↔ (t : ℝ)-s ∈ maximalIntegralCurveInterval Z (emb s z)) →
          (∀ z : U, emb t (v z) = maximalIntegralCurve Z (emb s z.val) ((t : ℝ)-s)) →
          law.map (fun z : U => SliceManifold.toSlice s.2 z.val.val) =
            (R.conjugate.probability s : Measure _) →
          law.map (fun z : U => SliceManifold.toSlice t.2 (v z).val) =
            (R.conjugate.probability t : Measure _) →
          ∀ (prior : (1+θ)*CoveredSpacetime.clock p <
              (P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint p).val).time)
            (later : (1+θ)*CoveredSpacetime.clock y <
              (P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint y).val).time),
            ambientPointedNashBefore Q full
              (P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint p).val)
              ⟨(1+θ)*CoveredSpacetime.clock p,prior⟩ =
            ambientPointedNashBefore Q full
              (P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint y).val)
              ⟨(1+θ)*CoveredSpacetime.clock y,later⟩ := by
  intro R ord n A X J c F V emb native G prod Z p θ hθ q alive y s t U v law sv domain
    hit source target prior later
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let (a : R.times) (k : ℕ) : BorelSpace (SliceManifold R.flow a k) := borelSpace_borelOf _
  let : BorelSpace (V s) := inferInstance
  let : BorelSpace U := inferInstance
  obtain ⟨smooth,unit,field⟩ := covered_time_product_characteristic_native_data
    R ord inter_subset_left A n c W G prod
  let r := CoveredSpacetime.clock y / CoveredSpacetime.clock p
  have negP : CoveredSpacetime.clock p < 0 := (interior_subset p.property.1).1
  have negY : CoveredSpacetime.clock y < 0 := (interior_subset y.property.1).1
  have positive : 0 < r := div_pos_of_neg_of_neg negY negP
  have poleScale : r*CoveredSpacetime.clock p = CoveredSpacetime.clock y :=
    div_mul_cancel₀ _ (ne_of_lt negP)
  have sampleScale : (t : ℝ) = r*(s : ℝ) := by
    change (1+θ)*CoveredSpacetime.clock y = r*((1+θ)*CoveredSpacetime.clock p)
    rw [← poleScale]
    ring
  have clock := maximal_characteristic_physical_clock Z smooth CoveredSpacetime.clock
    (CoveredRegularSpacetime.contMDiff_clock c) unit p alive
  have delta : r*CoveredSpacetime.clock p-CoveredSpacetime.clock p = q := by
    rw [poleScale,clock]
    ring
  have aliveP : r*CoveredSpacetime.clock p-CoveredSpacetime.clock p ∈
      maximalIntegralCurveInterval Z p := delta.symm ▸ alive
  have aliveSource : ∀ᵐ z ∂law, r*(s : ℝ)-s ∈
      maximalIntegralCurveInterval Z (emb s z.val) := by
    apply Filter.Eventually.of_forall
    intro z
    rw [← sampleScale]
    exact (domain z.val).mp z.property
  have nativeTarget : ∀ᵐ z ∂law, CoveredRegularSpacetime.nativePoint
      (maximalIntegralCurve Z (emb s z.val) (r*(s : ℝ)-s)) =
        (nativeSliceDimensionCast R.flow (t : ℝ) dim (v z).val : R.flow.regularPart) := by
    apply Filter.Eventually.of_forall
    intro z
    rw [← sampleScale,← hit z]
    exact (native t (v z)).trans (nativeSliceDimensionCast_native R.flow (t : ℝ) dim (v z).val).symm
  have consumer := P.original_pointed_nash_eq_on_actual_common_maximal_characteristics
    vanish good dim full (dim.symm ▸ conc) σ mono σ mono K image W
  have result := consumer Z smooth unit field p s t prior r positive sampleScale aliveP law
    (fun z : U => nativeSliceDimensionCast R.flow (s : ℝ) dim z.val.val)
    (fun z : U => nativeSliceDimensionCast R.flow (t : ℝ) dim (v z).val)
    ((nativeSliceDimensionCast_continuous R.flow (s : ℝ) dim).comp
      (continuous_subtype_val.comp continuous_subtype_val)).measurable
    ((nativeSliceDimensionCast_continuous R.flow (t : ℝ) dim).comp
      (continuous_subtype_val.comp sv.continuous)).measurable
    (fun z : U => emb s z.val)
    (fun z => (native s z.val).trans
      (nativeSliceDimensionCast_native R.flow (s : ℝ) dim z.val.val).symm)
    aliveSource nativeTarget
    (by
      change law.map (fun z : U => SliceManifold.toSlice (F := R.flow) (n := 4) s.2
        (nativeSliceDimensionCast R.flow (s : ℝ) dim z.val.val)) =
          (R.conjugate.probability s : Measure _)
      simp only [nativeSliceDimensionCast_toSlice]
      exact source)
    (by
      change law.map (fun z : U => SliceManifold.toSlice (F := R.flow) (n := 4) t.2
        (nativeSliceDimensionCast R.flow (t : ℝ) dim (v z).val)) =
          (R.conjugate.probability t : Measure _)
      simp only [nativeSliceDimensionCast_toSlice]
      exact target)
  apply result.trans
  apply proportional_pointedNash_equal_arguments full
  · exact congrArg (fun z : X => P.originalOpenPoint none
      (CoveredRegularSpacetime.nativePoint z).val)
      (congrArg (maximalIntegralCurve Z p) delta)
  · rfl

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
