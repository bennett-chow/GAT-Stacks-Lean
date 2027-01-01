/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredHighRadiusCompactClosure
import RicciFlow.VolumeDichotomy.ClosedOriginalProportionalEntropyRadius
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCompactContinuation
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalCharacteristicConservation

/-! # Continuation of the physical characteristics from the proportional heat law -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


private theorem pointedNashAt_equal_arguments {h : ℝ} {S : MetricFlowPair.{u} (Iic h)}
    (full : S.times = Iic h) {p q : S.flow.SpaceTime}
    {s : Iio (p.time : ℝ)} {t : Iio (q.time : ℝ)} (poles : p = q) (times : (s : ℝ) = t) :
    ambientPointedNashBefore S full p s = ambientPointedNashBefore S full q t := by
  subst q
  exact congrArg (ambientPointedNashBefore S full p) (Subtype.ext times)

/-- Preservation of the original pointed Nash entropy at proportional ages along the surviving
part of a physical trajectory forces that same trajectory to reach each negative time.
The conclusion holds pointwise, including starting points outside any conull carrier. -/
theorem original_maximal_characteristic_continues_of_proportional_entropy
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
      (R : (P.originalOpenPairs none).flow.SpaceTime → ℝ≥0∞)
      (agree : ∀ j (y : (K j).lim.Carrier) u, R ((K j).lim.toSpaceTime (y, u)) =
        P.originalAncientChartRadius σ (K j) u y)
    :
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let S := P.originalOpenPairs none
    let A := range fun j => (K j).lim
    let n := Module.finrank ℝ E
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let data := P.original_strict_past_setting full cc
    let hC := data.hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential S (data.ordConnected_times none) A n W
    let τ := CoveredSpacetime.clock (A := RegularChart.toRegularPartChart '' A) (n := n)
    let point (x : X) := P.originalOpenPoint none (CoveredRegularSpacetime.nativePoint x).val
    (∀ (s : S.times) (t : S.times) (before : s < t) (y : S.flow.Slice t),
      S.flow.kernel s t before.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1) →
    ∀ (Z : (z : X) → TangentSpace J z),
      ContMDiff J J.tangent ∞ (fun z => (⟨z,Z z⟩ : TangentBundle J X)) →
      (∀ z, mvfderiv J τ z (Z z) = 1) → (∀ z, mvfderiv J F z (Z z) = 0) →
      ∀ x : X,
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ q ∈ maximalIntegralCurveInterval Z x,
        let y := maximalIntegralCurve Z x q
        ∀ (prior : (1+θ)*τ x < (point x).time) (later : (1+θ)*τ y < (point y).time),
        ambientPointedNashBefore Q full (point x) ⟨(1+θ)*τ x,prior⟩ ≤
          ambientPointedNashBefore Q full (point y) ⟨(1+θ)*τ y,later⟩) →
      ∀ t : ℝ, t < 0 → t - τ x ∈ maximalIntegralCurveInterval Z x := by
  intro cc S A n X J data hC F τ point
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  intro mass Z smooth unit flat x entropy t past
  let origin := τ x
  have sx : origin < 0 := (interior_subset x.property.1).1
  let l := min t origin - 1
  let b := max t origin
  have bp : b < 0 := max_lt past sx
  let u := b/2
  have bu : b < u := by dsimp only [u]; linarith
  have up : u < 0 := div_neg_of_neg_of_pos bp zero_lt_two
  have sτ := CoveredRegularSpacetime.contMDiff_clock (A := A) (n := n) hC
  have sF := covered_distinguished_potential_joint_smooth S (data.ordConnected_times none)
    A n hC inter_subset_left W
  have smoothOne : ContMDiff J J.tangent 1 (fun y => (⟨y,Z y⟩ : TangentBundle J X)) :=
    smooth.of_le (by simp)
  have zero := zero_mem_maximalIntegralCurveInterval (smoothOne x)
  let γ := maximalIntegralCurve Z x
  let I := maximalIntegralCurveInterval Z x
  have der (q : ℝ) (hq : q ∈ I) : HasDerivAt (fun v => F (γ v)) 0 q := by
    simpa only [flat] using maximal_characteristic_cutoff_hasDerivAt Z smooth F sF x hq
  have conserve (q : ℝ) (hq : q ∈ I) : F (γ q) = F x := by
    have fixed := isOpen_maximalIntegralCurveInterval.is_const_of_deriv_eq_zero
      isPreconnected_maximalIntegralCurveInterval
      (fun v hv => (der v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (der v hv).deriv) hq zero
    simpa only [γ,maximalIntegralCurve_zero zero] using fixed
  obtain ⟨φ,hφ,hn,p,ox⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime x
  let d : φ.times := ⟨p.1,(interior_subset p.1.property).1⟩
  have atOrigin : P.originalOpenPoint none (φ.toSpaceTime (p.2,d)) = point x := by
    rw [← ox]
    rfl
  have ot : (d : ℝ) = τ x := by rw [← ox]; rfl
  obtain ⟨θ,within,prior,chooseFloor⟩ :=
    P.original_uniform_radius_at_poles_preserving_proportional_entropy hdim full pole
      conc h17 hthree φ p.2 d (interior_subset p.1.property) zero_lt_one
  obtain ⟨m,mp,lower⟩ := chooseFloor b bp
  let sub := {z : X | τ z ∈ Ioo l u ∧ F z < F x + 1 ∧
    ENNReal.ofReal m < R (CoveredRegularSpacetime.nativePoint z).val}
  have compact := P.original_covered_high_radius_potential_sublevel_compact_closure
    hdim full pole conc h17 hthree hε good W anchor polePoint σ mono stable K cover R agree
    l u (F x+1) m up mp
  have start : min t origin - origin ≤ 0 := sub_nonpos.mpr (min_le_right _ _)
  have finish : 0 ≤ b - origin := sub_nonneg.mpr (le_max_right _ _)
  have alive := maximal_characteristic_continues_on_compact_band Z
    smoothOne x start finish
    (K := closure sub) compact (by
      intro q hq
      let y := γ q
      have clock : τ y = origin + q :=
        maximal_characteristic_physical_clock Z smooth τ sτ unit x hq.2
      have lowerTime : l < τ y := by
        rw [clock]
        dsimp only [l]
        linarith only [hq.1.1]
      have upperTime : τ y ≤ b := by rw [clock]; linarith only [hq.1.2]
      refine subset_closure (show y ∈ sub from ⟨⟨lowerTime,upperTime.trans_lt bu⟩,
        (conserve q hq.2).trans_lt (lt_add_one _),?_⟩)
      obtain ⟨_,⟨i,rfl⟩,height,w,endpt⟩ :=
        CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime y
      let ψ := (K i).lim
      let v : ψ.times := ⟨w.1,(interior_subset w.1.property).1⟩
      have vtime : (v : ℝ) = τ y := by rw [← endpt]; rfl
      have vneg := vtime.le.trans upperTime |>.trans_lt bp
      have before : (1+θ)*(v : ℝ) < v := by nlinarith [mul_neg_of_pos_of_neg within.1 vneg]
      let s : S.times := ⟨(1+θ)*(v : ℝ),(P.originalOpenPairs_times full none).ge
        (show (1+θ)*(v : ℝ) < 0 from before.trans vneg)⟩
      have nash := entropy θ within q hq.2
      have bound := lower σ mono K (K i) w.2 v (vtime.le.trans upperTime) s rfl before
        (mass s _ before _) (by
          have eqy : P.originalOpenPoint none (ψ.toSpaceTime (w.2,v)) = point y := by
            rw [← endpt]
            rfl
          have ht' : (1+θ)*τ x < (point x).time := by
            change (1+θ)*τ x < τ x
            nlinarith [mul_neg_of_pos_of_neg within.1 sx]
          have hv' : (1+θ)*τ y < (point y).time := by
            change (1+θ)*τ y < τ y
            nlinarith [mul_neg_of_pos_of_neg within.1 (upperTime.trans_lt bp)]
          have first := pointedNashAt_equal_arguments full
            (p := P.originalOpenPoint none (φ.toSpaceTime (p.2,d))) (q := point x)
            (s := ⟨(1+θ)*(d : ℝ),prior⟩) (t := ⟨(1+θ)*τ x,ht'⟩) atOrigin
            (congrArg (fun a : ℝ => (1+θ)*a) ot)
          have last := pointedNashAt_equal_arguments full
            (p := P.originalOpenPoint none (ψ.toSpaceTime (w.2,v))) (q := point y)
            (s := ⟨(s : ℝ),before⟩) (t := ⟨(1+θ)*τ y,hv'⟩) eqy
            (congrArg (fun a : ℝ => (1+θ)*a) vtime)
          exact first.le.trans ((nash ht' hv').trans last.ge))
      have same : (CoveredRegularSpacetime.nativePoint y).val = ψ.toSpaceTime (w.2,v) := by
        rw [← endpt]
        rfl
      exact bound.trans_eq ((agree i w.2 v).symm.trans (congrArg R same).symm))
  exact alive ⟨sub_le_sub_right (min_le_left _ _) _,sub_le_sub_right (le_max_left _ _) _⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
