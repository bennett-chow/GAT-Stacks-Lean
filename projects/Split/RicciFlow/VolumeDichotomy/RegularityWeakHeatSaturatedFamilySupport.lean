/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatSaturatedFamily

/-! # The common saturated support has genuine raw weak-heat gaps -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One closed bad-time set for every bounded saturation and every compact
spacetime test. The common good neighborhood is selected before the index. -/
def regularitySaturatedFamilyBadTimes
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    (A B : ℝ) (O : Set M) : Set (Ioo A B) :=
  weakHeatTimeFamilySupport (fun
    (i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O) (t : Ioo A B) =>
      weakHeatTimePrimitive (regularitySaturatedFamilySamples q u (Ioo A B) O i)
        (regularitySaturatedFamilySources q G u (Ioo A B) O i) A t.val)

theorem regularitySaturatedFamilyBadTimes_isClosed
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    (A B : ℝ) (O : Set M) :
    IsClosed (regularitySaturatedFamilyBadTimes q G u A B O) :=
  weakHeatTimeFamilySupport_isClosed _

/-- Each complementary slab of the actual common family support satisfies
the raw distributional heat equation for every compact spacetime test.
Continuity is required only of bounded samples, never of raw `u` pairings. -/
theorem regularitySaturatedFamily_distributional_heat_on_common_gap
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {A B a b : ℝ} {O : Set M} (hAB : A < B)
    (hU : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
      ContinuousOn (regularitySaturatedFamilySamples q u (Ioo A B) O i) (Ioo A B))
    (hq : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
      IntervalIntegrable (regularitySaturatedFamilySources q G u (Ioo A B) O i) volume A B)
    (ha : a ∈ Ioo A B) (hb : b ∈ Ioo A B) (hab : a < b)
    (hgap : Disjoint (Subtype.val '' regularitySaturatedFamilyBadTimes q G u A B O)
      (Ioo a b))
    (hloc : LocallyIntegrableOn (uncurry u) (Ioo a b ×ˢ O)
      ((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)))
    (hint : RegularitySaturatedFamilyTestIntegrability q G u (Ioo a b) O) :
    DistributionalHeatEquationOn q G u (Ioo a b) O := by
  apply regularitySaturatedFamily_distributional_heat_on_good_gap q G u ha hb hab hgap
    ?_ hloc hint
  intro i s hs t ht hst hdis
  exact weakHeatTime_family_FTC_on_common_support_gap hAB hU hq hs ht hst hdis i

/-- The simultaneous retained-time identity removes the one common bad set.
The patch is selected before the amplitude and the full spacetime test. -/
theorem regularitySaturatedFamilyBadTimes_eq_empty_of_retained_patches
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {A B : ℝ} {O : Set M} (hAB : A < B)
    (hU : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
      ContinuousOn (regularitySaturatedFamilySamples q u (Ioo A B) O i) (Ioo A B))
    (hq : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
      IntervalIntegrable (regularitySaturatedFamilySources q G u (Ioo A B) O i) volume A B)
    (hpatch : ∀ S : Set (Ioo A B), IsClosed S → S.Nonempty →
      (∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
        WeakHeatTimeGapFTCOff (regularitySaturatedFamilySamples q u (Ioo A B) O i)
          (regularitySaturatedFamilySources q G u (Ioo A B) O i) S) →
      ∃ V : Set (Ioo A B), IsOpen V ∧ (S ∩ V).Nonempty ∧
        ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
          WeakHeatTimeRetainedIdentityPatch
            (regularitySaturatedFamilySamples q u (Ioo A B) O i)
            (regularitySaturatedFamilySources q G u (Ioo A B) O i) S V) :
    regularitySaturatedFamilyBadTimes q G u A B O = ∅ :=
  (weakHeatTime_family_equations_of_retained_patches hAB hU hq hpatch).1

/-- Once the common bad set is empty, bounded-sample continuity at both
slab ends extends the genuine FTC to those ends. Consequently every actual
compact spacetime test has zero raw distributional defect on the full slab. -/
theorem regularitySaturatedFamily_distributional_heat_of_empty_common_support
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {A B : ℝ} {O : Set M} (hAB : A < B)
    (hU : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
      ContinuousOn (regularitySaturatedFamilySamples q u (Ioo A B) O i) (Icc A B))
    (hq : ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo A B) O,
      IntervalIntegrable (regularitySaturatedFamilySources q G u (Ioo A B) O i) volume A B)
    (hempty : regularitySaturatedFamilyBadTimes q G u A B O = ∅)
    (hloc : LocallyIntegrableOn (uncurry u) (Ioo A B ×ˢ O)
      ((volume : Measure ℝ).prod (riemannianVolumeMeasure 𝓘(ℝ, E) M q)))
    (hint : RegularitySaturatedFamilyTestIntegrability q G u (Ioo A B) O) :
    DistributionalHeatEquationOn q G u (Ioo A B) O := by
  apply regularitySaturatedFamily_distributional_heat_of_endpoint_FTC q G u hAB.le hloc hint
  intro i
  let U := regularitySaturatedFamilySamples q u (Ioo A B) O i
  let Q := regularitySaturatedFamilySources q G u (Ioo A B) O i
  let H := weakHeatTimePrimitive U Q A
  have hH : ContinuousOn H (Icc A B) := by
    apply (hU i).sub
    simpa only [uIcc_of_le hAB.le] using
      (intervalIntegral.continuousOn_primitive_interval' (hq i) (a := A) (by simp))
  have hlocal : IsLocallyConstant (fun t : Ioo A B => H t.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_contra ht
    have htS := weakHeatTimePrimitiveSupport_subset_familySupport
      (fun j (s : Ioo A B) => weakHeatTimePrimitive
        (regularitySaturatedFamilySamples q u (Ioo A B) O j)
        (regularitySaturatedFamilySources q G u (Ioo A B) O j) A s.val) i ht
    change t ∈ regularitySaturatedFamilyBadTimes q G u A B O at htS
    rw [hempty] at htS
    exact htS
  have heq := weakHeatTime_eq_endpoints_of_constant_gap hAB hH hlocal
  change U A - (∫ t in A..A, Q t) = U B - (∫ t in A..B, Q t) at heq
  simp only [intervalIntegral.integral_same, sub_zero] at heq
  change (∫ t in A..B, Q t) = U B - U A
  linarith

end RicciFlow.VolumeDichotomy
