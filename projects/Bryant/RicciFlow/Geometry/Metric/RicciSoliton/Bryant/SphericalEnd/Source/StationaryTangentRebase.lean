/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryRescaledTranslation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedBasepointTangent
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit

/-! # Measured tangent flows at infinity are independent of stationary base time -/
noncomputable section
open Set Filter Function MeasureTheory Topology TopologicalSpace ProbabilityTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
universe u v
namespace BryantBlueprint.SphericalEnd
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] [SigmaCompactSpace X] {F : MetricFlow.{v} (Iio (0 : ℝ))}
    {e : SliceCoordinates X F} {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop}
    {L : (X → ℝ) → X → ℝ} (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (hsup : ∀ t, F.sliceSupport t = univ)
    (b b' : Iio (0 : ℝ)) (x₀ : X) (c : ℝ≥0) [NeZero c]

include he hcut hsup in
/-- An exact measured isometry of the two restricted pointed rescalings, for every
common window and every dilation, with all the same stationary spatial coordinates. -/
def stationaryRescaledWindowIsometry (K : Set ℝ)
    (h1 : K ⊆ parabolicTimes (Iio 0 ∩ Iic (b : ℝ)) c (-((c : ℝ) ^ 2 * b)))
    (h2 : K ⊆ parabolicTimes (Iio 0 ∩ Iic (b' : ℝ)) c (-((c : ℝ) ^ 2 * b'))) :
    ((F.rescaledPointedPair b (e b x₀) c).restrict h1).AEIsometry
      ((F.rescaledPointedPair b' (e b' x₀) c).restrict h2) := by
  let R := F.rescaledPointedPair b (e b x₀) c
  let S := F.rescaledPointedPair b' (e b' x₀) c
  let T := K ∩ Iio 0
  have hs : T ⊆ (R.restrict h1).times := fun t ht => ⟨ht.1,
    (stationaryRescaled_times e b x₀ c).symm ▸ ht.2⟩
  have ht : T ⊆ (S.restrict h2).times := fun t ht => ⟨ht.1,
    (stationaryRescaled_times e b' x₀ c).symm ▸ ht.2⟩
  let u (t : T) : R.times := ⟨t,(hs t.2).2⟩
  let v (t : T) : S.times := ⟨t,(ht t.2).2⟩
  let j (t : T) := stationaryRescaledSliceIsometry e he hsup b x₀ c b' (u t) (v t)
  refine { times := T, subset_left := hs, subset_right := ht
           null_left := ?_, null_right := ?_
           iso := {slice := j, map_kernel := ?_}
           map_probability := ?_ }
  · rw [sdiff_eq_empty.mpr,measure_empty]
    intro t h
    exact ⟨h.1, (stationaryRescaled_times e b x₀ c) ▸ h.2⟩
  · rw [sdiff_eq_empty.mpr,measure_empty]
    intro t h
    exact ⟨h.1, (stationaryRescaled_times e b' x₀ c) ▸ h.2⟩
  · intro a w haw x
    rcases lt_or_eq_of_le haw with h | rfl
    · exact stationaryRescaledSliceIsometry_map_kernel e he hsup b x₀ c hcut b'
        (u a) (u w) (v a) (v w) rfl rfl h h x
    · change (R.flow.kernel (u a) (u a) le_rfl x).map (j a) =
        S.flow.kernel (v a) (v a) le_rfl (j a x)
      rw [R.flow.kernel_refl,S.flow.kernel_refl]
      exact Measure.map_dirac' (j a).continuous.measurable x
  · intro a
    exact stationaryRescaledSliceIsometry_map_probability e he hsup b x₀ c hcut b' (u a) (v a) rfl

include he hcut hsup in
/-- The cost of comparison to an arbitrary measured limit is exactly unchanged
under a shift in the stationary pole's absolute time. -/
theorem stationary_tangentDistance_eq (Q : MetricFlowPair.{v} (Iic (0 : ℝ))) (T : ℝ) :
    F.tangentDistance b (e b x₀) Q c T = F.tangentDistance b' (e b' x₀) Q c T := by
  let K := Icc (-T) (0 : ℝ)
  have h1 : tangentWindow (Iio 0) b c T = K := tangentWindow_eq_Icc (fun _ h => h.2.trans_lt b.2)
  have h2 : tangentWindow (Iio 0) b' c T = K := tangentWindow_eq_Icc (fun _ h => h.2.trans_lt b'.2)
  have h1' := h1 ▸ tangentWindow_subset_domain (Iio 0) b c T
  have h2' := h2 ▸ tangentWindow_subset_domain (Iio 0) b' c T
  have hK : K ⊆ Iic 0 := fun _ h => h.2
  let U := F.rescaledPointedPair b (e b x₀) c
  let V := F.rescaledPointedPair b' (e b' x₀) c
  exact (fDistance_restrict_congr_window U Q _ _ h1' hK h1 ∅).trans
    (((stationaryRescaledWindowIsometry he hcut hsup b b' x₀ c K h1' h2').fDistance_eq_left
      (empty_subset _) (Q.restrict hK)).trans
      (fDistance_restrict_congr_window V Q _ _ h2' hK h2 ∅).symm)

include he hcut hsup in
/-- Every measured tangent along a prescribed scale sequence transfers to the
same stationary location at any other negative time, on the same scales. -/
theorem stationary_tangentFlowAlong_change_time
    (Q : MetricFlowPair.{v} (Iic (0 : ℝ))) (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)]
    (h : F.IsTangentFlowAlong b (e b x₀) Q l) : F.IsTangentFlowAlong b' (e b' x₀) Q l := by
  refine ⟨h.1,?_,?_⟩
  · intro T hT
    apply (h.2.1 T hT).congr
    exact fun n => stationary_tangentDistance_eq he hcut hsup b b' x₀ (l n) Q T
  · intro T _
    apply tendsto_volume_diff_tangentWindow
    exact Eventually.of_forall fun _ _ hv => hv.2.trans_lt b'.2

include he hcut hsup in
/-- Time independence of the set of all measured blowdowns at a fixed steady location. -/
theorem stationary_tangentFlowAtInfinity_iff_change_time
    (Q : MetricFlowPair.{v} (Iic (0 : ℝ))) :
    F.IsTangentFlowAtInfinity b (e b x₀) Q ↔ F.IsTangentFlowAtInfinity b' (e b' x₀) Q := by
  constructor
  · rintro ⟨l,hl,hz,h⟩
    exact ⟨l,hl,hz,stationary_tangentFlowAlong_change_time he hcut hsup b b' x₀ Q l h⟩
  · rintro ⟨l,hl,hz,h⟩
    exact ⟨l,hl,hz,stationary_tangentFlowAlong_change_time he hcut hsup b' b x₀ Q l h⟩

end BryantBlueprint.SphericalEnd
