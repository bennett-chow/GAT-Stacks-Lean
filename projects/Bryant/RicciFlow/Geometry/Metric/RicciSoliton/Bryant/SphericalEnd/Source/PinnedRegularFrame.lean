/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedDirectionalBasis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedAtlasRegularPoints

/-! # Four synchronized regular pairs at every centre of a good physical round slice -/
noncomputable section
open Set Filter MeasureTheory Topology Asymptotics Manifold Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry
open scoped Topology Asymptotics NNReal ENNReal
namespace BryantBlueprint
open SphericalEnd
universe u
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

theorem RoundSliceMarking.length_eq_distance {T : ℝ} (θ : RoundSliceMarking V T)
    (p q : V.flow.Slice ⟨T, θ.mem⟩) :
    roundCylinderLength ⟨T,θ.neg⟩ (θ.equiv p) (θ.equiv q) = dist p q := by
  rw [roundCylinderLength,← θ.metric,← dist_edist]

/-- An interior regular point tracked by a particular chart of the chosen atlas. -/
structure TrackedEndpoint {ι : Type*} (Φ : ι → V.flow.RegularChart) (T : ℝ) where
  chart : ι
  time_nhds : (Φ chart).times ∈ 𝓝 T
  spatial : (Φ chart).Carrier

namespace TrackedEndpoint
variable {ι : Type*} {Φ : ι → V.flow.RegularChart} {T : ℝ}
def point (p : TrackedEndpoint Φ T) (θ : RoundSliceMarking V T) : V.flow.Slice ⟨T, θ.mem⟩ :=
  (Φ p.chart).slice ⟨T,mem_of_mem_nhds p.time_nhds⟩ p.spatial

def distance (p q : TrackedEndpoint Φ T) (s : ℝ) :=
  regularTrackDistance (Φ p.chart) (Φ q.chart) p.spatial q.spatial s

theorem distance_at (p q : TrackedEndpoint Φ T) (θ : RoundSliceMarking V T) :
    p.distance q T = dist (p.point θ) (q.point θ) :=
  regularTrackDistance_eq _ _ _ _ _ _

end TrackedEndpoint

/-- The length below which a.e. time control is available independently
of the charts and the chosen endpoints. -/
def roundTrackingCap (T : ℝ) : ℝ := Real.sqrt (-2*T)*(Real.pi/4)

/-- Four independent actual distance variations through the centre. Both
endpoints are regular and the earlier displacement is controlled along the
same retained time set. -/
structure TrackedRoundFrame {ι : Type*} (Φ : ι → V.flow.RegularChart) {T : ℝ}
    (θ : RoundSliceMarking V T) (o : V.flow.Slice ⟨T, θ.mem⟩) (S : Set ℝ) where
  basis : Module.Basis (Fin 4) ℝ (Euc 4)
  minus : Fin 4 → TrackedEndpoint Φ T
  plus : Fin 4 → TrackedEndpoint Φ T
  reflection : ∀ i, θ.equiv ((minus i).point θ) =
    (roundSymmetry (θ.equiv o)).map (θ.equiv ((plus i).point θ))
  cos_pos : ∀ i, 0 < angularCos (θ.equiv o).1 (θ.equiv ((plus i).point θ)).1
  cos_lt_one : ∀ i, angularCos (θ.equiv o).1 (θ.equiv ((plus i).point θ)).1 < 1
  direction : ∀ i, terminalDirection ⟨T,θ.neg⟩ (θ.equiv o) (θ.equiv ((plus i).point θ)) = basis i
  midpoint : ∀ i, dist ((minus i).point θ) o + dist o ((plus i).point θ) =
    dist ((minus i).point θ) ((plus i).point θ)
  short : ∀ i, (minus i).distance (plus i) T < roundTrackingCap T
  displacement : ∀ i, (fun s => (minus i).distance (plus i) s - (minus i).distance (plus i) T)
    =O[𝓝[S] T] (fun s => s - T)

/-- Construct the frame on any slice where tracked points are open dense and
where the native regular pairs have their simultaneous displacement bound. -/
theorem nonempty_trackedRoundFrame {ι : Type*} (Φ : ι → V.flow.RegularChart) {T : ℝ}
    (θ : RoundSliceMarking V T) (o : V.flow.Slice ⟨T, θ.mem⟩) (S : Set ℝ)
    (ho : IsOpen (interiorTrackedPoints Φ θ)) (hd : Dense (interiorTrackedPoints Φ θ))
    (hvel : ∀ i j, (Φ i).times ∈ 𝓝 T → (Φ j).times ∈ 𝓝 T → ∀ x y,
      regularTrackDistance (Φ i) (Φ j) x y T < roundTrackingCap T →
      (fun s => regularTrackDistance (Φ i) (Φ j) x y s - regularTrackDistance (Φ i) (Φ j) x y T)
        =O[𝓝[S] T] (fun s => s - T)) : Nonempty (TrackedRoundFrame Φ θ o S) := by
  let O := θ.equiv o
  let t : Iio (0 : ℝ) := ⟨T,θ.neg⟩
  have hcap : 0 < roundTrackingCap T := mul_pos
    (Real.sqrt_pos.mpr (by linarith only [θ.neg])) (by positivity)
  obtain ⟨b,P,hp⟩ := exists_regular_directional_basis t O ho hd hcap
  have lift (x : RoundCylinder) (hx : x ∈ interiorTrackedPoints Φ θ) :
      ∃ p : TrackedEndpoint Φ T, θ.equiv (p.point θ) = x := by
    obtain ⟨j,ht,y,he⟩ := hx
    exact ⟨⟨j,ht,y⟩,he⟩
  choose plus hep using fun i => lift (P i) (hp i).2.1
  choose minus hem using fun i => lift ((roundSymmetry O).map (P i)) (hp i).2.2.1
  have hpair (i) : dist ((minus i).point θ) o + dist o ((plus i).point θ) =
      dist ((minus i).point θ) ((plus i).point θ) ∧
      (minus i).distance (plus i) T < roundTrackingCap T := by
    have hc := (hp i).2.2.2
    have hθ : sphereAngle O.1 (P i).1 ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr hc.1.le
    have hmid := roundSymmetry_midpoint t O (P i) hθ
    have hrad : roundCylinderLength t O ((roundSymmetry O).map (P i)) =
        roundCylinderLength t (P i) O := by
      rw [roundCylinderLength_symm,← (roundSymmetry O).length_map t (P i) O,roundSymmetry_fixes]
    rw [hrad] at hmid
    rw [(minus i).distance_at (plus i) θ]
    simp_rw [← θ.length_eq_distance]
    rw [hep,hem]
    change roundCylinderLength t ((roundSymmetry O).map (P i)) O + roundCylinderLength t O (P i) =
      roundCylinderLength t ((roundSymmetry O).map (P i)) (P i) ∧
      roundCylinderLength t ((roundSymmetry O).map (P i)) (P i) < _
    rw [roundCylinderLength_symm t ((roundSymmetry O).map (P i)) O,hrad,
      roundCylinderLength_symm t O (P i),roundCylinderLength_symm t _ (P i),← hmid,← two_mul]
    exact ⟨rfl,hc.2.2⟩
  refine ⟨⟨b,minus,plus,fun i => by rw [hem,hep],fun i => ?_,fun i => ?_,fun i => ?_,
    fun i => (hpair i).1,fun i => (hpair i).2,fun i => ?_⟩⟩
  · rw [hep]
    exact (hp i).2.2.2.1
  · rw [hep]
    exact (hp i).2.2.2.2.1
  · rw [hep]
    exact (hp i).1
  · exact hvel _ _ (minus i).time_nhds (plus i).time_nhds _ _ (hpair i).2

namespace PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S₀ : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S₀ (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- Original radius-atlas endpoint selection simultaneously at every
spatial centre, including singular centres. The single retained set has
full negative-time measure. -/
theorem RadiusAtlas.exists_full_times_trackedRoundFrames (D : B.RadiusAtlas p)
    (hq : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (ofConjugateHeatFlowSupport μ)) :
    let Φ := fun j => (D.chart j).lim
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Iio 0 ∧ volume (Iio 0 \ S) = 0 ∧
      (∀ s ∈ S, Nonempty (RoundSliceMarking (ofConjugateHeatFlowSupport μ) s)) ∧
      ∀ᵐ T ∂volume.restrict S, ∀ θ : RoundSliceMarking (ofConjugateHeatFlowSupport μ) T,
        ∀ o, Nonempty (TrackedRoundFrame Φ θ o S) := by
  intro Φ
  let := D.countable
  obtain ⟨S,hS,hneg,hfull,hmark⟩ := exists_measurable_round_marked_times hq e
  have hc := D.setting.hConcentrated none
  have hi : ∀ t ∈ Iic (0 : ℝ), ∃ s ∈ Iic (0 : ℝ), s < t :=
    fun t ht => ⟨t-1,by change t-1 ≤ 0; linarith only [show t ≤ 0 from ht],by linarith⟩
  have hvel := ae_regularTrackDistance_atlas_displacement hq e hc ordConnected_Iic hi Φ hS hmark
  refine ⟨S,hS,hneg,hfull,hmark,?_⟩
  filter_upwards [hvel,ae_restrict_of_ae (D.ae_open_dense_interiorTrackedPoints hc),
    ae_restrict_mem hS] with T hT hD hST θ o
  obtain ⟨ho,hd⟩ := hD (hneg hST) θ
  exact nonempty_trackedRoundFrame Φ θ o S ho hd (hT (hneg hST))

end PhysicalSourceSlabs
end BryantBlueprint
