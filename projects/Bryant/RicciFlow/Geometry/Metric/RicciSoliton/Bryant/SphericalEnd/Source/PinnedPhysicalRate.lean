/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedGridSynchronization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedTrackedDistances
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure

/-! # Simultaneous first-order displacement of physically tracked regular pairs -/
noncomputable section
open Set Filter MeasureTheory Topology Asymptotics Manifold Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair DifferentialGeometry
open scoped Topology Asymptotics NNReal ENNReal Manifold ContDiff
namespace BryantBlueprint
universe u
open SphericalEnd
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}
private def negativeMarkTime (t : ℝ) : Iio (0 : ℝ) :=
  ⟨if t < 0 then t else -1,by split <;> first | assumption | norm_num⟩

private theorem negativeMarkTime_differentiable {t : ℝ} (ht : t < 0) :
    DifferentiableAt ℝ (fun s => (negativeMarkTime s : ℝ)) t := by
  apply differentiableAt_id.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact ite_eq_left hs

/-- On the actual metric-only tangent, a.e. marked time works for all
pairs of two tracked regular components simultaneously, whenever some pair
of the components is closer than the cylindrical cap at that time. Endpoints
and the close witness can all be chosen after the good time. -/
theorem regularTrackDistance_ae_component_displacement (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (φ ψ : V.flow.RegularChart) (p : φ.Carrier) (q : ψ.Carrier) {a b c d t₀ : ℝ}
    (hb : b ≤ 0) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hφ : Icc a b ⊆ φ.times) (hψ : Icc a b ⊆ ψ.times)
    (ht₀ : t₀ ∈ Ioo a b) (θ₀ : RoundSliceMarking V t₀) {B : ℝ} (hB : 0 < B)
    (hR : B ≤ sliceRadius ⟨d, hdb.trans_le hb⟩ * (Real.pi / 4))
    {S : Set ℝ} (hS : MeasurableSet S) (hST : S ⊆ Icc c d)
    (hmark : ∀ s ∈ S, Nonempty (RoundSliceMarking V s)) :
    ∀ᵐ T ∂volume.restrict S,
      (∃ x ∈ connectedComponent p, ∃ y ∈ connectedComponent q,
        regularTrackDistance φ ψ x y T < B) →
      ∀ x ∈ connectedComponent p, ∀ y ∈ connectedComponent q,
        (fun s => regularTrackDistance φ ψ x y s - regularTrackDistance φ ψ x y T)
          =O[𝓝[S] T] (fun s => s - T) := by
  classical
  let : LocallyConnectedSpace φ.Carrier := ChartedSpace.locallyConnectedSpace (Euc φ.dim) _
  let : LocallyConnectedSpace ψ.Carrier := ChartedSpace.locallyConnectedSpace (Euc ψ.dim) _
  let : SecondCountableTopology φ.Carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (Euc φ.dim) _
  let : SecondCountableTopology ψ.Carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (Euc ψ.dim) _
  let X := connectedComponent p
  let Y := connectedComponent q
  let F := fun x : X => θ₀.equiv (φ.slice ⟨t₀,hφ (Ioo_subset_Icc_self ht₀)⟩ x)
  let G := fun y : Y => θ₀.equiv (ψ.slice ⟨t₀,hψ (Ioo_subset_Icc_self ht₀)⟩ y)
  have hF : IsOpenMap F := (regularChart_synchronous_cylinder_metric hq e φ hb hφ ht₀
    θ₀.equiv θ₀.metric).1.isOpenMap.comp isOpen_connectedComponent.isOpenMap_subtype_val
  have hG : IsOpenMap G := (regularChart_synchronous_cylinder_metric hq e ψ hb hψ ht₀
    θ₀.equiv θ₀.metric).1.isOpenMap.comp isOpen_connectedComponent.isOpenMap_subtype_val
  have hsub : S ⊆ Ioo a b := fun _ h => ⟨hac.trans_le (hST h).1,(hST h).2.trans_lt hdb⟩
  have hplace (s : ℝ) : ∃ A : RoundMotion, s ∈ S → ∀ (x : X) (y : Y),
      roundCylinderLength (negativeMarkTime s) (F x) (A.map (G y)) =
        regularTrackDistance φ ψ x y s := by
    by_cases hs : s ∈ S
    · obtain ⟨η⟩ := hmark s hs
      obtain ⟨A,hA⟩ := regularChart_exists_roundMotion hq e φ p hb hφ ht₀ (hsub hs) θ₀ η
      obtain ⟨C,hC⟩ := regularChart_exists_roundMotion hq e ψ q hb hψ ht₀ (hsub hs) θ₀ η
      refine ⟨A.relative C,fun _ x y => ?_⟩
      rw [← RoundMotion.length_relative, show negativeMarkTime s = ⟨s,η.neg⟩ from
        Subtype.ext (ite_eq_left η.neg)]
      rw [hA x x.2,hC y y.2,regularTrackDistance_eq φ ψ _ _
        (hφ (Ioo_subset_Icc_self (hsub hs))) (hψ (Ioo_subset_Icc_self (hsub hs)))]
      rw [roundCylinderLength,← η.metric,← dist_edist]
    · exact ⟨⟨LinearIsometryEquiv.refl ℝ _,1,Or.inl rfl,0⟩,fun h => (hs h).elim⟩
  choose A hA using hplace
  have hh := ae_all_pairs_of_capped_round_placements F G hF hG A negativeMarkTime S hS B
    (fun x y => by
      obtain ⟨C,_,hd⟩ := regularTrackDistance_backward_linear_capped hq e hV hI hl φ ψ x y
        hb hac hcd hdb hφ hψ ht₀ θ₀ hB hR
      exact ⟨C,fun s hs T hT hst => by
        dsimp only
        rw [hA s hs,hA T hT]
        exact hd s (hST hs) T (hST hT) hst (hmark s hs)⟩)
  filter_upwards [hh,ae_restrict_mem hS] with T hT hTS
  have ht : T < 0 := (hsub hTS).2.trans_le hb
  have hc : Continuous (fun z : X × Y =>
      roundCylinderLength (negativeMarkTime T) (F z.1) ((A T).map (G z.2))) := by
    have hφT := hφ (Ioo_subset_Icc_self (hsub hTS))
    have hψT := hψ (Ioo_subset_Icc_self (hsub hTS))
    have h₁ : Continuous (fun z : X × Y => φ.slice ⟨T,hφT⟩ z.1) :=
      (φ.continuous_slice _).comp (continuous_subtype_val.comp continuous_fst)
    have h₂ : Continuous (fun z : X × Y => ψ.slice ⟨T,hψT⟩ z.2) :=
      (ψ.continuous_slice _).comp (continuous_subtype_val.comp continuous_snd)
    have hd := h₁.dist h₂
    refine hd.congr fun z => ?_
    rw [hA T hTS,regularTrackDistance_eq φ ψ _ _ hφT hψT]
  rintro ⟨x,hx,y,hy,hxy⟩ x' hx' y' hy'
  have hnear : ∃ (x : X) (y : Y), roundCylinderLength (negativeMarkTime T) (F x)
      ((A T).map (G y)) < B := ⟨⟨x,hx⟩,⟨y,hy⟩,by rwa [hA T hTS]⟩
  have hrate := hT (negativeMarkTime_differentiable ht).differentiableWithinAt hc hnear
    (F ⟨x',hx'⟩) (G ⟨y',hy'⟩)
  apply hrate.congr' _ (Filter.EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hA s hs,hA T hTS]

end BryantBlueprint
