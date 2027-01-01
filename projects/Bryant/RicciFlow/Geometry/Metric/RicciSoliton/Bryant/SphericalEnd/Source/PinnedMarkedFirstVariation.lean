/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedAtlasTimes
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRowOffset

/-! # First variations of physical kernel rows through a cylinder segment -/
noncomputable section
open Set Filter MeasureTheory Topology Asymptotics Manifold Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair
open scoped Topology Asymptotics NNReal ENNReal
namespace BryantBlueprint
open SphericalEnd
universe u
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- With synchronized regular ends of a sufficiently short segment, choose
bounded smooth tests on earlier marked slices. At every point of the segment
the physical heat expectation of every terminal perturbation has the prescribed
projected first variation. The centering term uses the unperturbed point and
is independent of the perturbation. -/
theorem exists_marked_row_first_variations (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    (φ ψ : V.flow.RegularChart) (p : φ.Carrier) (q : ψ.Carrier) {a b c d T : ℝ}
    (hb : b ≤ 0) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hφ : Icc a b ⊆ φ.times) (hψ : Icc a b ⊆ ψ.times) (hT : T ∈ Icc c d)
    (θ₀ : RoundSliceMarking V T) {B : ℝ} (hB : 0 < B) (P : RoundNormingProfiles B)
    (hR : B ≤ sliceRadius ⟨T, θ₀.neg⟩ * (Real.pi / 4))
    (hnear : regularTrackDistance φ ψ p q T < B) {S : Set ℝ}
    (hD : (fun s => regularTrackDistance φ ψ p q s - regularTrackDistance φ ψ p q T)
      =O[𝓝[S] T] (fun s => s - T))
    {ι : Type*} {l : Filter ι} (s r : ι → ℝ) (hs : ∀ᶠ i in l, s i ∈ Icc c d)
    (hst : ∀ i, s i < T) (hsT : Tendsto s l (𝓝[S] T)) (hr : ∀ i, 0 < r i)
    (hscale : Tendsto (fun i => (T - s i) / r i) l (𝓝 0)) (θ : ∀ i, RoundSliceMarking V (s i)) :
    let t : V.times := ⟨T,θ₀.mem⟩
    let si := fun i => (⟨s i,(θ i).mem⟩ : V.times)
    let u := φ.slice ⟨T,hφ ⟨hac.le.trans hT.1,hT.2.trans hdb.le⟩⟩ p
    let v := ψ.slice ⟨T,hψ ⟨hac.le.trans hT.1,hT.2.trans hdb.le⟩⟩ q
    ∃ (ξ : ι → RoundLink) (c₁ c₂ m : ι → ℝ), (∀ i, (c₁ i)^2+(c₂ i)^2 ≤ 1) ∧
      let U := fun i => (θ i).observed P (c₁ i) (c₂ i) (m i) (ξ i)
      ∀ z : V.flow.Slice t, dist u z + dist z v = dist u v →
      ∀ (y : ι → V.flow.Slice t) (w : ℝ),
      Tendsto (fun i => (dist u (y i) - dist u z)/r i) l (𝓝 w) →
      Tendsto (fun i => (dist z v - dist (y i) v)/r i) l (𝓝 w) →
      Tendsto (fun i => ((∫ x, U i x ∂V.flow.kernel (si i) t (hst i).le (y i)) -
        ∫ x, U i x ∂V.flow.kernel (si i) t (hst i).le z)/r i) l (𝓝 w) := by
  classical
  intro t si u v
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hTI : T ∈ Ioo a b := ⟨hac.trans_le hT.1,hT.2.trans_lt hdb⟩
  let us := fun i => if h : s i ∈ Icc c d then φ.slice ⟨s i,hφ (hsub h)⟩ p
    else (θ i).equiv.symm (θ₀.equiv u)
  let vs := fun i => if h : s i ∈ Icc c d then ψ.slice ⟨s i,hψ (hsub h)⟩ q
    else (θ i).equiv.symm (θ₀.equiv v)
  have hus (i) (h : s i ∈ Icc c d) : us i = φ.slice ⟨s i,hφ (hsub h)⟩ p := dite_eq_left h
  have hvs (i) (h : s i ∈ Icc c d) : vs i = ψ.slice ⟨s i,hψ (hsub h)⟩ q := dite_eq_left h
  have hRi (i) : B ≤ sliceRadius ⟨s i,(θ i).neg⟩*(Real.pi/4) :=
    hR.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith only [hst i]))
      (by positivity))
  choose ξ c₁ c₂ m hc htest using fun i =>
    (θ i).exists_observed_norms_capped P hB (hRi i) (us i) (vs i)
  let U := fun i => (θ i).observed P (c₁ i) (c₂ i) (m i) (ξ i)
  have hU (i) := (θ i).observed_lipschitz P (hc i) (m i) (ξ i)
  have hi (i) (x : V.flow.Slice t) : Integrable (U i) (V.flow.kernel (si i) t (hst i).le x) := by
    let : IsProbabilityMeasure (V.flow.kernel (si i) t (hst i).le x) :=
      (V.flow.kernelProbability (si i) t (hst i).le x).property
    exact Integrable.of_bound (hU i).continuous.measurable.aestronglyMeasurable _
      (ae_of_all _ ((θ i).observed_abs_le P (hc i) (m i) (ξ i) le_rfl))
  obtain ⟨C₁,hC₁,hp⟩ := regularChart_uniform_round_row_error hq e hV hI hl φ p hb hac hcd hdb
    hφ hTI θ₀ hB.le P
  obtain ⟨C₂,hC₂,hq'⟩ := regularChart_uniform_round_row_error hq e hV hI hl ψ q hb hac hcd hdb
    hψ hTI θ₀ hB.le P
  obtain ⟨K,hK⟩ := (hD.comp_tendsto hsT).bound
  let C := C₁+C₂+|K|
  let E := fun i => C*(T-s i)
  have hE : Tendsto (fun i => E i/r i) l (𝓝 0) := by
    simpa only [E,mul_div_assoc,mul_zero] using hscale.const_mul C
  refine ⟨ξ,c₁,c₂,m,hc,fun z hz => ?_⟩
  apply tendsto_centered_kernel_observable_of_pinned_endpoints V.flow si t hst U hU hi
    u v z hz (fun i => U i (us i)) E r hr _ _ hE
  · filter_upwards [hs] with i his
    have h := (abs_le.mp (hp (s i) T his hT (hst i) (θ i) (hc i) (m i) (ξ i))).2
    have hgap := sub_nonneg.mpr (hst i).le
    have he : C₁ ≤ C := by dsimp [C]; linarith only [hC₂,abs_nonneg K]
    dsimp only [E]
    rw [hus i his]
    linarith only [h,mul_le_mul_of_nonneg_right he hgap]
  · filter_upwards [hK,hs] with i hdist his
    change ‖regularTrackDistance φ ψ p q (s i) - regularTrackDistance φ ψ p q T‖ ≤
      K*‖s i-T‖ at hdist
    rw [regularTrackDistance_eq φ ψ _ _ (hφ (hsub his)) (hψ (hsub his)),
      regularTrackDistance_eq φ ψ _ _ (hφ (hsub hT)) (hψ (hsub hT)),Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hst i).le),neg_sub] at hdist
    rw [← hus i his,← hvs i his] at hdist
    change |dist (us i) (vs i) - dist u v| ≤ K*(T-s i) at hdist
    have hgap := sub_nonneg.mpr (hst i).le
    have h := (abs_le.mp (hq' (s i) T his hT (hst i) (θ i) (hc i) (m i) (ξ i))).1
    have hshort : dist u v < B := by
      simpa only [regularTrackDistance_eq φ ψ _ _ (hφ (hsub hT)) (hψ (hsub hT))] using hnear
    rw [← hvs i his] at h
    have hnorm := htest i
    change min (dist (us i) (vs i)) B ≤ U i (vs i)-U i (us i) at hnorm
    have hmin : dist u v-K*(T-s i) ≤ min (dist (us i) (vs i)) B := by
      apply le_min
      · linarith only [(abs_le.mp hdist).1]
      · linarith only [hshort,(abs_nonneg _).trans hdist]
    have hC : C₂+K ≤ C := by dsimp [C]; linarith only [le_abs_self K,hC₁]
    dsimp only [E]
    linarith only [hmin,hnorm,h,mul_le_mul_of_nonneg_right hC hgap]

end BryantBlueprint
