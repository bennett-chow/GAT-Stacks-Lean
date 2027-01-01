/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRegularFrame
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedMarkedFirstVariation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedDistanceDerivative

/-! # Four first variations of original heat rows in the actual cylindrical zoom coordinates -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry
open scoped Topology NNReal ENNReal RealInnerProductSpace
namespace BryantBlueprint
universe u
open SphericalEnd
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

private theorem exists_interior_slab {T : ℝ} (hneg : T < 0) {U : Set ℝ} (hU : U ∈ 𝓝 T) :
    ∃ a c d b : ℝ, a < c ∧ c < T ∧ T < d ∧ d < b ∧ b ≤ 0 ∧ Icc a b ⊆ U := by
  obtain ⟨l,v,⟨hl,hv⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨c,hc,hc'⟩ := exists_between ha'
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hv hneg)
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  exact ⟨a,c,d,b,hc,hc',hd,hd',(lt_min_iff.mp hb').2.le,
    fun x hx => hsub ⟨ha.trans_le hx.1,hx.2.trans_lt (lt_min_iff.mp hb').1⟩⟩

/-- Along one arbitrary marked earlier sequence and on one common parabolic
scale, the four bounded smooth tests measure the coordinates of *every*
terminal Euclidean perturbation. The four offsets are the expectations at
the same unperturbed pole for all terminal perturbations. No transition
kernel on the singular set is prescribed. -/
theorem TrackedRoundFrame.exists_physical_calibration (hq : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) {H : ℝ≥0} (hV : V.flow.IsHConcentrated H)
    (hI : V.times.OrdConnected) (hl : ∀ t ∈ V.times, ∃ r ∈ V.times, r < t)
    {ι : Type*} {Φ : ι → V.flow.RegularChart} {T : ℝ} {θ : RoundSliceMarking V T}
    {o : V.flow.Slice ⟨T, θ.mem⟩} {S : Set ℝ} (A : TrackedRoundFrame Φ θ o S)
    (P : RoundNormingProfiles (roundTrackingCap T))
    {κ : Type*} {l : Filter κ} (s r : κ → ℝ) (hst : ∀ k, s k < T)
    (hs : Tendsto s l (𝓝[S] T)) (hr : ∀ k, 0 < r k) (hr₀ : Tendsto r l (𝓝 0))
    (hscale : Tendsto (fun k => (T - s k) / r k) l (𝓝 0)) (η : ∀ k, RoundSliceMarking V (s k)) :
    let Y := fun w k => θ.equiv.symm (terminalRay ⟨T,θ.neg⟩ (θ.equiv o) w (r k))
    ∃ (ξ : Fin 4 → κ → RoundLink) (c₁ c₂ m : Fin 4 → κ → ℝ),
      (∀ i k, (c₁ i k)^2+(c₂ i k)^2 ≤ 1) ∧ ∀ i (w : Euc 4),
        let U := fun k => (η k).observed P (c₁ i k) (c₂ i k) (m i k) (ξ i k)
        let K := fun k => V.flow.kernel ⟨s k,(η k).mem⟩ ⟨T,θ.mem⟩ (hst k).le
        Tendsto (fun k => ((∫ x, U k x ∂K k (Y w k)) - ∫ x, U k x ∂K k o)/r k)
          l (𝓝 ⟪A.basis i,w⟫) := by
  intro Y
  let t : Iio (0 : ℝ) := ⟨T,θ.neg⟩
  have hr' : Tendsto r l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr₀,Eventually.of_forall (fun k => (hr k).ne')⟩
  have hB : 0 < roundTrackingCap T := mul_pos (Real.sqrt_pos.mpr (by linarith only [θ.neg]))
    (by positivity)
  have hR : roundTrackingCap T ≤ sliceRadius t*(Real.pi/4) := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (by linarith only [θ.neg])) (by positivity)
  have honedir (i : Fin 4) : ∃ (ξ : κ → RoundLink) (c₁ c₂ m : κ → ℝ),
      (∀ k, (c₁ k)^2+(c₂ k)^2 ≤ 1) ∧ ∀ w : Euc 4,
        let U := fun k => (η k).observed P (c₁ k) (c₂ k) (m k) (ξ k)
        let K := fun k => V.flow.kernel ⟨s k,(η k).mem⟩ ⟨T,θ.mem⟩ (hst k).le
        Tendsto (fun k => ((∫ x, U k x ∂K k (Y w k)) - ∫ x, U k x ∂K k o)/r k)
          l (𝓝 ⟪A.basis i,w⟫) := by
    let u := A.minus i
    let v := A.plus i
    obtain ⟨a,c,d,b,ha,hc,hd,hb,hb₀,hsub⟩ := exists_interior_slab θ.neg
      (inter_mem u.time_nhds v.time_nhds)
    have htime := tendsto_nhdsWithin_iff.mp hs |>.1
    have hsc : ∀ᶠ k in l, s k ∈ Icc c d := htime (Icc_mem_nhds hc hd)
    obtain ⟨ξ,c₁,c₂,m,hco,hpin⟩ := exists_marked_row_first_variations hq e hV hI hl
      (Φ u.chart) (Φ v.chart) u.spatial v.spatial hb₀ ha (hc.trans hd) hb
      (hsub.trans inter_subset_left) (hsub.trans inter_subset_right) ⟨hc.le,hd.le⟩
      θ hB P hR (A.short i) (A.displacement i) s r hsc hst hs hr hscale η
    refine ⟨ξ,c₁,c₂,m,hco,fun w => ?_⟩
    apply hpin o (A.midpoint i) (Y w) ⟪A.basis i,w⟫
    all_goals
      have hvar := tendsto_terminalRay_symmetric_distance_slopes t (θ.equiv o)
        (θ.equiv (v.point θ)) (by linarith only [A.cos_pos i]) (A.cos_lt_one i) w hr'
      rw [A.direction i] at hvar
    · convert hvar.1 using 1
      funext k
      change (dist (u.point θ) (Y w k) - dist (u.point θ) o)/r k = _
      rw [← θ.length_eq_distance,← θ.length_eq_distance, A.reflection i]
      simp only [Y,Equiv.apply_symm_apply]
      rfl
    · convert hvar.2 using 1
      funext k
      change (dist o (v.point θ) - dist (Y w k) (v.point θ))/r k = _
      rw [← θ.length_eq_distance,← θ.length_eq_distance]
      simp only [Y,Equiv.apply_symm_apply]
      rfl
  choose ξ c₁ c₂ m hc hh using honedir
  exact ⟨ξ,c₁,c₂,m,hc,hh⟩

end BryantBlueprint
