/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistency

/-! # Active transition points in one chart

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps.

`lrgccActivePoints` proves child 2 of `LimitRowGlueCenterConsistency.lean`,
`LrgccActivePointsStatement E`.

* `lrgccap_core`: on a compact set `Q` of chart coordinates over `W_α ∩ W_β`, for large `k`, the
  chart read of `τ^{αβ}_k` is `ε`-close to the spatial coordinate (the `C⁰` part of `joint`), and
  `ψ^α_k (c(c'⁻¹ (lrgcRead τ^{αβ}_k q), σ)) = ψ^β_k (c(c'⁻¹ q.2, σ))`: the compact space-time image
  `X` of `Q` lies in the open chart image `c(c'.source × I')`, `tendsto` and compactness keep
  `τ^{αβ}_k X` there, so (with `map_time`) the read inverts the chart at `τ^{αβ}_k x`, and
  `map_eq` gives the identity.
* The assembly: by local finiteness of the weights and compactness, only finitely many `β` are
  active on `K`; for each, the points of `K` with nonzero weight lie in the compact
  `K ∩ closure (Ω ∩ supp λ_β)`, which lies over `W_α ∩ W_β` (relative support).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Core

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **The transition points on a compact set over `W_α ∩ W_β`.** For large `k`, at every
`q ∈ Q` the chart read of `τ^{αβ}_k` is `ε`-close to `q.2`, and
`ψ^α_k (c(c'⁻¹ (lrgcRead τ^{αβ}_k q), σ)) = ψ^β_k (c(c'⁻¹ q.2, σ))`. -/
private theorem lrgccap_core (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (T : LimitRowGlueTransition A) (α β : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQsub : Q ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ q ∈ Q,
      lrgcRead ((T.trans α β).map k) c c' q ∈ Metric.ball q.2 ε ∧
      ∀ h : q.1 ∈ c.times,
        A.map α k (c.toSpaceTime (c'.symm (lrgcRead ((T.trans α β).map k) c c' q), ⟨q.1, h⟩)) =
          A.map β k (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · exact Eventually.of_forall fun _ q hq => by simp at hq
  have hq₀t : q₀.1 ∈ c.times := interior_subset (hQsub hq₀).1
  let d : R.flow.SpaceTime := c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩)
  let X : Set R.flow.SpaceTime := lrstRead (fun x : R.flow.SpaceTime => x) d c c' '' Q
  have hX : IsCompact X := hQ.image_of_continuousOn
    ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
      ⟨interior_subset (hQsub hq).1, (hQsub hq).2.1⟩)
  have hxX : ∀ q ∈ Q, ∀ h : q.1 ∈ c.times, c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) ∈ X :=
    fun q hq h => ⟨q, hq, lrstRead_id_of_mem c c' d h⟩
  have hXsub : X ⊆ A.dom α ∩ A.dom β := by
    rintro _ ⟨q, hq, rfl⟩
    rw [lrstRead_id_of_mem c c' d (interior_subset (hQsub hq).1)]
    exact (hQsub hq).2.2 _
  let O : Set R.flow.SpaceTime := c.toSpaceTime '' (c'.source ×ˢ (univ : Set c.times))
  have hO : IsOpen O :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (c'.open_source.prod isOpen_univ)
  have hXO : X ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    rw [lrstRead_id_of_mem c c' d (interior_subset (hQsub hq).1)]
    exact ⟨_, ⟨c'.map_target (hQsub hq).2.1, mem_univ _⟩, rfl⟩
  have hτO : ∀ᶠ k in atTop, ∀ x ∈ X, (T.trans α β).map k x ∈ O := by
    refine hX.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ x ∈ S, (T.trans α β).map k x ∈ O)
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ x hx => by simp at hx
    · intro s t hst ht
      exact ht.mono fun k hk x hx => hk x (hst hx)
    · intro s t hs ht
      filter_upwards [hs, ht] with k h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)
    · intro x hx
      obtain ⟨N', hN', hev⟩ := (T.trans α β).tendsto x (hXsub hx) O (hO.mem_nhds (hXO hx))
      exact ⟨N', mem_nhdsWithin_of_mem_nhds hN', hev⟩
  obtain ⟨K', -, -, hK'ev⟩ := (T.trans α β).map_eq X hX hXsub
  obtain ⟨k0, hk0⟩ := (T.trans α β).joint c c' hc' Q hQ hQsub 0 (ε / 2) (half_pos hε)
  filter_upwards [hτO, hK'ev, eventually_ge_atTop k0] with k hkO hkeq hk q hq
  refine ⟨?_, fun h => ?_⟩
  · have hb := hk0 k hk 0 le_rfl q hq
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hb
    rw [Metric.mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hb (half_lt_self hε)
  · obtain ⟨⟨y, s⟩, ⟨hy, -⟩, hys⟩ := hkO _ (hxX q hq h)
    have h1 : ((c.toSpaceTime (y, s)).time : ℝ) =
        ((c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)).time : ℝ) := by
      rw [hys, (T.trans α β).map_time]
    have hs : s = ⟨q.1, h⟩ := Subtype.ext h1
    subst hs
    have hread : lrgcRead ((T.trans α β).map k) c c' q = c' y := by
      unfold lrgcRead
      simp only [h, ↓reduceDIte]
      rw [← hys, lrgcChartInv_toSpaceTime]
    rw [hread, c'.left_inv hy, hys]
    exact (hkeq _ (hxX q hq h)).2

end Core

/-- **Child 2 of the chart consistency (active transition points in one chart).** For large
`k`, at every `q ∈ K` and every `β` of nonzero weight at `q`, the chart read of `τ^{αβ}_k q`
lies in `B(q.2, ε)` and `ψ^α_k (c(c'⁻¹ P, σ)) = ψ^β_k (c(c'⁻¹ q.2, σ))`. -/
theorem lrgccActivePoints : LrgccActivePointsStatement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat hR κ A T lam hW α c c' hc' K hKΩ hK ε hε
  obtain ⟨-, -, hsupp, hfin, -⟩ := hW c c' hc' α
  -- for one `β`: the points of nonzero weight lie in a compact set over `W_α ∩ W_β`
  have hone : ∀ β, ∀ᶠ k in atTop, ∀ q ∈ K, lrgccWeightRead (lam β) c c' q ≠ 0 →
      lrgcRead ((T.trans α β).map k) c c' q ∈ Metric.ball q.2 ε ∧
      ∀ h : q.1 ∈ c.times,
        A.map α k (c.toSpaceTime (c'.symm (lrgcRead ((T.trans α β).map k) c c' q), ⟨q.1, h⟩)) =
          A.map β k (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) := by
    intro β
    have hKβ : IsCompact (K ∩ closure (lrstChartRegion₀ c c' (A.dom α) ∩
        Function.support (lrgccWeightRead (lam β) c c'))) :=
      hK.inter_right isClosed_closure
    have hKβsub : K ∩ closure (lrstChartRegion₀ c c' (A.dom α) ∩
        Function.support (lrgccWeightRead (lam β) c c')) ⊆
        lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) :=
      fun q hq => hsupp β ⟨hKΩ hq.1, hq.2⟩
    exact (lrgccap_core A T α β c hc' hKβ hKβsub hε).mono fun k hk q hq hw =>
      hk q ⟨hq, subset_closure ⟨hKΩ hq, hw⟩⟩
  -- only finitely many `β` are active on `K`
  choose N hN hNfin using fun q (hq : q ∈ K) => hfin q (hKΩ hq)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' N hN
  let s : Set A.ι := ⋃ x ∈ t,
    {β | (N x x.2 ∩ Function.support (lrgccWeightRead (lam β) c c')).Nonempty}
  have hsfin : s.Finite := t.finite_toSet.biUnion fun x _ => hNfin x x.2
  have hsmem : ∀ β, ∀ q ∈ K, lrgccWeightRead (lam β) c c' q ≠ 0 → β ∈ s := by
    intro β q hq hw
    obtain ⟨x, hxt, hqN⟩ := mem_iUnion₂.mp (ht hq)
    exact mem_iUnion₂.mpr ⟨x, hxt, ⟨q, hqN, hw⟩⟩
  have hall : ∀ᶠ k in atTop, ∀ β ∈ s, ∀ q ∈ K, lrgccWeightRead (lam β) c c' q ≠ 0 →
      lrgcRead ((T.trans α β).map k) c c' q ∈ Metric.ball q.2 ε ∧
      ∀ h : q.1 ∈ c.times,
        A.map α k (c.toSpaceTime (c'.symm (lrgcRead ((T.trans α β).map k) c c' q), ⟨q.1, h⟩)) =
          A.map β k (c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩)) :=
    (Set.Finite.eventually_all hsfin).2 fun β _ => hone β
  filter_upwards [hall] with k hk q hq β hw
  exact hk β (hsmem β q hq hw) q hq hw

end RicciFlow.Bamler.Structure
