/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFields
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof

/-! # The structure fields from consistent chartwise centres: the assembly

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, *A compactness property for
solutions of the Ricci flow*, §4.

`limitRowGlueCenterFields_of_children` proves `LimitRowGlueCenterFieldsStatement E` from the six
children of `LimitRowGlueCenterFields.lean`.

*What is proved here.* Every point of `ℛ*` is the chart point of the centre of a small chart ball
at an interior chart time (`ℛ* ⊆ ℛ`, `R.times = Iic 0`), whose image is a neighbourhood. From the
chart identity of the family `Θ^α_k` (child) and `Θ^{α,c,c'}_k → Prod.snd` this gives the local
confinement of `Θ^α_k`, hence `reparam_tendsto`; the agreement of the `(α, c, c')` and
`(β, c, c')` centres gives `ψ^α_k ∘ Θ^α_k = ψ^β_k ∘ Θ^β_k` on compacta of `W_α ∩ W_β`; the chart
reads of `Θ^α_k` are the chartwise centres near compacta, which gives `reparam_joint` and
`reparam_joint_smooth`. The glued map is `ψ_k x = ψ^{α_n}_k(Θ^{α_n}_k x)` for the least `n` with
`x ∈ L_n` (pieces child), so on a compact `K ⊆ W_α` only finitely many pieces occur, which gives
`reparam_eq`. Then `near` follows from the equicontinuity child, `eventually_injOn` from the
injectivity child and `A.eventually_injOn`, and the remaining fields are the slice and
smoothness children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Generic helpers -/

/-- A property holding eventually on a neighbourhood of each point of a compact set holds
eventually on the compact set. -/
private theorem lrgcf_eventually_of_local {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {P : ℕ → X → Prop}
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ U, P k y) :
    ∀ᶠ k in atTop, ∀ y ∈ K, P k y := by
  choose U hU hev using h
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
  have h' : ∀ᶠ k in atTop, ∀ i ∈ t, ∀ y ∈ U i i.2, P k y :=
    (eventually_all_finset t).2 fun i _ => hev i i.2
  filter_upwards [h'] with k hk y hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
  exact hk i hi y hyi

/-- Order-`0` consequence of `C^∞` convergence to `Prod.snd`. -/
private theorem lrgcf_norm_sub_le {d : ℕ}
    {Θ : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (h : MapCInfConvergenceOnCompacts U Θ Prod.snd)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q) (hQU : Q ⊆ U) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ q ∈ Q, ‖Θ k q - q.2‖ ≤ ε := by
  obtain ⟨k0, hk0⟩ := h Q hQ hQU 0 ε hε
  refine eventually_atTop.2 ⟨k0, fun k hk q hq => ?_⟩
  have h0 := hk0 k hk 0 le_rfl q hq
  simpa only [mapDerivNorm, norm_iteratedFDeriv_zero] using h0

/-! ## Chart balls -/

section ChartBall

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The chart region is monotone in the space-time set. -/
private theorem lrgcf_region_mono (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S S' : Set F.SpaceTime} (h : S ⊆ S') :
    lrstChartRegion₀ c c' S ⊆ lrstChartRegion₀ c c' S' :=
  fun _ hq => ⟨hq.1, hq.2.1, fun hs => h (hq.2.2 hs)⟩

/-- The chart region over an open set of space-time is open. -/
private theorem lrgcf_isOpen_region (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

/-- The chart point read maps open sets of interior chart times times the chart target to open
sets of space-time. -/
private theorem lrgcf_isOpen_image (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    {V : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hV : IsOpen V)
    (hVO : V ⊆ interior c.times ×ˢ c'.target) :
    IsOpen (lrstRead (fun x : F.SpaceTime => x) d c c' '' V) := by
  set V' : Set (c.Carrier × c.times) := {p | p.1 ∈ c'.source ∧ ((p.2 : ℝ), c' p.1) ∈ V}
  have hV' : IsOpen V' := by
    have hcont : ContinuousOn (fun p : c.Carrier × c.times => ((p.2 : ℝ), c' p.1))
        {p | p.1 ∈ c'.source} :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.prodMk
        (c'.continuousOn.comp continuous_fst.continuousOn fun _ hp => hp)
    exact hcont.isOpen_inter_preimage (c'.open_source.preimage continuous_fst) hV
  have heq : lrstRead (fun x : F.SpaceTime => x) d c c' '' V = c.toSpaceTime '' V' := by
    ext y
    constructor
    · rintro ⟨q, hqV, rfl⟩
      have hq := hVO hqV
      refine ⟨(c'.symm q.2, ⟨q.1, interior_subset hq.1⟩), ⟨c'.map_target hq.2, ?_⟩, ?_⟩
      · simp only [c'.right_inv hq.2]
        exact hqV
      · exact (lrstRead_id_of_mem c c' d (interior_subset hq.1)).symm
    · rintro ⟨p, ⟨hps, hpV⟩, rfl⟩
      refine ⟨((p.2 : ℝ), c' p.1), hpV, ?_⟩
      rw [lrstRead_id_of_mem c c' d p.2.2]
      simp only [c'.left_inv hps]
  rw [heq]
  exact c.isOpenEmbedding_toSpaceTime.isOpenMap V' hV'

end ChartBall

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Local

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **Chart balls at points of `ℛ*`.** A point `x ∈ ℛ* ∩ S` (`S` open) is the chart point of the
centre `q₀` of a ball of chart coordinates at interior chart times, whose double closed ball lies
over `S ∩ N` and whose image is a neighbourhood of `x`. -/
private theorem lrgcf_local_chart (hR : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {S : Set R.flow.SpaceTime} (hSo : IsOpen S) (hxS : x ∈ S) {N : Set R.flow.SpaceTime}
    (hN : N ∈ 𝓝 x) :
    ∃ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
      (_ : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
      (q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim)) (r : ℝ), 0 < r ∧
      Metric.closedBall q₀ (2 * r) ⊆ lrstChartRegion₀ c c' S ∧
      (∀ q ∈ Metric.closedBall q₀ (2 * r), lrstRead (fun y => y) x c c' q ∈ N) ∧
      lrstRead (fun y => y) x c c' '' Metric.ball q₀ r ∈ 𝓝 x := by
  have hreg := limitRowStar_subset_regularPart hR hS hI hIn hcompat hx
  obtain ⟨c, hct, ⟨⟨y, t⟩, hyt⟩⟩ := hreg
  obtain ⟨⟨-, htime⟩, -⟩ := hx
  have htx : (t : ℝ) = x.time := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hyt
  have hRn : R.times ∈ 𝓝 (x.time : ℝ) :=
    Filter.mem_of_superset (Iic_mem_nhds htime) fun s hs => by rw [hR]; exact hs
  have hint : (t : ℝ) ∈ interior c.times := by
    rw [htx]
    rw [nhdsWithin_eq_nhds.2 hRn] at hct
    exact mem_interior_iff_mem_nhds.2 hct
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) y
  set P := lrstRead (fun y : R.flow.SpaceTime => y) x c c' with hPdef
  set q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) := ((t : ℝ), c' y)
  have hO : IsOpen (interior c.times ×ˢ c'.target) := isOpen_interior.prod c'.open_target
  have hq₀O : q₀ ∈ interior c.times ×ˢ c'.target := ⟨hint, mem_chart_target _ y⟩
  have hPq₀ : P q₀ = x := by
    rw [hPdef, lrstRead_id_of_mem c c' x (q := q₀) t.2]
    simp only [q₀, c'.left_inv (mem_chart_source _ y)]
    exact hyt
  have hPc : ContinuousOn P (interior c.times ×ˢ c'.target) :=
    (continuousOn_lrstRead_id c c' x).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
  have hG := hPc.isOpen_inter_preimage hO (hSo.inter (isOpen_interior (s := N)))
  have hq₀G : q₀ ∈ (interior c.times ×ˢ c'.target) ∩ P ⁻¹' (S ∩ interior N) :=
    ⟨hq₀O, by rw [mem_preimage, hPq₀]; exact ⟨hxS, mem_interior_iff_mem_nhds.2 hN⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG q₀ hq₀G
  have hsub : Metric.closedBall q₀ (2 * (ε / 3)) ⊆
      (interior c.times ×ˢ c'.target) ∩ P ⁻¹' (S ∩ interior N) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  refine ⟨c, c', chart_mem_atlas _ y, q₀, ε / 3, by positivity, fun q hq => ?_,
    fun q hq => interior_subset (hsub hq).2.2, ?_⟩
  · have h := hsub hq
    exact (mem_lrstChartRegion₀_iff c c' x S q).2 ⟨h.1.1, h.1.2, h.2.1⟩
  · have hVO : Metric.ball q₀ (ε / 3) ⊆ interior c.times ×ˢ c'.target := fun q hq =>
      (hsub (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) hq)).1
    refine (lrgcf_isOpen_image c c' x Metric.isOpen_ball hVO).mem_nhds ?_
    exact ⟨q₀, Metric.mem_ball_self (by positivity), hPq₀⟩

variable {κ : ℕ → ℕ}

/-- A point of the double ball, shifted by at most the radius, stays in the double ball. -/
private theorem lrgcf_mem_double {d : ℕ} {q₀ q : ℝ × EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hq : q ∈ Metric.closedBall q₀ r) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w - q.2‖ ≤ r) :
    (q.1, w) ∈ Metric.closedBall q₀ (2 * r) := by
  rw [Metric.mem_closedBall] at hq ⊢
  rw [Prod.dist_eq] at hq ⊢
  have h1 := (le_max_left _ _).trans hq
  have h2 := (le_max_right _ _).trans hq
  have h3 : dist w q₀.2 ≤ dist w q.2 + dist q.2 q₀.2 := dist_triangle _ _ _
  have h4 : dist w q.2 ≤ r := by rw [dist_eq_norm]; exact hw
  have h5 := dist_nonneg (x := q.1) (y := q₀.1)
  exact max_le (by linarith) (by linarith)

/-- **Local confinement from the chart identity.** -/
private theorem lrgcf_local (hR : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hid : LrgcfChartIdentity A Θ rp) : LrgcfLocal A rp := by
  intro α x hx N hN
  obtain ⟨c, c', hc', q₀, r, hr, hball, hPN, hU⟩ :=
    lrgcf_local_chart hR hS (A.dom_subset α hx) (A.dom_open α) hx hN
  have hsub : Metric.closedBall q₀ r ⊆ lrstChartRegion₀ c c' (A.dom α) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  refine ⟨_, hU, lrstRead (fun y : R.flow.SpaceTime => y) x c c' '' Metric.closedBall q₀ (2 * r),
    ?_, ?_, ?_, ?_⟩
  · exact (isCompact_closedBall q₀ (2 * r)).image_of_continuousOn
      ((continuousOn_lrstRead_id c c' x).mono fun q hq =>
        ⟨interior_subset (hball hq).1, (hball hq).2.1⟩)
  · rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' x _ q).1 (hball hq)).2.2
  · rintro _ ⟨q, hq, rfl⟩
    exact hPN q hq
  · filter_upwards [hid α c c' hc' _ hsub (isCompact_closedBall q₀ r),
      lrgcf_norm_sub_le (hΘ.2.1 α c c' hc') (isCompact_closedBall q₀ r) hsub hr]
      with k hk1 hk2
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ Metric.closedBall q₀ r := Metric.ball_subset_closedBall hq
    have ht : q.1 ∈ c.times := interior_subset (hsub hq').1
    rw [lrstRead_id_of_mem c c' x ht, hk1 q hq' ht]
    refine ⟨(q.1, Θ α c c' hc' k q), lrgcf_mem_double hq' (hk2 q hq'), ?_⟩
    exact lrstRead_id_of_mem c c' x (q := (q.1, Θ α c c' hc' k q)) ht

/-- **Agreement of two members along the reparametrizations.** -/
private theorem lrgcf_cross (hR : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hid : LrgcfChartIdentity A Θ rp) (α β : A.ι) {K : Set R.flow.SpaceTime}
    (hK : IsCompact K) (hKαβ : K ⊆ A.dom α ∩ A.dom β) :
    ∀ᶠ k in atTop, ∀ x ∈ K, A.map α k (rp α k x) = A.map β k (rp β k x) := by
  refine lrgcf_eventually_of_local hK fun x hxK => ?_
  have hx := hKαβ hxK
  obtain ⟨c, c', hc', q₀, r, hr, hball, -, hU⟩ :=
    lrgcf_local_chart hR hS (A.dom_subset α hx.1) ((A.dom_open α).inter (A.dom_open β)) hx
      univ_mem
  have hsub : Metric.closedBall q₀ r ⊆ lrstChartRegion₀ c c' (A.dom α ∩ A.dom β) :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  have hα := hsub.trans (lrgcf_region_mono c c' inter_subset_left)
  have hβ := hsub.trans (lrgcf_region_mono c c' inter_subset_right)
  have hQ := isCompact_closedBall q₀ r
  have hag := hΘ.2.2 α c c' hc' β c c' hc' ((fun q => (q, q)) '' Metric.closedBall q₀ r)
    (hQ.image (continuous_id.prodMk continuous_id)) (by
      rintro p ⟨q, hq, rfl⟩
      exact ⟨hα hq, hβ hq, fun _ _ => rfl⟩)
  refine ⟨_, hU, ?_⟩
  filter_upwards [hid α c c' hc' _ hα hQ, hid β c c' hc' _ hβ hQ, hag] with k h1 h2 h3
  rintro _ ⟨q, hq, rfl⟩
  have hq' : q ∈ Metric.closedBall q₀ r := Metric.ball_subset_closedBall hq
  have ht : q.1 ∈ c.times := interior_subset (hsub hq').1
  rw [lrstRead_id_of_mem c c' x ht, h1 q hq' ht, h2 q hq' ht]
  exact h3 (q, q) ⟨q, hq', rfl⟩ ht ht

/-- **The chart reads of the reparametrizations are the chartwise centres on compacta.** -/
private theorem lrgcf_read_eq {hR : R.times = Iic 0}
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) {rp : A.ι → ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (hid : LrgcfChartIdentity A Θ rp) (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQΩ : Q ⊆ lrstChartRegion₀ c c' (A.dom α)) :
    ∀ᶠ k in atTop, ∀ q ∈ Q, lrgcRead (rp α k) c c' q = Θ α c c' hc' k q := by
  have hmaps := (hΘ.2.1 α c c' hc').eventually_mapsTo hQ hQΩ continuous_snd.continuousOn
    c'.open_target fun q hq => (hQΩ hq).2.1
  filter_upwards [hid α c c' hc' Q hQΩ hQ, hmaps] with k h1 h2 q hq
  have ht : q.1 ∈ c.times := interior_subset (hQΩ hq).1
  simp only [lrgcRead, ht, ↓reduceDIte]
  rw [h1 q hq ht, lrgcChartInv_toSpaceTime]
  exact c'.right_inv (h2 hq)

end Local

/-! ## The assembly -/

open scoped Classical in
/-- **The structure fields over six children** (pieces, reparametrization, slice fields,
injectivity, equicontinuity, smoothness). -/
theorem limitRowGlueCenterFields_of_children
    (hpc : LimitRowGlueCenterFieldsPiecesStatement.{u} E)
    (hrp : LimitRowGlueCenterFieldsReparamStatement.{u} E)
    (hsl : LimitRowGlueCenterFieldsSliceStatement.{u} E)
    (hinj : LimitRowGlueCenterFieldsInjStatement.{u} E)
    (hec : LimitRowGlueCenterFieldsEquicontStatement.{u} E)
    (hsmc : LimitRowGlueCenterFieldsSmoothStatement.{u} E) :
    LimitRowGlueCenterFieldsStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A Θ hsm hconv hagr
  have hΘ : LrgcfThetaGood A Θ := ⟨hsm, hconv, hagr⟩
  rcases isEmpty_or_nonempty A.ι with hι | hι
  · exact ⟨{ map := fun k _ => (Z (φ (κ k))).p
             near := fun α => isEmptyElim α
             eventually_injOn := fun α => isEmptyElim α
             eventually_slice_smooth := fun α => isEmptyElim α
             eventually_joint_smooth := fun α => isEmptyElim α
             reparam := fun α => isEmptyElim α
             reparam_time := fun α => isEmptyElim α
             reparam_eq := fun α => isEmptyElim α
             reparam_tendsto := fun α => isEmptyElim α
             reparam_joint_smooth := fun α => isEmptyElim α
             reparam_joint := fun α => isEmptyElim α
             reparam_slice_smooth := fun α => isEmptyElim α
             reparam_slice := fun α => isEmptyElim α }⟩
  obtain ⟨αn, L, -, hLd, hLK⟩ := hpc Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A hι
  obtain ⟨rp, hrt, hid⟩ := hrp Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A Θ hΘ
  have hloc : LrgcfLocal A rp := lrgcf_local hZ.2.1 hS A hΘ hid
  set map : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ (κ k))).M := fun k x =>
    if h : ∃ n, x ∈ L n then A.map (αn (Nat.find h)) k (rp (αn (Nat.find h)) k x)
    else (Z (φ (κ k))).p with hmap
  -- `reparam_eq`
  have hreq : ∀ α, ∀ K : Set R.flow.SpaceTime, IsCompact K → K ⊆ A.dom α →
      ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧ K' ⊆ A.dom α ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
        rp α k x ∈ K' ∧ map k x = A.map α k (rp α k x) := by
    intro α K hK hKα
    obtain ⟨⟨N, hN⟩, hKL⟩ := hLK K hK (hKα.trans (A.dom_subset α))
    have hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ K' : Set R.flow.SpaceTime, IsCompact K' ∧
        K' ⊆ A.dom α ∧ ∀ᶠ k in atTop, ∀ y ∈ U, rp α k y ∈ K' := fun x hx => by
      obtain ⟨U, hU, K', h1, h2, -, h3⟩ := hloc α x (hKα hx) univ univ_mem
      exact ⟨U, hU, K', h1, h2, h3⟩
    choose U hU K' hK'c hK'α hev using hl
    obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
    refine ⟨⋃ i ∈ t, K' i i.2, t.isCompact_biUnion fun i _ => hK'c i i.2,
      iUnion₂_subset fun i _ => hK'α i i.2, ?_⟩
    have h1 : ∀ᶠ k in atTop, ∀ i ∈ t, ∀ y ∈ U i i.2, rp α k y ∈ K' i i.2 :=
      (eventually_all_finset t).2 fun i _ => hev i i.2
    have h2 : ∀ᶠ k in atTop, ∀ n ∈ Finset.range N, ∀ x ∈ K ∩ L n,
        A.map α k (rp α k x) = A.map (αn n) k (rp (αn n) k x) :=
      (eventually_all_finset _).2 fun n _ =>
        lrgcf_cross hZ.2.1 hS A hΘ hid α (αn n) (hKL n) fun x hx => ⟨hKα hx.1, hLd n hx.2⟩
    filter_upwards [h1, h2] with k hk1 hk2 x hx
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion₂.2 ⟨i, hi, hk1 i hi x hxi⟩
    · obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (hN hx)
      have hex : ∃ n, x ∈ L n := ⟨n, hxn⟩
      have hlt' : Nat.find hex < N := (Nat.find_min' hex hxn).trans_lt hn
      rw [hmap]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (hk2 (Nat.find hex) (Finset.mem_range.2 hlt') x ⟨hx, Nat.find_spec hex⟩).symm
  obtain ⟨hss, hjs⟩ :=
    hsmc Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A Θ hΘ rp hrt hid hloc map hreq
  obtain ⟨hsls, hsl'⟩ := hsl Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A Θ hΘ rp hrt hid hloc
  refine ⟨{ map := map
            near := ?_
            eventually_injOn := ?_
            eventually_slice_smooth := hss
            eventually_joint_smooth := hjs
            reparam := rp
            reparam_time := hrt
            reparam_eq := hreq
            reparam_tendsto := ?_
            reparam_joint_smooth := ?_
            reparam_joint := ?_
            reparam_slice_smooth := hsls
            reparam_slice := hsl' }⟩
  · -- `near`
    intro α K hK hKα ε hε
    obtain ⟨K', -, -, hev⟩ := hreq α K hK hKα
    have hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ U,
        riemannianEDistOf (I := 𝓘(ℝ, E))
          ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + y.time)) (A.map α k (rp α k y))
            (A.map α k y) < ENNReal.ofReal ε := by
      intro x hx
      obtain ⟨V, hV, hevV⟩ :=
        hec Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α x (hKα hx) ε hε
      obtain ⟨U, hU, K'', -, -, hK''V, hevU⟩ := hloc α x (hKα hx) V hV
      refine ⟨U ∩ V, inter_mem hU hV, ?_⟩
      filter_upwards [hevV, hevU] with k h1 h2 y hy
      have h := h1 (rp α k y) (hK''V (h2 y hy.1)) y hy.2 (hrt α k y)
      rwa [hrt α k y] at h
    filter_upwards [lrgcf_eventually_of_local hK hl, hev] with k h1 h2 x hx
    rw [(h2 x hx).2]
    exact h1 x hx
  · -- `eventually_injOn`
    intro α K hK hKα
    obtain ⟨K', hK'c, hK'α, hev⟩ := hreq α K hK hKα
    filter_upwards [hev, A.eventually_injOn α K' hK'c hK'α,
      hinj Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A Θ hΘ rp hrt hid hloc α K hK hKα]
      with k h1 h2 h3 x hx y hy hxy hm
    refine h3 x hx y hy hxy (h2 _ (h1 x hx).1 _ (h1 y hy).1 (by rw [hrt, hrt]; exact hxy) ?_)
    rw [← (h1 x hx).2, ← (h1 y hy).2]
    exact hm
  · -- `reparam_tendsto`
    intro α x hx N hN
    obtain ⟨U, hU, K', -, -, hK'N, hev⟩ := hloc α x hx N hN
    exact ⟨U, hU, hev.mono fun k hk y hy => hK'N (hk y hy)⟩
  · -- `reparam_joint_smooth`
    intro α c c' hc' Q hQ hQΩ
    have hΩ := lrgcf_isOpen_region c c' (A.dom_open α)
    obtain ⟨δ, hδ, hδΩ⟩ := hQ.exists_cthickening_subset_open hΩ hQΩ
    filter_upwards [lrgcf_read_eq A hΘ hid α c c' hc' (hQ.cthickening (r := δ)) hδΩ,
      hsm α c c' hc' Q hQΩ hQ] with k h1 h2 q hq
    refine (h2 q hq).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ Q hq)]
      with y hy
    exact h1 y (Metric.thickening_subset_cthickening δ Q hy)
  · -- `reparam_joint`
    intro α c c' hc'
    have hΩ := lrgcf_isOpen_region c c' (A.dom_open α)
    refine MapCInfConvergenceOnCompacts.of_locally_eventually_eqOn_compact hΩ fun q hq => ?_
    refine ⟨_, Θ α c c' hc', hΩ, hq, hconv α c c' hc', fun K hK hKU => ?_⟩
    filter_upwards [lrgcf_read_eq A hΘ hid α c c' hc' hK fun y hy => (hKU hy).1] with k hk
    exact fun y hy => hk y hy

end RicciFlow.Bamler.Structure
