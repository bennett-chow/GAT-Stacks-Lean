/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsAssembly

/-! # The reparametrization family from good chartwise centres

Proves `LimitRowGlueCenterFieldsReparamStatement E` (`LimitRowGlueCenterFields.lean`).

*Construction.* `ℛ*` is σ-compact (`limitRowStarTopology`) and Hausdorff (`ℛ* ⊆ ℛ`). Every
point of `ℛ*` is the chart point of the centre of a chart ball `B(q₀, r)` at interior chart
times, with closed ball over `ℛ*`, whose image is open; countably many images `B_n` cover `ℛ*`.
For `x` in some `B_n`, with `n` least and `x = P_n(p)`, set
`Θ^α_k x = P_n(σ, Θ^{α,c_n,c_n'}_k(p))` (`x` elsewhere), where `P_n(σ, z) = c_n(c_n'⁻¹ z, σ)`.

*Chart identity.* For a compact `Q` of chart coordinates over `W_α` in a chart `(c, c')`, its
image lies in finitely many `B_n`, `n < N`. For each `n`, the set of matched pairs
`(q, p) ∈ Q × B̄(q₀_n, r_n)` with `P(q) = P_n(p)` is compact (`ℛ*` is Hausdorff), so the centres
agree there (`LrgccCentresAgree`): `ψ^α_k(P(σ, Θ_k q)) = ψ^α_k(P_n(σ, Θ^n_k p))`. Both points
lie, for large `k`, in a fixed compact subset of `W_α` (images of closed thickenings, since
`Θ → Prod.snd` uniformly) at the same time, so `A.eventually_injOn` gives the identity.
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

/-- Matched pairs of two sets under two maps. -/
private def lrgcfrMatch {X Y₁ Y₂ : Type*} (A₁ : Set Y₁) (A₂ : Set Y₂) (f₁ : Y₁ → X)
    (f₂ : Y₂ → X) : Set (Y₁ × Y₂) :=
  {z | z.1 ∈ A₁ ∧ z.2 ∈ A₂ ∧ f₁ z.1 = f₂ z.2}

private theorem lrgcfr_mem_match {X Y₁ Y₂ : Type*} {A₁ : Set Y₁} {A₂ : Set Y₂} {f₁ : Y₁ → X}
    {f₂ : Y₂ → X} {z : Y₁ × Y₂} :
    z ∈ lrgcfrMatch A₁ A₂ f₁ f₂ ↔ z.1 ∈ A₁ ∧ z.2 ∈ A₂ ∧ f₁ z.1 = f₂ z.2 :=
  Iff.rfl

/-- Matched pairs of compact sets under maps continuous into a Hausdorff subspace form a compact
set. -/
private theorem lrgcfr_isCompact_match {X Y₁ Y₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {S : Set X} [T2Space S]
    {A₁ : Set Y₁} {A₂ : Set Y₂} (h₁ : IsCompact A₁) (h₂ : IsCompact A₂) {f₁ : Y₁ → X}
    {f₂ : Y₂ → X} (hf₁ : ContinuousOn f₁ A₁) (hf₂ : ContinuousOn f₂ A₂)
    (hS₁ : MapsTo f₁ A₁ S) (hS₂ : MapsTo f₂ A₂ S) :
    IsCompact (lrgcfrMatch A₁ A₂ f₁ f₂) := by
  have hT : IsCompact (A₁ ×ˢ A₂) := h₁.prod h₂
  have := isCompact_iff_compactSpace.1 hT
  have hg₁ : Continuous fun z : (A₁ ×ˢ A₂ : Set (Y₁ × Y₂)) =>
      (⟨f₁ z.1.1, hS₁ z.2.1⟩ : S) :=
    (hf₁.comp_continuous (continuous_fst.comp continuous_subtype_val) fun z => z.2.1).subtype_mk _
  have hg₂ : Continuous fun z : (A₁ ×ˢ A₂ : Set (Y₁ × Y₂)) =>
      (⟨f₂ z.1.2, hS₂ z.2.2⟩ : S) :=
    (hf₂.comp_continuous (continuous_snd.comp continuous_subtype_val) fun z => z.2.2).subtype_mk _
  have hcl : IsClosed {z : (A₁ ×ˢ A₂ : Set (Y₁ × Y₂)) |
      (⟨f₁ z.1.1, hS₁ z.2.1⟩ : S) = ⟨f₂ z.1.2, hS₂ z.2.2⟩} := isClosed_eq hg₁ hg₂
  convert hcl.isCompact.image continuous_subtype_val using 1
  ext z
  constructor
  · rintro ⟨hz1, hz2, he⟩
    exact ⟨⟨z, hz1, hz2⟩, Subtype.ext he, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2.1, w.2.2, congrArg Subtype.val hw⟩

/-- A point within `δ` of a point of `Q` in the second coordinate lies in the closed
`δ`-thickening of `Q`. -/
private theorem lrgcfr_mem_cthickening {d : ℕ} {Q : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q ∈ Q) {w : EuclideanSpace ℝ (Fin d)} {δ : ℝ}
    (hw : ‖w - q.2‖ ≤ δ) : (q.1, w) ∈ Metric.cthickening δ Q := by
  refine Metric.mem_cthickening_of_dist_le _ q _ _ hq ?_
  rw [Prod.dist_eq, dist_self, dist_eq_norm]
  exact max_le ((norm_nonneg _).trans hw) hw

/-- Order-`0` consequence of `C^∞` convergence to `Prod.snd`. -/
private theorem lrgcfr_norm_sub_le {d : ℕ}
    {Θ : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (h : MapCInfConvergenceOnCompacts U Θ Prod.snd)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q) (hQU : Q ⊆ U) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ q ∈ Q, ‖Θ k q - q.2‖ ≤ ε := by
  obtain ⟨k0, hk0⟩ := h Q hQ hQU 0 ε hε
  refine eventually_atTop.2 ⟨k0, fun k hk q hq => ?_⟩
  have h0 := hk0 k hk 0 le_rfl q hq
  simpa only [mapDerivNorm, norm_iteratedFDeriv_zero] using h0

/-! ## Chart reads -/

section ChartRead

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The time of a chart point is the chart time. -/
private theorem lrgcfr_time (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (h : q.1 ∈ c.times) :
    ((lrstRead (fun x : F.SpaceTime => x) d c c' q).time : ℝ) = q.1 := by
  rw [lrstRead_id_of_mem c c' d h]
  rfl

/-- The chart region is monotone in the space-time set. -/
private theorem lrgcfr_region_mono (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S S' : Set F.SpaceTime} (h : S ⊆ S') :
    lrstChartRegion₀ c c' S ⊆ lrstChartRegion₀ c c' S' :=
  fun _ hq => ⟨hq.1, hq.2.1, fun hs => h (hq.2.2 hs)⟩

/-- The chart region over an open set of space-time is open. -/
private theorem lrgcfr_isOpen_region (c : F.RegularChart)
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
private theorem lrgcfr_isOpen_image (c : F.RegularChart)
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

/-- The chart point read of a compact set of the chart region over `S` is compact and lies in
`S`. -/
private theorem lrgcfr_image (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    {S : Set F.SpaceTime} {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQS : Q ⊆ lrstChartRegion₀ c c' S) :
    IsCompact (lrstRead (fun x : F.SpaceTime => x) d c c' '' Q) ∧
      lrstRead (fun x : F.SpaceTime => x) d c c' '' Q ⊆ S := by
  refine ⟨hQ.image_of_continuousOn ((continuousOn_lrstRead_id c c' d).mono fun q hq =>
    ⟨interior_subset (hQS hq).1, (hQS hq).2.1⟩), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ((mem_lrstChartRegion₀_iff c c' d S q).1 (hQS hq)).2.2

/-- The chart point read is continuous on a subset of the chart region. -/
private theorem lrgcfr_continuousOn (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (d : F.SpaceTime)
    {S : Set F.SpaceTime} {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))}
    (hQS : Q ⊆ lrstChartRegion₀ c c' S) :
    ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c') Q :=
  (continuousOn_lrstRead_id c c' d).mono fun _ hq =>
    ⟨interior_subset (hQS hq).1, (hQS hq).2.1⟩

/-! ## The least-index reparametrization -/

/-- The image `B_n = P_n(B(q₀_n, r_n))` of the `n`-th chart ball. -/
private def lrgcfrBall (cn : ℕ → F.RegularChart)
    (cn' : ∀ n, OpenPartialHomeomorph (cn n).Carrier (EuclideanSpace ℝ (Fin (cn n).dim)))
    (dn : ℕ → F.SpaceTime) (qn : ∀ n, ℝ × EuclideanSpace ℝ (Fin (cn n).dim)) (rn : ℕ → ℝ)
    (n : ℕ) : Set F.SpaceTime :=
  lrstRead (fun x : F.SpaceTime => x) (dn n) (cn n) (cn' n) '' Metric.ball (qn n) (rn n)

open scoped Classical in
/-- The least-index reparametrization: for `x ∈ B_n` with `n` least and `x = P_n(p)`, the point
`P_n(σ, Θ_n k p)`; `x` off the balls. -/
private def lrgcfrMap (cn : ℕ → F.RegularChart)
    (cn' : ∀ n, OpenPartialHomeomorph (cn n).Carrier (EuclideanSpace ℝ (Fin (cn n).dim)))
    (dn : ℕ → F.SpaceTime) (qn : ∀ n, ℝ × EuclideanSpace ℝ (Fin (cn n).dim)) (rn : ℕ → ℝ)
    (Θn : ∀ n, ℕ → ℝ × EuclideanSpace ℝ (Fin (cn n).dim) → EuclideanSpace ℝ (Fin (cn n).dim))
    (k : ℕ) (x : F.SpaceTime) : F.SpaceTime :=
  if h : ∃ n, x ∈ lrgcfrBall cn cn' dn qn rn n then
    lrstRead (fun y : F.SpaceTime => y) (dn (Nat.find h)) (cn (Nat.find h)) (cn' (Nat.find h))
      ((Classical.choose (Nat.find_spec h)).1,
        Θn (Nat.find h) k (Classical.choose (Nat.find_spec h)))
  else x

open scoped Classical in
private theorem lrgcfrMap_spec (cn : ℕ → F.RegularChart)
    (cn' : ∀ n, OpenPartialHomeomorph (cn n).Carrier (EuclideanSpace ℝ (Fin (cn n).dim)))
    (dn : ℕ → F.SpaceTime) (qn : ∀ n, ℝ × EuclideanSpace ℝ (Fin (cn n).dim)) (rn : ℕ → ℝ)
    (Θn : ∀ n, ℕ → ℝ × EuclideanSpace ℝ (Fin (cn n).dim) → EuclideanSpace ℝ (Fin (cn n).dim))
    {x : F.SpaceTime} (h : ∃ n, x ∈ lrgcfrBall cn cn' dn qn rn n) :
    ∃ (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin (cn n).dim)),
      (∀ m, x ∈ lrgcfrBall cn cn' dn qn rn m → n ≤ m) ∧ p ∈ Metric.ball (qn n) (rn n) ∧
      lrstRead (fun y : F.SpaceTime => y) (dn n) (cn n) (cn' n) p = x ∧
      ∀ k, lrgcfrMap cn cn' dn qn rn Θn k x =
        lrstRead (fun y : F.SpaceTime => y) (dn n) (cn n) (cn' n) (p.1, Θn n k p) := by
  have hs := Classical.choose_spec (Nat.find_spec h)
  refine ⟨Nat.find h, Classical.choose (Nat.find_spec h), fun m hm => Nat.find_min' h hm,
    hs.1, hs.2, fun k => ?_⟩
  rw [lrgcfrMap, dite_eq_left h]

/-- The least-index reparametrization preserves time. -/
private theorem lrgcfrMap_time (cn : ℕ → F.RegularChart)
    (cn' : ∀ n, OpenPartialHomeomorph (cn n).Carrier (EuclideanSpace ℝ (Fin (cn n).dim)))
    (dn : ℕ → F.SpaceTime) (qn : ∀ n, ℝ × EuclideanSpace ℝ (Fin (cn n).dim)) (rn : ℕ → ℝ)
    (Θn : ∀ n, ℕ → ℝ × EuclideanSpace ℝ (Fin (cn n).dim) → EuclideanSpace ℝ (Fin (cn n).dim))
    (hb : ∀ n, ∀ q ∈ Metric.ball (qn n) (rn n), q.1 ∈ (cn n).times) (k : ℕ) (x : F.SpaceTime) :
    ((lrgcfrMap cn cn' dn qn rn Θn k x).time : ℝ) = x.time := by
  by_cases h : ∃ n, x ∈ lrgcfrBall cn cn' dn qn rn n
  · obtain ⟨n, p, -, hp, hPp, hrp⟩ := lrgcfrMap_spec cn cn' dn qn rn Θn h
    rw [hrp k, lrgcfr_time (cn n) (cn' n) (dn n) (q := (p.1, Θn n k p)) (hb n p hp), ← hPp,
      lrgcfr_time (cn n) (cn' n) (dn n) (hb n p hp)]
  · rw [lrgcfrMap, dite_eq_right h]

end ChartRead

/-! ## The chart identity -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Identity

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- **One chart ball against a compact set of chart coordinates.** The `(α, c₂, c₂')` centres of
the points of `B̄(q₂, r₂)` matched with points of `Q` land, for large `k`, in a fixed compact
subset of `W_α`, and have the same `ψ^α_k`-image as the matched `(α, c, c')` centres. -/
private theorem lrgcfr_step (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) [T2Space (limitRowStar Z φ R C M a hI hIn hcompat)] (α : A.ι)
    (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (d : R.flow.SpaceTime)
    {Q : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))} (hQ : IsCompact Q)
    (hQc : Q ⊆ lrstChartRegion₀ c c' (A.dom α)) (c₂ : R.flow.RegularChart)
    (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim)))
    (hc₂' : c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier) (d₂ : R.flow.SpaceTime)
    (q₂ : ℝ × EuclideanSpace ℝ (Fin c₂.dim)) (r₂ : ℝ)
    (hb₂ : Metric.closedBall q₂ r₂ ⊆
      lrstChartRegion₀ c₂ c₂' (limitRowStar Z φ R C M a hI hIn hcompat)) :
    ∃ K₂ : Set R.flow.SpaceTime, IsCompact K₂ ∧ K₂ ⊆ A.dom α ∧ ∀ᶠ k in atTop, ∀ q ∈ Q,
      ∀ p ∈ Metric.closedBall q₂ r₂,
      lrstRead (fun y : R.flow.SpaceTime => y) d c c' q =
          lrstRead (fun y : R.flow.SpaceTime => y) d₂ c₂ c₂' p →
        lrstRead (fun y : R.flow.SpaceTime => y) d₂ c₂ c₂' (p.1, Θ α c₂ c₂' hc₂' k p) ∈ K₂ ∧
        A.map α k (lrstRead (fun y : R.flow.SpaceTime => y) d c c' (q.1, Θ α c c' hc' k q)) =
          A.map α k
            (lrstRead (fun y : R.flow.SpaceTime => y) d₂ c₂ c₂' (p.1, Θ α c₂ c₂' hc₂' k p)) := by
  have hPS : MapsTo (lrstRead (fun y : R.flow.SpaceTime => y) d c c') Q
      (limitRowStar Z φ R C M a hI hIn hcompat) := fun q hq =>
    A.dom_subset α (((mem_lrstChartRegion₀_iff c c' d _ q).1 (hQc hq)).2.2)
  have hP₂S : MapsTo (lrstRead (fun y : R.flow.SpaceTime => y) d₂ c₂ c₂')
      (Metric.closedBall q₂ r₂) (limitRowStar Z φ R C M a hI hIn hcompat) := fun p hp =>
    ((mem_lrstChartRegion₀_iff c₂ c₂' d₂ _ p).1 (hb₂ hp)).2.2
  have hTc := lrgcfr_isCompact_match hQ (isCompact_closedBall q₂ r₂)
    (lrgcfr_continuousOn c c' d hQc) (lrgcfr_continuousOn c₂ c₂' d₂ hb₂) hPS hP₂S
  have hT₂ : Prod.snd '' lrgcfrMatch Q (Metric.closedBall q₂ r₂)
      (lrstRead (fun y : R.flow.SpaceTime => y) d c c')
      (lrstRead (fun y : R.flow.SpaceTime => y) d₂ c₂ c₂') ⊆
      lrstChartRegion₀ c₂ c₂' (A.dom α) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz1, hz2, he⟩ := lrgcfr_mem_match.1 hz
    have h2 := hb₂ hz2
    refine (mem_lrstChartRegion₀_iff c₂ c₂' d₂ _ _).2 ⟨h2.1, h2.2.1, ?_⟩
    rw [← he]
    exact ((mem_lrstChartRegion₀_iff c c' d _ _).1 (hQc hz1)).2.2
  have hT₂c := hTc.image continuous_snd
  obtain ⟨δ, hδ, hδU⟩ :=
    hT₂c.exists_cthickening_subset_open (lrgcfr_isOpen_region c₂ c₂' (A.dom_open α)) hT₂
  obtain ⟨hKc, hKW⟩ := lrgcfr_image c₂ c₂' d₂ hT₂c.cthickening hδU
  refine ⟨_, hKc, hKW, ?_⟩
  have hag := hΘ.2.2 α c c' hc' α c₂ c₂' hc₂' _ hTc (by
    intro z hz
    obtain ⟨hz1, hz2, he⟩ := lrgcfr_mem_match.1 hz
    refine ⟨hQc hz1, hT₂ ⟨z, hz, rfl⟩, fun h₁ h₂ => ?_⟩
    rw [← lrstRead_id_of_mem c c' d h₁, ← lrstRead_id_of_mem c₂ c₂' d₂ h₂]
    exact he)
  filter_upwards [lrgcfr_norm_sub_le (hΘ.2.1 α c₂ c₂' hc₂') hT₂c hT₂ hδ, hag] with k h1 h2
  intro q hq p hp he
  have hz : (q, p) ∈ lrgcfrMatch Q (Metric.closedBall q₂ r₂)
      (lrstRead (fun y : R.flow.SpaceTime => y) d c c')
      (lrstRead (fun y : R.flow.SpaceTime => y) d₂ c₂ c₂') := lrgcfr_mem_match.2 ⟨hq, hp, he⟩
  have h₁ : q.1 ∈ c.times := interior_subset (hQc hq).1
  have h₂ : p.1 ∈ c₂.times := interior_subset (hb₂ hp).1
  have hpT := mem_image_of_mem Prod.snd hz
  refine ⟨⟨(p.1, Θ α c₂ c₂' hc₂' k p), lrgcfr_mem_cthickening hpT (h1 p hpT), rfl⟩, ?_⟩
  rw [lrstRead_id_of_mem c c' d (q := (q.1, Θ α c c' hc' k q)) h₁,
    lrstRead_id_of_mem c₂ c₂' d₂ (q := (p.1, Θ α c₂ c₂' hc₂' k p)) h₂]
  exact h2 (q, p) hz h₁ h₂

/-- **The chart identity of the least-index reparametrization.** -/
private theorem lrgcfr_identity (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {Θ : A.ι → ∀ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
      c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
      ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim)}
    (hΘ : LrgcfThetaGood A Θ) [T2Space (limitRowStar Z φ R C M a hI hIn hcompat)]
    (cn : ℕ → R.flow.RegularChart)
    (cn' : ∀ n, OpenPartialHomeomorph (cn n).Carrier (EuclideanSpace ℝ (Fin (cn n).dim)))
    (hcn' : ∀ n, cn' n ∈ atlas (EuclideanSpace ℝ (Fin (cn n).dim)) (cn n).Carrier)
    (dn : ℕ → R.flow.SpaceTime) (qn : ∀ n, ℝ × EuclideanSpace ℝ (Fin (cn n).dim))
    (rn : ℕ → ℝ)
    (hb : ∀ n, Metric.closedBall (qn n) (rn n) ⊆
      lrstChartRegion₀ (cn n) (cn' n) (limitRowStar Z φ R C M a hI hIn hcompat))
    (hcov : ∀ K : Set R.flow.SpaceTime, IsCompact K →
      K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
      ∃ N : ℕ, ∀ x ∈ K, ∃ n < N, x ∈ lrgcfrBall cn cn' dn qn rn n)
    (d₀ : R.flow.SpaceTime) :
    LrgcfChartIdentity A Θ
      (fun α => lrgcfrMap cn cn' dn qn rn fun n => Θ α (cn n) (cn' n) (hcn' n)) := by
  intro α c c' hc' Q hQc hQ
  obtain ⟨hKc, hKW⟩ := lrgcfr_image c c' d₀ hQ hQc
  obtain ⟨N, hN⟩ := hcov _ hKc (hKW.trans (A.dom_subset α))
  obtain ⟨δ, hδ, hδU⟩ :=
    hQ.exists_cthickening_subset_open (lrgcfr_isOpen_region c c' (A.dom_open α)) hQc
  obtain ⟨hK0c, hK0W⟩ := lrgcfr_image c c' d₀ hQ.cthickening hδU
  have hstep := fun n => lrgcfr_step A hΘ α c c' hc' d₀ hQ hQc (cn n) (cn' n) (hcn' n) (dn n)
    (qn n) (rn n) (hb n)
  choose K₂ hK₂c hK₂W hK₂ev using hstep
  have hK'c : IsCompact (lrstRead (fun y : R.flow.SpaceTime => y) d₀ c c' ''
      Metric.cthickening δ Q ∪ ⋃ n ∈ Finset.range N, K₂ n) :=
    hK0c.union ((Finset.range N).isCompact_biUnion fun n _ => hK₂c n)
  have hK'W : lrstRead (fun y : R.flow.SpaceTime => y) d₀ c c' '' Metric.cthickening δ Q ∪
      ⋃ n ∈ Finset.range N, K₂ n ⊆ A.dom α :=
    union_subset hK0W (iUnion₂_subset fun n _ => hK₂W n)
  filter_upwards [lrgcfr_norm_sub_le (hΘ.2.1 α c c' hc') hQ hQc hδ,
    (eventually_all_finset (Finset.range N)).2 fun n _ => hK₂ev n,
    A.eventually_injOn α _ hK'c hK'W] with k h1 h2 h3
  intro q hq h
  rw [← lrstRead_id_of_mem c c' d₀ h,
    ← lrstRead_id_of_mem c c' d₀ (q := (q.1, Θ α c c' hc' k q)) h]
  obtain ⟨m, hmN, hm⟩ := hN _ ⟨q, hq, rfl⟩
  obtain ⟨n, p, hmin, hp, hPp, hrp⟩ := lrgcfrMap_spec cn cn' dn qn rn
    (fun n => Θ α (cn n) (cn' n) (hcn' n)) ⟨m, hm⟩
  have hnN : n ∈ Finset.range N := Finset.mem_range.2 ((hmin m hm).trans_lt hmN)
  rw [hrp k]
  have hp' := Metric.ball_subset_closedBall hp
  obtain ⟨hin, heq⟩ := h2 n hnN q hq p hp' hPp.symm
  have h₂ : p.1 ∈ (cn n).times := interior_subset (hb n hp').1
  have htp : p.1 = q.1 := by
    have ht : ((lrstRead (fun y : R.flow.SpaceTime => y) (dn n) (cn n) (cn' n) p).time : ℝ) =
        (lrstRead (fun y : R.flow.SpaceTime => y) d₀ c c' q).time := by rw [hPp]
    rwa [lrgcfr_time _ _ _ h₂, lrgcfr_time _ _ _ h] at ht
  refine h3 _ (Or.inr (mem_iUnion₂.2 ⟨n, hnN, hin⟩)) _
    (Or.inl ⟨(q.1, Θ α c c' hc' k q), lrgcfr_mem_cthickening hq (h1 q hq), rfl⟩) ?_ heq.symm
  rw [lrgcfr_time (cn n) (cn' n) (dn n) (q := (p.1, Θ α (cn n) (cn' n) (hcn' n) k p)) h₂,
    lrgcfr_time c c' d₀ (q := (q.1, Θ α c c' hc' k q)) h]
  exact htp

/-- **Chart balls at points of `ℛ*`.** A point `x ∈ ℛ* ∩ S` (`S` open) is the chart point of the
centre `q₀` of a ball of chart coordinates at interior chart times, whose closed ball lies over
`S` and whose image is a neighbourhood of `x`. -/
private theorem lrgcfr_local_chart (hR₀ : R.times = Iic 0)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {S : Set R.flow.SpaceTime} (hSo : IsOpen S) (hxS : x ∈ S) :
    ∃ (c : R.flow.RegularChart)
      (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
      (_ : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
      (q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim)) (r : ℝ), 0 < r ∧
      Metric.closedBall q₀ r ⊆ lrstChartRegion₀ c c' S ∧
      lrstRead (fun y => y) x c c' '' Metric.ball q₀ r ∈ 𝓝 x := by
  have hreg := limitRowStar_subset_regularPart hR₀ hS hI hIn hcompat hx
  obtain ⟨c, hct, ⟨⟨y, t⟩, hyt⟩⟩ := hreg
  obtain ⟨⟨-, htime⟩, -⟩ := hx
  have htx : (t : ℝ) = x.time := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hyt
  have hRn : R.times ∈ 𝓝 (x.time : ℝ) :=
    Filter.mem_of_superset (Iic_mem_nhds htime) fun s hs => by rw [hR₀]; exact hs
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
  have hG := hPc.isOpen_inter_preimage hO hSo
  have hq₀G : q₀ ∈ (interior c.times ×ˢ c'.target) ∩ P ⁻¹' S :=
    ⟨hq₀O, by rw [mem_preimage, hPq₀]; exact hxS⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG q₀ hq₀G
  have hsub : Metric.closedBall q₀ (ε / 2) ⊆ (interior c.times ×ˢ c'.target) ∩ P ⁻¹' S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  refine ⟨c, c', chart_mem_atlas _ y, q₀, ε / 2, by positivity, fun q hq => ?_, ?_⟩
  · have h := hsub hq
    exact (mem_lrstChartRegion₀_iff c c' x S q).2 ⟨h.1.1, h.1.2, h.2⟩
  · have hVO : Metric.ball q₀ (ε / 2) ⊆ interior c.times ×ˢ c'.target := fun q hq =>
      (hsub (Metric.ball_subset_closedBall hq)).1
    refine (lrgcfr_isOpen_image c c' x Metric.isOpen_ball hVO).mem_nhds ?_
    exact ⟨q₀, Metric.mem_ball_self (by positivity), hPq₀⟩

end Identity

/-! ## The reparametrization family -/

/-- **The reparametrization family** (`LimitRowGlueCenterFieldsReparamStatement`). -/
theorem limitRowGlueCenterFieldsReparam : LimitRowGlueCenterFieldsReparamStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ _ A Θ hΘ
  obtain ⟨-, hsc⟩ := limitRowStarTopology Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  have hT2 : T2Space (limitRowStar Z φ R C M a hI hIn hcompat) :=
    t2Space_of_subset (limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat)
  have hloc : ∀ x : limitRowStar Z φ R C M a hI hIn hcompat,
      ∃ (c : R.flow.RegularChart)
        (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
        (_ : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
        (q₀ : ℝ × EuclideanSpace ℝ (Fin c.dim)) (r : ℝ),
        Metric.closedBall q₀ r ⊆
          lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) ∧
        lrstRead (fun y => y) (x : R.flow.SpaceTime) c c' '' Metric.ball q₀ r ∈
          𝓝 (x : R.flow.SpaceTime) := fun x => by
    obtain ⟨α, hα⟩ := mem_iUnion.1 (A.cover x.2)
    obtain ⟨c, c', hc', q₀, r, -, hb, hn⟩ :=
      lrgcfr_local_chart hZ.2.1 hS x.2 (A.dom_open α) hα
    exact ⟨c, c', hc', q₀, r, hb.trans (lrgcfr_region_mono c c' (A.dom_subset α)), hn⟩
  choose cx cx' hcx' qx rx hbx hnx using hloc
  obtain ⟨s, hsct, hsU⟩ := countable_cover_nhds
    fun x : limitRowStar Z φ R C M a hI hIn hcompat =>
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hnx x)
  rcases s.eq_empty_or_nonempty with hs0 | hsne
  · refine ⟨fun _ _ x => x, fun _ _ _ => rfl, ?_⟩
    intro α c c' hc' Q hQc _
    refine Eventually.of_forall fun k q hq h => ?_
    exfalso
    have hx : c.toSpaceTime (c'.symm q.2, ⟨q.1, h⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
      A.dom_subset α ((hQc hq).2.2 h)
    have h' : (⟨_, hx⟩ : limitRowStar Z φ R C M a hI hIn hcompat) ∈ univ := mem_univ _
    rw [← hsU, hs0] at h'
    simp at h'
  obtain ⟨f, hf⟩ := hsct.exists_eq_range hsne
  have hBo : ∀ n, IsOpen (lrgcfrBall (fun n => cx (f n)) (fun n => cx' (f n))
      (fun n => (f n : R.flow.SpaceTime)) (fun n => qx (f n)) (fun n => rx (f n)) n) := fun n =>
    lrgcfr_isOpen_image (cx (f n)) (cx' (f n)) _ Metric.isOpen_ball fun q hq =>
      ⟨(hbx (f n) (Metric.ball_subset_closedBall hq)).1,
        (hbx (f n) (Metric.ball_subset_closedBall hq)).2.1⟩
  have hcov : ∀ K : Set R.flow.SpaceTime, IsCompact K →
      K ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
      ∃ N : ℕ, ∀ x ∈ K, ∃ n < N, x ∈ lrgcfrBall (fun n => cx (f n)) (fun n => cx' (f n))
        (fun n => (f n : R.flow.SpaceTime)) (fun n => qx (f n)) (fun n => rx (f n)) n := by
    intro K hK hKS
    have hpre : IsCompact (((↑) : limitRowStar Z φ R C M a hI hIn hcompat → _) ⁻¹' K) := by
      refine Subtype.isCompact_iff.2 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKS]
    obtain ⟨t, ht⟩ := hpre.elim_finite_subcover
      (fun n => ((↑) : limitRowStar Z φ R C M a hI hIn hcompat → _) ⁻¹'
        lrgcfrBall (fun n => cx (f n)) (fun n => cx' (f n))
          (fun n => (f n : R.flow.SpaceTime)) (fun n => qx (f n)) (fun n => rx (f n)) n)
      (fun n => (hBo n).preimage continuous_subtype_val) (by
        intro y _
        have h : y ∈ (univ : Set (limitRowStar Z φ R C M a hI hIn hcompat)) := mem_univ y
        rw [← hsU] at h
        obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 h
        rw [hf] at hx
        obtain ⟨n, rfl⟩ := hx
        exact mem_iUnion.2 ⟨n, hy⟩)
    refine ⟨t.sup id + 1, fun y hy => ?_⟩
    obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.1
      (ht (show (⟨y, hKS hy⟩ : limitRowStar Z φ R C M a hI hIn hcompat) ∈
        ((↑) ⁻¹' K : Set (limitRowStar Z φ R C M a hI hIn hcompat)) from hy))
    exact ⟨n, Nat.lt_succ_of_le (Finset.le_sup (f := id) hn), hyn⟩
  refine ⟨fun α => lrgcfrMap (fun n => cx (f n)) (fun n => cx' (f n))
      (fun n => (f n : R.flow.SpaceTime)) (fun n => qx (f n)) (fun n => rx (f n))
      fun n => Θ α (cx (f n)) (cx' (f n)) (hcx' (f n)), fun α k x => ?_, ?_⟩
  · exact lrgcfrMap_time _ _ _ _ _ _ (fun n q hq =>
      interior_subset (hbx (f n) (Metric.ball_subset_closedBall hq)).1) k x
  · exact lrgcfr_identity A hΘ (fun n => cx (f n)) (fun n => cx' (f n)) (fun n => hcx' (f n))
      (fun n => (f n : R.flow.SpaceTime)) (fun n => qx (f n)) (fun n => rx (f n))
      (fun n => hbx (f n)) hcov (f 0 : R.flow.SpaceTime)

end RicciFlow.Bamler.Structure
