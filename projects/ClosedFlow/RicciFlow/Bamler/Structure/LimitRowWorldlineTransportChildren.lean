/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.Structure.LimitRowConvergentPointFloorProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeProved
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseSpatial
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseWindow
import RicciFlow.Bamler.Structure.RowSliceGenGlueAlongTendstoStar
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsClosed
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-! # Worldline transport for limit rows over one child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21: (b) `ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of regular points is
`ψ_k⁻¹`-convergence); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 (the
glued maps of the whole sequence).

`limitRowWorldlineTransport_of_children` proves the frozen `LimitRowWorldlineTransportStatement`
(`CentredPastFlatLimitAdapterChildren.lean`, child 8) from one analytic child,
`LimitRowImageWorldlineCloseStatement` (closeness to the images of a chart worldline is carried
from the time `t` down to the time `t'`). The rest is proved here from proved results:

* the window `(t' - 1, 0)` and its `Setting` (`IsLimitRowSlabLimit.exists_setting_restrict`);
* glued maps `D` along the whole sequence tied to `C` (`limitRowSpacetimeWholeSequence'` over
  `limitRowSpacetimeGlueAlongTendsto_of_core`, as in
  `codimTwoBadRowSliceConvergenceTail_of_children`);
* `ℛ → ℛ*` on the worldline segment: interior chart times give regular points
  (`RegularChart.isRegularPoint`), and `mem_limitRowStar_of_regularStar` with the proved
  `limitRowRegularStar`;
* **the converse of Theorem 9.31(c)**, `limitRowConvergeImageClose` (proved, no child): row
  points converging within `C` to `p ∈ ℛ*` at the time `t(p)` are eventually close to
  `ψ_k p`, by Lane C's `limitRowConvergentPointFloor` (floors at such points) and
  `limitRowFloorPointsClose'` (floor points with a common limit are close);
* the point clause `D.point_tendsto` at `c(q, t')` along `κ` (`LimitRowAlongPointsConverge.comp'`)
  and the stability of convergence within `C` under small same-time perturbations
  (`PointConvergesWithin.of_tendsto_edist`).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer binder,
`ℛ = ℛ*`, fixed-time nullity, `prop161_frontier` or `cor162_canonical_frontier` input is a
binder of any statement here.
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (closeness to the image of a chart worldline is carried down in time; Bamler II
Theorem 9.31(b)).** In the window setting, for glued maps `D` along the whole sequence, a regular
chart `c`, a point `q` of it and times `t' ≤ t` with `[t', t]` interior to the chart times and the
worldline points `c(q, s)`, `s ∈ [t', t]`, in `ℛ*`: if row points `x_n` of `Z (φ (κ n))` are
eventually arbitrarily close to `ψ_{κ n}(c(q, t))` in `g(T + t)`, then they are eventually
arbitrarily close to `ψ_{κ n}(c(q, t'))` in `g(T + t')`.

*Why true (route).* The segment `K = {c(q, s) : s ∈ [t', t]}` is a compact subset of `ℛ*`.
By `radius_lower` on a compact neighbourhood of `K` in `ℛ*`, eventually `r_Rm ≥ r` at
`(ψ_k c(q, s), T_k + s)`, so `|Rm| ≤ r⁻²` on `B_{g(T+s)}(ψ_k c(q, s), r) × [T_k + s - r², T_k + s]`.
By `time_vector` and `joint_metric` on `K`, `|∂_s ψ_k(c(q, s))|_{g(T_k + s)} → 0` uniformly in
`s ∈ [t', t]` (as in `LimitRowWholePrimeDenseSpatialWorldlineStatement`). Put
`f_n(s) = d_{g(T + s)}(ψ_{κ n} c(q, s), x_n)` (`x_n` is static). While `f_n(s) < r/2` a minimizing
`g(T + s)`-geodesic lies in the ball, so the Ricci flow distance distortion gives
`|f_n'(s)| ≤ C(dim) r⁻² f_n(s) + |∂_s ψ_{κ n} c(q, s)|` (upper Dini derivatives); Grönwall from `t`
down to `t'` gives `f_n(t') ≤ e^{C r⁻² (t - t')} (f_n(t) + (t - t') o(1)) → 0`, and the bound
keeps `f_n < r/2` on the whole segment for large `n` (continuity argument). Producers:
`limitRowWholePrimeDenseSpatialWorldline` (the image worldline is nearly static),
`curvatureRadius` floors (`LimitRowGlueFloors*`), `metricFlowOfRicciFlowOn_edist_lt_of_ricci_le`
(`RicciFlowOnKernelCloseEdist.lean`). Size: 300–450 lines; if over, split at the same binders
into (a) the image worldline is nearly static, `sup_{s ∈ [t', t]} d_{g(T+s)}(ψ_k c(q, s),
ψ_k c(q, t)) → 0`, and (b) local distance distortion under a curvature-radius floor along a
static worldline over `[t', t]`.

*Refute verdict (adversarial).* Not vacuous (static flat rows with `ψ_k` the identity
coordinates). The interior binder `Icc t' t ⊆ interior c.times` excludes a closed end of the chart
times, where `time_vector` gives no two-sided control. The `ℛ*` binder on the segment is what
`radius_lower`, `time_vector` and `joint_metric` need (they hold on compacta of `ℛ*` only); it is
implied by `ℛ ⊆ ℛ*` at window times, so it is not an extra assumption of the consumer. Junk
values: `D.map k` is total, but `K ⊆ U_k` eventually (`exhausts`), so only genuine images are
read. Direction: only `t' ≤ t` (backward in time) is claimed, and the distortion estimate is
symmetric, so no forward survival of `x_n` is used. The rows are closed Ricci flows on the whole
slab, so the static worldline of `x_n` exists at every time in `[t', t]`. -/
def LimitRowImageWorldlineCloseStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
        (c : R.flow.RegularChart) (q : c.Carrier) (t t' : ℝ) (ht : t ∈ c.times)
        (ht' : t' ∈ c.times), t' ≤ t → Icc t' t ⊆ interior c.times →
        (∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t' t →
          c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
        ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ n, (Z (φ (κ n))).M,
        (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
          riemannianEDistOf ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + t))
            (D.map (κ n) (c.toSpaceTime (q, ⟨t, ht⟩))) (x n) < ENNReal.ofReal r) →
        ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
          riemannianEDistOf ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + t'))
            (D.map (κ n) (c.toSpaceTime (q, ⟨t', ht'⟩))) (x n) < ENNReal.ofReal r

/-! ## The converse of Theorem 9.31(c), proved -/

/-- **Row points converging within `C` to a point of `ℛ*` are close to its images** (Theorem
9.31(c), "only if"; proved). For glued maps `D` along the whole sequence tied to `C`, row points
`x_n` of `Z (φ (κ n))` converging within `C` at the time `t(p)` to `p ∈ ℛ*` are eventually
arbitrarily close to `ψ_{κ n} p` in `g(T + t(p))`: the floors of `limitRowConvergentPointFloor`
at `x_n` and `limitRowFloorPointsClose'` against the images, which converge to `p` by the point
clause. -/
theorem limitRowConvergeImageClose [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (D : LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id) {p : R.flow.SpaceTime}
    (hp : p ∈ limitRowStar Z φ R C M a hI hIn hcompat) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {x : ∀ n, (Z (φ (κ n))).M}
    (hx : LimitRowAlongPointsConverge C κ (fun _ => (p.time : ℝ)) x p) :
    ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      riemannianEDistOf ((Z (φ (κ n))).S.base.metric ((Z (φ (κ n))).T + p.time))
        (D.map (κ n) p) (x n) < ENNReal.ofReal r := by
  have hpw : (p.time : ℝ) ∈ Ioo a 0 := hp.1
  have hb : 0 < -(p.time : ℝ) := by linarith [hpw.2]
  have hx₁ : LimitRowPointsConvergeWithin C κ (fun _ => -(-(p.time : ℝ))) x p := by
    simp only [neg_neg]
    exact hx
  obtain ⟨ρ, hρ, hfl⟩ := limitRowConvergentPointFloor (E := E) Y Z htol φ R C hZ
    (-(p.time : ℝ)) hb κ hκ x p (D.star_subset_regular hp) (neg_neg _).symm hx₁
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfl
  have hσ : StrictMono (fun k : ℕ => k + N₀) := fun _ _ h => Nat.add_lt_add_right h N₀
  have hD : LimitRowAlongPointsConverge C κ (fun n => lrwspTime Z φ p.time (κ n))
      (fun n => D.map (κ n) p) p :=
    (D.point_tendsto p hp (lrwspTime Z φ p.time) (tendsto_lrwspTime Z φ hlt hpw.1 hpw.2)
      fun k => Ioo_subset_Ico_self (lrwspTime_mem Z φ _ k)).comp' hκ
  have hx₂ : LimitRowAlongPointsConverge C (fun k => κ (k + N₀)) (fun _ => -(-(p.time : ℝ)))
      (fun k => x (k + N₀)) p := by
    simp only [neg_neg]
    exact hx.comp' hσ
  have hs : ∀ᶠ k in atTop, lrwspTime Z φ p.time (κ k) = -(-(p.time : ℝ)) := by
    rw [neg_neg]
    exact hκ.tendsto_atTop.eventually (eventually_lrwspTime_eq Z φ hlt hpw)
  have hclose := limitRowFloorPointsClose' (E := E) Y Z htol φ R C hZ (-(p.time : ℝ)) hb ρ hρ
    κ hκ (fun k => k + N₀) hσ (fun n => lrwspTime Z φ p.time (κ n)) (fun n => D.map (κ n) p)
    (fun k => x (k + N₀)) p hs (fun k => hN₀ _ (Nat.le_add_left _ _)) hD hx₂
  intro r hr
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hclose r hr)
  refine eventually_atTop.mpr ⟨K + N₀, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + N₀ := ⟨n - N₀, by omega⟩
  have h := hK m (by omega)
  rwa [sub_neg_eq_add] at h

/-! ## The assembly -/

/-- The translated row metric is the row metric at the untranslated time. -/
private theorem wlt_shiftMetric_eq {Y : ℝ} (Z : LimitRow.{u} E Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem wlt_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  rw [← wlt_shiftMetric_eq]
  rfl

/-- **Worldline transport for limit rows** (child 8 of `CentredPastFlatLimitAdapterChildren`),
over the image-worldline closeness child. See the module docstring. -/
theorem limitRowWorldlineTransport_of_children
    (hW : LimitRowImageWorldlineCloseStatement.{u} E) :
    LimitRowWorldlineTransportStatement.{u} E := by
  intro _ Y Z htol φ R C hZ κ hκ x c q t t' ht ht' htt' hint hstart hconv
  have hneg : ∀ s ∈ Icc t' t, s < 0 := fun s hs => by
    have h1 := interior_mono (c.times_subset.trans R.subset) (hint hs)
    rw [interior_Iic] at h1
    exact h1
  have ht'0 : t' < 0 := hneg t' ⟨le_rfl, htt'⟩
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (t' - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨D⟩ := limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hZ (t' - 1) N hlt hS hI
    hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y Z htol φ R C hZ (t' - 1) N hlt hS hI hIn hcompat
        σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- `ℛ → ℛ*` along the worldline segment
  have hstar : ∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t' t →
      c.toSpaceTime (q, ⟨s, hs⟩) ∈ limitRowStar Z φ R C N (t' - 1) hI hIn hcompat :=
    fun s hs hsI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hZ hS hI hIn hcompat
        (c.isRegularPoint (q, ⟨s, hs⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint hsI))))
        (show s ∈ Ioo (t' - 1) 0 from ⟨by linarith [hsI.1], hneg s hsI⟩)
  -- the converse of Theorem 9.31(c) at `c(q, t)`, then the child down to `t'`
  have h1 := limitRowConvergeImageClose htol hZ hlt D (hstar t ht ⟨htt', le_rfl⟩) hκ hconv
  have h2 := hW Y Z htol φ R C hZ (t' - 1) N hlt hS hI hIn hcompat
    D.toLimitRowSpacetimeMapsAlong' c q t t' ht ht' htt' hint hstar κ hκ x h1
  -- the images of `c(q, t')` converge to it within `C` along `κ`
  let s' : ℕ → ℝ := fun k => max (Z (φ k)).shiftStart t'
  have hs'mem : ∀ k, s' k ∈ Ico (Z (φ k)).shiftStart 0 :=
    fun k => ⟨le_max_left _ _, max_lt (Z (φ k)).shiftStart_lt ht'0⟩
  have hs'lim : Tendsto s' atTop (𝓝 t') := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have h := hlt (k - N)
    rw [Nat.sub_add_cancel hk] at h
    exact (max_eq_right (by linarith)).symm
  have hsκ : ∀ n, s' (κ n) = t' := fun n => max_eq_right (hstart n)
  obtain ⟨ys, hys, hc⟩ := (D.point_tendsto (c.toSpaceTime (q, ⟨t', ht'⟩))
    (hstar t' ht' ⟨le_rfl, htt'⟩) s' hs'lim hs'mem).comp' hκ
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n =>
    ((hys n).1.trans (hsκ n)).trans_lt ht'0
  -- the row points `x n` at the same slab times
  let xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime :=
    fun n => (Z (φ (κ n))).slabPointAt (ys n).time (hyneg n) (x n)
  unfold CentredLimitPointsConverge
  refine ⟨xs, fun n => ⟨(hys n).1.trans (hsκ n), rfl⟩, ?_⟩
  let X : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ))
      (c.toSpaceTime (q, ⟨t', ht'⟩)) ys
  let yo : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.Slice (X o).time := fun o =>
    match o with
    | none => (c.toSpaceTime (q, ⟨t', ht'⟩)).point
    | some n => (xs n).point
  have hd : Tendsto (fun n => edist (yo (some n)) (X (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [h2 ε.toReal (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := wlt_slab_edist_eq (Z (φ (κ n))) (ys n).time t' ((hys n).1.trans (hsκ n))
      (ys n).point (xs n).point
    rw [(hys n).2] at he
    exact ((edist_comm _ _).trans he).trans_le (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have h := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(X o).time, yo o⟩ :
      (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ))
        (c.toSpaceTime (q, ⟨t', ht'⟩)) xs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 h

end RicciFlow.Bamler.Structure
