/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowCentreVaryingProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward
import RicciFlow.Bamler.Structure.WeakBckwdsDevRadialBandInvariantProof

/-! # Child b2-ii-a: time normalization of a family converging to a regular point

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (b), (c) (journal Theorem 9.21);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5826–5829.

`limitRowFamilyTimeNormalize` proves the frozen `LimitRowFamilyTimeNormalizeStatement`
(`WeakBckwdsDevRadialBandInvariantProof.lean`) with no children, and
`limitRowBandFamilySurvivor` closes `LimitRowBandFamilySurvivorStatement` through
`limitRowBandFamilySurvivor_of_timeNormalize`.

*Proof.* Let `t₀ = t(x) < 0`. On the window `(t₀ - 1, 0)` take glued maps `D` along the whole
sequence tied to `C` (`limitRowSpacetimeWholeSequence'`), a regular chart `c` with
`x = c(q, t₀)`, `t₀` interior to its times, and `δ > 0` with `[t₀ - δ, t₀ + δ]` interior to the
chart times and below `0`, so the worldline segment lies in `ℛ*`. Let `P = ψ_k c(q, t₀ + δ)`, a
static row point with a curvature-radius floor `ρ` on `[t₀ - δ, t₀ + δ]`
(`limitRowImageWorldlineFloor_of_static`), and `d_{T + s}(ψ_k c(q, s), P) → 0` uniformly
(`limitRowImageWorldlineStatic`). By the varying-time converse of Theorem 9.31(c)
(`limitRowCentreVaryingAlong`), `d_{T + s_m}(ψ x, p_m) → 0`. The static distortion of
`rowStaticDistortion` (forwards or backwards, `staticDistortion(Fwd)_of_curvatureRadius_floor`)
moves `d(P, ψ x)` from `t₀` to `s_m`, and then `d(P, p_m)` from `s_m` back to `t₀`, at the cost
of a fixed factor `e^{K · 2δ}`. Hence `d_{T + t₀}(ψ x, p_m) → 0`, and the perturbation lemma
`PointConvergesWithin.of_tendsto_edist` against `ψ x → x` at the constant time `t₀`
(`point_tendsto`) gives the convergence (as in `limitRowWorldlineForwardTransport`).

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder; neither `ℛ = ℛ*`,
worldline persistence, `WeakBckwdsDevSurvivalFloorExitStatement` nor an endpoint radius floor
is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slab `[T + a, T + b]` of a row whose translated slab starts before `a ≤ b < 0`. -/
private theorem rtn_slab {Y : ℝ} (X : LimitRow.{u} E Y) {a b : ℝ} (hX : X.shiftStart < a)
    (hb : b < 0) :
    Icc (X.T + a) (X.T + b) ⊆ X.D.carrier ∧ Ioo (X.T + a) (X.T + b) ⊆ X.D.regular := by
  rw [LimitRow.shiftStart_eq] at hX
  exact ⟨(Icc_subset_Icc (by linarith) (by linarith)).trans X.window,
    (Ioo_subset_Ioo (by linarith) (by linarith)).trans X.regularSlab⟩

/-- The distance of two points of a slab slice is the row distance at the untranslated time. -/
private theorem rtn_slab_edist_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : LimitRow.{u} E Y)
    (τ : Z.slabPair.times) (s : ℝ) (hs : (τ : ℝ) = s) (y z : Z.slabPair.flow.Slice τ) :
    edist y z = riemannianEDistOf (Z.S.base.metric (Z.T + s)) y.val z.val := by
  subst hs
  rw [← limitRow_shiftMetric_eq]
  rfl

/-- **Two-sided static distortion on a row slab.** Along a static row point `P` with
`r_Rm(P, T + s) ≥ ρ` for `s ∈ [α, β]`, `shiftStart < α`, `β < 0`, and `K = 4 n² ρ⁻²`: for
`a, b ∈ [α, β]` and `η ≤ (ρ / 4) e^{-K (β - α)}`, `d_{T + a}(P, y) < η` gives
`d_{T + b}(P, y) < e^{K (β - α)} η`. -/
theorem rowStaticDistortion {Y : ℝ} (X : LimitRow.{u} E Y) {ρ α β a b η : ℝ} (hρ : 0 < ρ)
    (hX : X.shiftStart < α) (hβ : β < 0) (ha : a ∈ Icc α β) (hb : b ∈ Icc α β) {P y : X.M}
    (hfl : ∀ s ∈ Icc α β, ENNReal.ofReal ρ ≤ curvatureRadius X.S P (X.T + s))
    (hη : η ≤ ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (β - α))))
    (hy : riemannianEDistOf (X.S.base.metric (X.T + a)) P y < ENNReal.ofReal η) :
    riemannianEDistOf (X.S.base.metric (X.T + b)) P y <
      ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * (β - α)) * η) := by
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  have hK : 0 ≤ Kc := by positivity
  have hηpos : 0 < η := ENNReal.ofReal_pos.1 (pos_of_gt hy)
  have hL0 : 0 < Real.exp (Kc * (β - α)) := Real.exp_pos _
  -- the floor along `P` at untranslated times
  have hfl' : ∀ {a' b' : ℝ}, a' ∈ Icc α β → b' ∈ Icc α β →
      ∀ s ∈ Icc (X.T + a') (X.T + b'), ENNReal.ofReal ρ ≤ curvatureRadius X.S P s := by
    intro a' b' ha' hb' s hs
    have h := hfl (s - X.T) ⟨by linarith [hs.1, ha'.1], by linarith [hs.2, hb'.2]⟩
    rwa [show X.T + (s - X.T) = s by ring] at h
  -- the smallness and the factor for a sub-interval of length `ℓ ≤ β - α`
  have hsmall : ∀ ℓ : ℝ, ℓ ≤ β - α →
      η ≤ ρ / 4 * Real.exp (-(4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * ℓ)) := fun ℓ hℓ =>
    hη.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left hℓ hK))) (by positivity))
  have hfac : ∀ ℓ : ℝ, ℓ ≤ β - α →
      ENNReal.ofReal (Real.exp (4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 * ℓ)) *
          riemannianEDistOf (X.S.base.metric (X.T + a)) P y <
        ENNReal.ofReal (Real.exp (Kc * (β - α)) * η) := fun ℓ hℓ => by
    rw [ENNReal.ofReal_mul hL0.le]
    calc _ ≤ ENNReal.ofReal (Real.exp (Kc * (β - α))) *
          riemannianEDistOf (X.S.base.metric (X.T + a)) P y := by
          gcongr
      _ < _ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hL0).ne' ENNReal.ofReal_ne_top hy
  rcases le_total a b with hab | hba
  · obtain ⟨hslab, hreg⟩ := rtn_slab X (hX.trans_le ha.1) (hb.2.trans_lt hβ)
    have hℓ : X.T + b - (X.T + a) = b - a := by ring
    have hy' := hy.trans_le (ENNReal.ofReal_le_ofReal (hsmall (X.T + b - (X.T + a))
      (by rw [hℓ]; linarith [ha.1, hb.2])))
    have hd := staticDistortionFwd_of_curvatureRadius_floor X.S X.isSolutionOn hρ
      (by linarith) hslab hreg P y (hfl' ha hb) hy'
    exact hd.trans_lt (hfac _ (by rw [hℓ]; linarith [ha.1, hb.2]))
  · obtain ⟨hslab, hreg⟩ := rtn_slab X (hX.trans_le hb.1) (ha.2.trans_lt hβ)
    have hℓ : X.T + a - (X.T + b) = a - b := by ring
    have hy' := hy.trans_le (ENNReal.ofReal_le_ofReal (hsmall (X.T + a - (X.T + b))
      (by rw [hℓ]; linarith [hb.1, ha.2])))
    have hd := staticDistortion_of_curvatureRadius_floor X.S X.isSolutionOn hρ
      (by linarith) hslab hreg P y (hfl' hb ha) hy'
    exact hd.trans_lt (hfac _ (by rw [hℓ]; linarith [hb.1, ha.2]))

/-- **Child b2-ii-a, with no children** (`LimitRowFamilyTimeNormalizeStatement`; see the module
docstring). -/
theorem limitRowFamilyTimeNormalize : LimitRowFamilyTimeNormalizeStatement.{u} E := by
  intro _ Y Z htol φ R C hZ x hx hx0 κ hκ s p hconv hstart
  set t₀ : ℝ := (x.time : ℝ) with ht₀
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ (t₀ - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨D⟩ := limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hZ (t₀ - 1) N hlt hS hI
    hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D, -, hpt⟩ := hglue Y Z htol φ R C hZ (t₀ - 1) N hlt hS hI hIn hcompat
        σ hσ
      exact ⟨ns, hns, ⟨⟨D, fun x hx s hs hsm =>
        hpt x (D.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- a regular chart at `x` and a worldline segment around `t₀`
  have hkey : R.times ∈ 𝓝 t₀ := by
    rw [hR]
    exact Iic_mem_nhds hx0
  obtain ⟨c, q, hs, hint, hcq⟩ := MetricFlow.exists_regularChart_interior hx hkey
  obtain ⟨δ₀, hδ₀, hδb⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hint)
  set δ : ℝ := min (δ₀ / 2) (min (1 / 2) (-t₀ / 2)) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min one_half_pos (by linarith))
  have hδ1 : δ ≤ δ₀ / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ -t₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set tp : ℝ := t₀ + δ with htp
  set tm : ℝ := t₀ - δ with htm
  have htp0 : tp < 0 := by linarith
  have hIcc : Icc tm tp ⊆ interior c.times := by
    intro σ hσ
    refine hδb ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hσ.1, hσ.2]
  have hneg : ∀ σ ∈ Icc tm tp, σ < 0 := fun σ hσ => hσ.2.trans_lt htp0
  have htpc : tp ∈ c.times := interior_subset (hIcc ⟨by linarith, le_rfl⟩)
  have htmc : tm ∈ c.times := interior_subset (hIcc ⟨le_rfl, by linarith⟩)
  have hstar : ∀ (σ : ℝ) (hσ : σ ∈ c.times), σ ∈ Icc tm tp →
      c.toSpaceTime (q, ⟨σ, hσ⟩) ∈ limitRowStar Z φ R C N (t₀ - 1) hI hIn hcompat :=
    fun σ hσ hσI =>
      mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hZ hS hI hIn hcompat
        (c.isRegularPoint (q, ⟨σ, hσ⟩)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hIcc hσI))))
        (show σ ∈ Ioo (t₀ - 1) 0 from ⟨by linarith [hσI.1], hneg σ hσI⟩)
  have hxstar : x ∈ limitRowStar Z φ R C N (t₀ - 1) hI hIn hcompat := by
    rw [← hcq]
    exact hstar t₀ hs ⟨by linarith, by linarith⟩
  -- the static point `P = ψ c(q, tp)`: its floor and the uniform closeness of the worldline
  obtain ⟨ρ, hρ, hfl⟩ := limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic Y Z
    htol φ R C hZ (t₀ - 1) N hlt hS hI hIn hcompat D.toLimitRowSpacetimeMapsAlong' c q tp tm
    htpc htmc (by linarith) hIcc hstar
  set Kc : ℝ := 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 with hKc
  set L : ℝ := Real.exp (Kc * (tp - tm)) with hL
  set R₀ : ℝ := ρ / 4 * Real.exp (-(Kc * (tp - tm))) with hR₀
  have hL1 : 1 ≤ L := Real.one_le_exp (mul_nonneg (by positivity) (by linarith))
  have hR₀0 : 0 < R₀ := by positivity
  -- closeness at the varying times, and the times
  have hcl := limitRowCentreVaryingAlong htol hZ hlt hS D hxstar hκ hconv
  have hsT : Tendsto s atTop (𝓝 t₀) := by
    obtain ⟨ps, hps, hpc⟩ := id hconv
    exact ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpc).1.congr
      fun m => (hps m).1
  -- closeness at the constant time `t₀`
  have hclose : ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop,
      riemannianEDistOf ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + t₀))
        (D.map (κ m) x) (p m) < ENNReal.ofReal r := by
    intro r hr
    set B : ℝ := (L + 1) ^ 2 with hBdef
    have hB : 0 < B := by positivity
    have hLB : L + 1 ≤ B := by nlinarith
    set ε : ℝ := min R₀ r / B with hεdef
    have hε : 0 < ε := div_pos (lt_min hR₀0 hr) hB
    have hεB : B * ε = min R₀ r := by
      rw [hεdef]
      field_simp
    have hεR : (L + 1) * ε ≤ R₀ := by
      have : (L + 1) * ε ≤ B * ε := mul_le_mul_of_nonneg_right hLB hε.le
      linarith [min_le_left R₀ r]
    have hεR' : ε ≤ R₀ := by nlinarith
    have hεr : ε + L * ((L + 1) * ε) ≤ r := by
      have : ε + L * ((L + 1) * ε) ≤ B * ε := by
        rw [hBdef]
        nlinarith
      linarith [min_le_right R₀ r]
    have hst := limitRowImageWorldlineStatic (E := E) Y Z htol φ R C hZ (t₀ - 1) N hlt hS hI
      hIn hcompat D.toLimitRowSpacetimeMapsAlong' c q tp tm htpc htmc (by linarith) hIcc hstar
      ε hε
    have hκt := hκ.tendsto_atTop
    have hmt₀ : t₀ ∈ Icc tm tp := ⟨by linarith, by linarith⟩
    filter_upwards [hκt.eventually (eventually_ge_atTop N), hκt.eventually hfl,
      hκt.eventually hst, hcl ε hε, hsT.eventually (Icc_mem_nhds (a := tm) (b := tp)
        (by linarith) (by linarith))] with m hmN hmfl hmst hmcl hms
    set X := Z (φ (κ m)) with hX
    have hXa : X.shiftStart < t₀ - 1 := by
      have h := hlt (κ m - N)
      rwa [Nat.sub_add_cancel hmN] at h
    have hXtm : X.shiftStart < tm := by linarith
    set P := D.map (κ m) (c.toSpaceTime (q, ⟨tp, htpc⟩)) with hP
    have hψx : D.map (κ m) x = D.map (κ m) (c.toSpaceTime (q, ⟨t₀, hs⟩)) := by rw [hcq]
    have h0 : riemannianEDistOf (X.S.base.metric (X.T + t₀)) P (D.map (κ m) x) <
        ENNReal.ofReal ε := by
      rw [riemannianEDistOf_comm, hψx]
      exact hmst t₀ hs hmt₀
    have h1 := rowStaticDistortion X hρ hXtm htp0 hmt₀ hms hmfl hεR' h0
    have h2 : riemannianEDistOf (X.S.base.metric (X.T + s m)) P (p m) <
        ENNReal.ofReal ((L + 1) * ε) := by
      calc _ ≤ riemannianEDistOf (X.S.base.metric (X.T + s m)) P (D.map (κ m) x) +
            riemannianEDistOf (X.S.base.metric (X.T + s m)) (D.map (κ m) x) (p m) :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (L * ε) + ENNReal.ofReal ε := ENNReal.add_lt_add h1 hmcl
        _ = ENNReal.ofReal ((L + 1) * ε) := by
            rw [← ENNReal.ofReal_add (by positivity) hε.le]
            congr 1
            ring
    have h3 := rowStaticDistortion X hρ hXtm htp0 hms hmt₀ hmfl hεR h2
    calc _ ≤ riemannianEDistOf (X.S.base.metric (X.T + t₀)) (D.map (κ m) x) P +
          riemannianEDistOf (X.S.base.metric (X.T + t₀)) P (p m) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal ε + ENNReal.ofReal (L * ((L + 1) * ε)) := by
          refine ENNReal.add_lt_add ?_ h3
          rw [riemannianEDistOf_comm]
          exact h0
      _ ≤ ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_add hε.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal hεr
  -- the images of `x` converge to it within `C` along `κ` at the time `t₀`
  let s' : ℕ → ℝ := fun k => max (Z (φ k)).shiftStart t₀
  have hs'mem : ∀ k, s' k ∈ Ico (Z (φ k)).shiftStart 0 :=
    fun k => ⟨le_max_left _ _, max_lt (Z (φ k)).shiftStart_lt hx0⟩
  have hs'lim : Tendsto s' atTop (𝓝 t₀) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have h := hlt (k - N)
    rw [Nat.sub_add_cancel hk] at h
    exact (max_eq_right (by linarith)).symm
  have hsκ : ∀ n, s' (κ n) = t₀ := fun n => max_eq_right (hstart n)
  obtain ⟨ys, hys, hc⟩ := (D.point_tendsto x hxstar s' hs'lim hs'mem).comp' hκ
  have hyneg : ∀ n, ((ys n).time : ℝ) < 0 := fun n =>
    ((hys n).1.trans (hsκ n)).trans_lt hx0
  -- the row points `p n` at the same slab times
  let xs : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime :=
    fun n => (Z (φ (κ n))).slabPointAt (ys n).time (hyneg n) (p n)
  unfold LimitRowPointsConvergeWithin
  refine ⟨xs, fun n => ⟨(hys n).1.trans (hsκ n), rfl⟩, ?_⟩
  let Xe : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ)) x ys
  let yo : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.Slice (Xe o).time := fun o =>
    match o with
    | none => x.point
    | some n => (xs n).point
  have hd : Tendsto (fun n => edist (yo (some n)) (Xe (some n)).point) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact Eventually.of_forall fun _ => le_top
    filter_upwards [hclose ε.toReal (ENNReal.toReal_pos hε.ne' hεt)] with n hn
    have he := rtn_slab_edist_eq (Z (φ (κ n))) (ys n).time t₀ ((hys n).1.trans (hsκ n))
      (ys n).point (xs n).point
    rw [(hys n).2] at he
    exact ((edist_comm _ _).trans he).trans_le (hn.trans_eq (ENNReal.ofReal_toReal hεt)).le
  have h := hc.of_tendsto_edist (x' := yo) rfl hd
  have hY : (fun o : Option ℕ => (⟨(Xe o).time, yo o⟩ :
      (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime)) =
      MetricFlow.SmoothConvergence.extend (P := fun o => limitRowFamily Z φ R (o.map κ)) x xs := by
    funext o
    cases o <;> rfl
  exact (pointConvergesWithin_congr hY ∅).1 h

/-- **Child (ii) of b2, closed**: `LimitRowBandFamilySurvivorStatement` through
`limitRowBandFamilySurvivor_of_timeNormalize` and `limitRowFamilyTimeNormalize`. -/
theorem limitRowBandFamilySurvivor : LimitRowBandFamilySurvivorStatement.{u} E :=
  limitRowBandFamilySurvivor_of_timeNormalize limitRowFamilyTimeNormalize

end RicciFlow.Bamler.Structure
