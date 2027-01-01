/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorPaperChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorRadiusFloorProof

/-! # Child (AP2) of the paper anchor, the slice limit, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, Claim
`Cl_x_pp_no_expansion`, lines 7240–7242 ("the points `(x'ᵢ, t*)` converge to a point
`x''∞ ∈ ℛ_{t*}` within `ℭ`"); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorems 9.31 and
9.58.

`weakBckwdsDevAnchorPaperSliceLimit` proves the frozen `WeakBckwdsDevAnchorPaperSliceLimitStatement`
(`WeakBckwdsDevAnchorPaperChildren.lean`) with no open child.

* **Radius floor at the slice (proved here, `weakBckwdsDevAnchorPaper_radius`).** The argument of
  `weakBckwdsDevAnchorRadiusFloor` at any time `u ∈ [Tᵢ - 2, Tᵢ)` of the kernel slab: with
  `|Rm| ≤ 1/(n² + 1)` on `B_{Tᵢ}(x, 10) × [Tᵢ - 100, Tᵢ]` the metric distortion over `[u, Tᵢ]` is
  at most `e² < 9`, so `r_Rm(x, u) ≥ 1`.
* **Regular-scale floors.** The slice density floor `K ≥ δ` and `Tᵢ - tᵢ ≥ 1` bound the kernel
  potential at `(x'ᵢ, tᵢ)` by `max (-log δ) 1`, so `LimitRow.RegularScaleFloor'` holds at the ages
  `Tᵢ - tᵢ` with `ρ = min 1 (1 / max (-log δ) 1)`.
* **Subconvergence (proved, `limitRowRegularScaleSubconverge'`).** Lane C's varying-age
  subconvergence holds for every limit age `a > 0`; here `a = L.age ∈ [1, 2]`. This is where the
  time window `[-1, 0)` of the capture pair `limitRowAlongCaptureSubconverge` /
  `limitRowAlongCaptureScalar` was never used: their proofs do not read `-1 ≤ b₁` or
  `-1 ≤ t(p)`.
* **Regular chart (proved here, `limitRowAlong_regularChart`).** The chart half of the proof of
  `limitRowAlongCaptureScalar_of_children`, which needs only `t(p) < 0` and the radius floor.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` input, and neither `ℛ = ℛ*` nor
`ℛ* ⊆ ℛ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The radius floor at the slice -/

/-- **The radius floor at a slab time `u ∈ [Tᵢ - 2, Tᵢ)`.** If `|Rm| ≤ 1/(n² + 1)` on
`B_{Tᵢ}(x, 10) × [Tᵢ - 100, Tᵢ]`, then `r_Rm(x, u) ≥ 1` for the limit row (the argument of
`weakBckwdsDevAnchorRadiusFloor`, with distortion factor `exp(n² η |u - Tᵢ|) ≤ e² < 9`). -/
theorem weakBckwdsDevAnchorPaper_radius {n : ℕ} {Y : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {D ε : ℕ → ℝ} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) {x : (X i).data.M}
    (hc : WeakBckwdsDevCurvSmall (X i) x (1 / ((Module.finrank ℝ E : ℝ) ^ 2 + 1))) {u : ℝ}
    (hu₁ : (X i).time - 2 ≤ u) (hu₂ : u < (X i).time) (hu₃ : (X i).time - D i ≤ u) :
    ENNReal.ofReal 1 ≤ curvatureRadius (h.limitRow hD i).S x u := by
  obtain ⟨s₀, rfl⟩ : ∃ s₀ : ℝ, u = (X i).time + s₀ := ⟨u - (X i).time, by ring⟩
  have hs₀a : -2 ≤ s₀ := by linarith
  have hs₀b : s₀ < 0 := by linarith
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set η : ℝ := 1 / (N + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  have hNη : N * η ≤ 1 := by
    rw [hη, mul_one_div, div_le_one (by positivity)]
    linarith
  set Zr := h.limitRow hD i with hZr
  have hks := h.kernel_start i
  have hT : Zr.T ∈ Zr.D.carrier :=
    show (X i).time ∈ Icc (X i).kernelStart (X i).time from ⟨by linarith [hD i], le_rfl⟩
  have hs : Zr.T + s₀ ∈ Zr.D.carrier :=
    show (X i).time + s₀ ∈ Icc (X i).kernelStart (X i).time from
      ⟨by linarith, by linarith⟩
  have hcar : Icc (Zr.T + s₀) Zr.T ⊆ Zr.D.carrier := Zr.interval.out hs hT
  have hregular : Ioo (Zr.T + s₀) Zr.T ⊆ Zr.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans Zr.regular
  have habs : |Zr.T - (Zr.T + s₀)| = -s₀ := by
    rw [show Zr.T - (Zr.T + s₀) = -s₀ by ring, abs_of_pos (by linarith)]
  set L : ℝ := Real.exp (N * η * (-s₀)) with hL
  have hL0 : 0 < L := Real.exp_pos _
  have hL9 : L < 9 := by
    have hle : N * η * (-s₀) ≤ 2 := by
      have h2 : N * η * (-s₀) ≤ 1 * 2 :=
        mul_le_mul hNη (by linarith) (by linarith) (by norm_num)
      linarith
    have he1 := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    calc L ≤ Real.exp 2 := Real.exp_le_exp.2 hle
      _ < 9 := by rw [he2]; nlinarith
  -- the metric comparison on `B̄_{T}(x, 9)`
  have hdist9 : ∀ z ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) x 9,
      weakBckwdsDevDist (X i) (X i).time x z < 10 := by
    intro z hz
    have hz' : riemannianEDistOf (Zr.S.base.metric Zr.T) x z ≤ ENNReal.ofReal 9 := hz
    have := ENNReal.toReal_le_of_le_ofReal (by norm_num) hz'
    change (riemannianEDistOf (Zr.S.base.metric Zr.T) x z).toReal < 10
    linarith
  have hmetric : ∀ z ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) x 9,
      ∀ v : TangentSpace 𝓘(ℝ, E) z,
        (Zr.S.base.metric Zr.T).inner z v v ≤
          L ^ 2 * (Zr.S.base.metric (Zr.T + s₀)).inner z v v := by
    intro z hz v
    have hb : ∀ r ∈ Icc (Zr.T + s₀) Zr.T,
        normSq0S (Zr.S.base.metric r) z 4 (Zr.S.base.rm04 r z) ≤ η ^ 2 := by
      intro r hr
      have hq := hc r ⟨by linarith [hr.1], hr.2⟩ z (hdist9 z hz)
      have hsq := Real.sq_sqrt (normSq0S_nonneg (Zr.S.base.metric r) z 4 (Zr.S.base.rm04 r z))
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
      change Real.sqrt (normSq0S (Zr.S.base.metric r) z 4 (Zr.S.base.rm04 r z)) ^ 2 ≤ η ^ 2
        at hpow
      linarith
    have hm := (metric_inner_exp_bounds_of_curvature_bound Zr.S Zr.isSolutionOn hcar hregular z
      hb ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ v).2
    rw [Real.sqrt_sq hη0.le, habs] at hm
    have he : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * η * -s₀) = L ^ 2 := by
      rw [hL, ← Real.exp_nat_mul]
      congr 1
      rw [hN]
      push_cast
      ring
    rwa [he] at hm
  have hballs := weakBckwdsDevAnchorRadiusFloor_ballCapture (Zr.S.base.metric Zr.T)
    (Zr.S.base.metric (Zr.T + s₀)) x (r := 1) (by norm_num : (0 : ℝ) < 9) hL0
    ((lt_div_iff₀ hL0).mpr (by linarith))
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
      (Zr.S.base.metric Zr.T) x 9).isCompact hmetric
  -- `1` is an admissible curvature radius at `(x, T + s₀)`
  have hrad : IsCurvatureRadius Zr.S x (Zr.T + s₀) 1 := by
    refine ⟨one_pos, fun s hsD hst z hz => ?_⟩
    have hsD' : s ∈ Icc (X i).kernelStart (X i).time := hsD
    have hst' := (abs_le.1 hst).1
    have hzT := hballs (show z ∈ riemannianClosedBallOf (Zr.S.base.metric (Zr.T + s₀)) x 1
      from hz.le)
    have hq := hc s ⟨by
      have : (X i).time + s₀ - 1 ≤ s := by
        change (Zr.T + s₀) - 1 ≤ s
        norm_num at hst'
        linarith
      linarith, hsD'.2⟩ z (hdist9 z hzT)
    refine hq.trans (hη1.trans ?_)
    norm_num
  exact hrad.le_radius

/-! ## The regular chart through a within-`C` limit -/

/-- **A within-`C` limit of row points with a radius floor at a negative time is `c(z, t(p))` for
a regular chart `c` of the limit.** The chart half of `limitRowAlongCaptureScalar_of_children`
(`LimitRowAlongCaptureScalarPiece.lean`): window transfer (`limitRowAlongWindowFamily`), the
bounds of Definition 9.30 (`limitRowWindowChartRealization`), `p ∈ ℛ*` of the window
(`isSmoothAt_of_eventually_chart_bounds`) and an atlas member at `p`
(`uniformChartAt_of_export`), lifted to `R`. Only `t(p) < 0` is used. -/
theorem limitRowAlong_regularChart [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R C) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) (τ : ℕ → ℝ) (x : ∀ j, (Z (φ (κ j))).M)
    (hrad : ∀ j, ENNReal.ofReal r₀ ≤
      curvatureRadius (Z (φ (κ j))).S (x j) ((Z (φ (κ j))).T + τ j))
    (p : R.flow.SpaceTime) (hp0 : (p.time : ℝ) < 0)
    (hconv : LimitRowAlongPointsConverge C κ τ x p) :
    ∃ (c : R.flow.RegularChart) (hs : (p.time : ℝ) ∈ c.times) (z : c.Carrier),
      c.toSpaceTime (z, ⟨p.time, hs⟩) = p := by
  obtain ⟨M', -, hS', X, hX0, hXc, hXk⟩ :=
    limitRowAlongWindowFamily Y Z hlim φ R C hZ κ hκ τ x p hp0 hconv
  have hR : R.times = Iic 0 := hZ.2.1
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  have hfloor : ∀ k, ENNReal.ofReal r₀ ≤ curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time) := fun k => by
    have h := hrad (k + M')
    rw [← (hXk k).1, ← (hXk k).2] at h
    exact h
  have hpos : 0 < liminf (fun k => curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time)) atTop :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr₀)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealization Y Z hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence Z φ R C κ) hZ' ((p.time : ℝ) - 1) M' hS' X hXc hpos
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(X o).time, (X o).time.2⟩
  have hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M' ((p.time : ℝ) - 1))
      (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) hS'.ordConnected_times hIn
      hS'.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds X hXc (limitRowWindow_htop (X none)) hr hα hc
  obtain ⟨Wn, hWn, hcharts⟩ := uniformChartAt_of_export
    (P := limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1))
    (C := limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M'
      ((p.time : ℝ) - 1))
    (J := ∅ ∩ Ioo ((p.time : ℝ) - 1) 0) _ _ _ (lemma923_chart_uniform_bounded hS' _ _ _)
    (X none) hsm (limitRowWindow_htop (X none))
  obtain ⟨ns, -, K, hcover, -⟩ := hcharts id strictMono_id
  obtain ⟨⟨zc, s⟩, hzs⟩ := hcover (mem_of_mem_nhds hWn)
  let c : R.flow.RegularChart := K.lim.liftTimeRestrictionOfLeftAccumulation
    (hJI := inter_subset_right) (thm1560_window_isOpen ((p.time : ℝ) - 1))
    (selbr_window_leftAcc hR)
  have hst : (s : ℝ) = (p.time : ℝ) := by
    have h1 := congrArg (fun w : (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1)
      none).flow.SpaceTime => (w.time : ℝ)) hzs
    have h2 := congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) hX0
    exact h1.trans h2
  have hsc : (p.time : ℝ) ∈ c.times := hst ▸ s.2
  have hs_eq : (⟨(p.time : ℝ), hsc⟩ : K.lim.times) = s := Subtype.ext hst.symm
  refine ⟨c, hsc, zc, ?_⟩
  change (R.flow.restrictSpaceTimeEquiv inter_subset_right
    (K.lim.toSpaceTime (zc, (⟨(p.time : ℝ), hsc⟩ : K.lim.times)))).val = p
  rw [hs_eq, hzs]
  exact hX0

/-! ## The slice limit -/

/-- The kernel potential bound from a density floor at age `a ≥ 1`. -/
theorem weakBckwdsDevAnchorPaper_potential {k δ K₀ a : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ)
    (hK : δ ≤ K₀) (ha : 1 ≤ a) :
    -Real.log K₀ - k / 2 * Real.log (4 * Real.pi * a) ≤ max (-Real.log δ) 1 := by
  have h1 := Real.log_le_log hδ hK
  have h2 : 0 ≤ Real.log (4 * Real.pi * a) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have h3 : 0 ≤ k / 2 * Real.log (4 * Real.pi * a) := mul_nonneg (by positivity) h2
  linarith [le_max_left (-Real.log δ) 1]

/-- **Child (AP2), proved.** -/
theorem weakBckwdsDevAnchorPaperSliceLimit :
    WeakBckwdsDevAnchorPaperSliceLimitStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' _ ξ hξ hcurv δ hδ hδev hD φ R C hlim
  have hσ : StrictMono fun j => L.subsequence (ξ j) := L.strictMono.comp hξ
  have h' := h.comp hσ.tendsto_atTop
  have hη : (0 : ℝ) < 1 / ((Module.finrank ℝ E : ℝ) ^ 2 + 1) := by positivity
  have hDt : Tendsto (fun j => D (L.subsequence (ξ j))) atTop atTop :=
    h.window_tendsto.comp hσ.tendsto_atTop
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((hcurv _ hη).and (hδev.and (hDt.eventually_gt_atTop 2)))
  have hφ : StrictMono φ := hlim.1
  have hge : ∀ k, j₀ ≤ φ (k + j₀) := fun k => le_trans (Nat.le_add_left _ _) (hφ.id_le _)
  have hκ₀ : StrictMono fun k : ℕ => k + j₀ := fun a b hab => Nat.add_lt_add_right hab j₀
  have hage : Tendsto (fun j => (X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)))
      atTop (𝓝 L.age) := L.age_converges.comp hξ.tendsto_atTop
  -- the regular-scale floors
  set ρ : ℝ := min 1 (1 / max (-Real.log δ) 1) with hρdef
  have hm : 0 < max (-Real.log δ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hρ : 0 < ρ := lt_min one_pos (one_div_pos.2 hm)
  have hLρ : max (-Real.log δ) 1 ≤ ρ⁻¹ := by
    have hρle : ρ ≤ (max (-Real.log δ) 1)⁻¹ := (min_le_right _ _).trans (one_div _).le
    exact (le_inv_comm₀ hm hρ).2 hρle
  have hrad1 : ∀ m, j₀ ≤ m → ∀ v : ℝ,
      (X (L.subsequence (ξ m))).time - 2 ≤ v → v < (X (L.subsequence (ξ m))).time →
      ENNReal.ofReal ρ ≤ curvatureRadius (weakBckwdsDevSlabRows h L hξ hD m).S
        (x' (L.subsequence (ξ m))) v := by
    intro m hm v hv₁ hv₂
    have hm' := hj₀ m hm
    exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      (weakBckwdsDevAnchorPaper_radius h' hD m hm'.1 hv₁ hv₂ (by linarith [hm'.2.2]))
  have hfloor : ∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + j₀))).RegularScaleFloor'
      ((X (L.subsequence (ξ (φ (k + j₀))))).time - t (L.subsequence (ξ (φ (k + j₀))))) ρ
      (x' (L.subsequence (ξ (φ (k + j₀))))) := by
    intro k
    have hti := ht (L.subsequence (ξ (φ (k + j₀))))
    refine ⟨hrad1 _ (hge k) ((X (L.subsequence (ξ (φ (k + j₀))))).time -
      ((X (L.subsequence (ξ (φ (k + j₀))))).time - t (L.subsequence (ξ (φ (k + j₀))))))
      (by linarith [hti.2]) (by linarith [hti.1]), ?_⟩
    refine le_trans ?_ hLρ
    unfold kernelPotential
    have hK : δ ≤ (X (L.subsequence (ξ (φ (k + j₀))))).kernel
        (X (L.subsequence (ξ (φ (k + j₀))))).data.basepoint
        (X (L.subsequence (ξ (φ (k + j₀))))).time (x' (L.subsequence (ξ (φ (k + j₀)))))
        ((X (L.subsequence (ξ (φ (k + j₀))))).time - ((X (L.subsequence (ξ (φ (k + j₀))))).time
          - t (L.subsequence (ξ (φ (k + j₀)))))) := by
      rw [sub_sub_cancel]
      exact (hj₀ _ (hge k)).2.1
    exact weakBckwdsDevAnchorPaper_potential (by positivity) hδ hK (by linarith [hti.1])
  have hs : Tendsto (fun k => (X (L.subsequence (ξ (φ (k + j₀))))).time -
      t (L.subsequence (ξ (φ (k + j₀))))) atTop (𝓝 L.age) :=
    hage.comp (hφ.comp hκ₀).tendsto_atTop
  obtain ⟨κ', hκ', p, xs, hxs, hpc⟩ :=
    limitRowRegularScaleSubconverge' Y (weakBckwdsDevSlabRows h L hξ hD)
      (h'.limitRow_tolerance_tendsto hD) φ R C hlim L.age L.age_pos ρ hρ (fun k => k + j₀) hκ₀
      _ hs _ hfloor
  -- the time of `p` is `-L.age`
  have hT := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpc).1
  have hT' : Tendsto (fun k => -((X (L.subsequence (ξ (φ (κ' k + j₀))))).time -
      t (L.subsequence (ξ (φ (κ' k + j₀)))))) atTop (𝓝 (p.time : ℝ)) :=
    hT.congr fun k => (hxs k).1
  have hpt : (p.time : ℝ) = -L.age :=
    tendsto_nhds_unique hT' (hs.comp hκ'.tendsto_atTop).neg
  -- the regular chart through `p`
  obtain ⟨c, hsc, z, hcz⟩ := limitRowAlong_regularChart (weakBckwdsDevSlabRows h L hξ hD)
    (h'.limitRow_tolerance_tendsto hD) φ R C hlim hρ (hκ₀.comp hκ')
    (fun k => -((X (L.subsequence (ξ (φ (κ' k + j₀))))).time -
      t (L.subsequence (ξ (φ (κ' k + j₀))))))
    (fun k => x' (L.subsequence (ξ (φ (κ' k + j₀)))))
    (fun k => by
      have hti := ht (L.subsequence (ξ (φ (κ' k + j₀))))
      exact hrad1 (φ (κ' k + j₀)) (hge _) ((X (L.subsequence (ξ (φ (κ' k + j₀))))).time +
        -((X (L.subsequence (ξ (φ (κ' k + j₀))))).time - t (L.subsequence (ξ (φ (κ' k + j₀))))))
        (by linarith [hti.2]) (by linarith [hti.1]))
    p (by rw [hpt]; linarith [L.age_pos]) ⟨xs, hxs, hpc⟩
  have hs' : -L.age ∈ c.times := hpt ▸ hsc
  have hpe : c.toSpaceTime (z, ⟨-L.age, hs'⟩) = p := by
    rw [← hcz]
    congr 2
    exact Subtype.ext hpt.symm
  refine ⟨(fun k => k + j₀) ∘ κ', hκ₀.comp hκ', c, z, hs', ?_⟩
  rw [hpe]
  exact ⟨xs, fun k => ⟨(hxs k).1.trans (neg_sub _ _), (hxs k).2⟩, hpc⟩

end RicciFlow.Bamler.Structure
