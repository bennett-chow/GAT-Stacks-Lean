/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastSliceActionChartCurveGenProof
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceWorldlineProof
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceCoreProof
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationLeavesGenProof

/-! # (S3′-c-Gen): the slice action maps regular charts onto regular charts, over (c-iii-a-Gen)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The frozen (S3′-c-Gen) `PastSliceActionChartStatementGen'` (`PastSplittingActionGenSplit.lean`,
job J106) is closed by `pastSliceActionChartGen'_of_sliceIsometry` over the single child
(c-iii-a-Gen) `PastSliceActionSliceIsometryStatementGen'`, the port (`Fin 2 ↦ Fin k`) of the
`n = 4` child `PastSliceActionSliceIsometryStatement`
(`CentredLimitSpacetimeSplittingPastSliceChartProof.lean:54`).

This file ports (`Fin 2 ↦ Fin k`) the `n = 4` route of (S3′-c):

* (c-i-Gen) `pastSliceActionWorldlineGen`, PROVED (port of `pastSliceActionWorldline`,
  `CentredLimitSpacetimeSplittingPastSliceWorldlineProof.lean:239`; the time independence of the
  chart slice field is `pastChartTimeConstGen'` with the proved `ricciFlowParallelGradientConst`);
* (c-ii-Gen) `pastSliceActionSliceOpenGen`, PROVED from the proved (S3′-b-Gen)
  `pastSliceActionContinuityGen'` (J182);
* (c-iii-Gen) `pastSliceActionFlowBoxIsometryGen_of_sliceIsometry`, over (S3′-b-Gen) (proved) and
  (c-iii-a-Gen);
* the closer `pastSliceActionChartGen'_of_children` (port of `pastSliceActionChart'_of_children`).

At `n = 4`: `pastSliceActionChart'_of_sliceIsometry` closes the frozen
`PastSliceActionChartStatement'` over the `n = 4` child `PastSliceActionSliceIsometryStatement`
(with the proved `pastSliceActionWorldline` and `pastSliceActionContinuity'`), and
`pastSliceActionSliceIsometry_of_gen` derives that child from (c-iii-a-Gen) at `k = 2` (the
vocabularies agree definitionally).

(c-iii-a-Gen) is then proved (`pastSliceActionSliceIsometryGen'_of_children`, with its two
children `parallelGradientRadialIsometricActionGen` and `pastSliceGradientCompleteGen`, ports of
`parallelGradientTranslationGen` and `pastSliceGradientComplete`).

## Main results

* `pastSliceActionChartGen'`: (S3′-c-Gen) `PastSliceActionChartStatementGen'`, PROVED.
* `pastSliceActionChart'`: (S3′-c) at `n = 4` `PastSliceActionChartStatement'`, PROVED.
* `pastSliceActionSliceIsometryGen'`, `pastSliceActionSliceIsometry`: (c-iii-a), Gen and `n = 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun gradientFun_localPull)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child (c-iii-a-Gen): the slice action is locally `1`-Lipschitz for the slice metric** (port
of `PastSliceActionSliceIsometryStatement`, `Fin 2 ↦ Fin k`; Bamler III Theorem 15.50, line 5343;
line 7131). With the binders of (S3′-c-Gen), at a time `t < -1/2`, every point `p` of
`SliceManifold F t n` has a neighbourhood on which `d_{g_t}(Ψ_v x, Ψ_v y) ≤ d_{g_t}(x, y)`.

*Why true.* On `SliceManifold F t n` the functions `y∞ₐ ∘ val` are smooth with orthonormal
parallel gradients (`sliceSplitIdentities`, any `k`), complete by the lines of
`PastSliceLinesGen`; the commuting complete flows give an `ℝᵏ`-action `Φ` whose time-`v` maps are
isometries of `g_t` (the proof of `parallelGradientTranslationGen`: `radial_isometry`). The radial
curves `s ↦ Φ(x, s v)` are integral curves of `Σₐ vₐ ∇y∞ₐ`, so by the chart characterization
`integralCurve` of `PastSliceActionCoreGen` (pulled back along the isometric chart slice maps)
and the continuation argument of `pastSliceActionChartCurveGen'`, `Ψ_v = Φ(·, v)` on the slice
manifold: a global isometry, so `U = univ` works.
*Check.* `k = 0`: `v = 0` and `Ψ_0 = id` on `ℛ_{<-1/2}` (`zero`), so `z = x`, `w = y`.
`k = 1`: the time-`v` flow of the single parallel unit field `∇y∞`, a Killing field.
*`n = 4` counterpart.* `PastSliceActionSliceIsometryStatement`
(`CentredLimitSpacetimeSplittingPastSliceChartProof.lean:54`), OPEN; it follows from this child by
`pastSliceActionSliceIsometry_of_gen`. -/
def PastSliceActionSliceIsometryStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ∀ (t : ℝ) (n : ℕ), t < -1 / 2 → ∀ (v : EuclideanSpace ℝ (Fin k))
        (p : SliceManifold R.flow t n), ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
          ∀ z w : SliceManifold R.flow t n,
          ((z : R.flow.regularPart) : R.flow.SpaceTime) =
              pastSliceActionPointGen Ψ v ((x : R.flow.regularPart) : R.flow.SpaceTime) →
          ((w : R.flow.regularPart) : R.flow.SpaceTime) =
              pastSliceActionPointGen Ψ v ((y : R.flow.regularPart) : R.flow.SpaceTime) →
          riemannianEDistOf (SliceManifold.metric R.flow t n) z w ≤
            riemannianEDistOf (SliceManifold.metric R.flow t n) x y

/-- **(c-i-Gen): `Ψ_v` commutes with `∂_𝔱` on chart worldlines** (port of
`PastSliceActionWorldlineStatement`, `Fin 2 ↦ Fin k`). PROVED: `pastSliceActionWorldlineGen`. -/
def PastSliceActionWorldlineStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ φ ψ : R.flow.RegularChart,
          φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
        (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin k)) (b : c.Carrier) (τ₀ τ : ℝ)
        (h₀ : τ₀ ∈ c.openTimes) (h : τ ∈ c.openTimes), τ₀ < -1 / 2 → τ < -1 / 2 →
        ∀ x₀ : R.flow.regularPart,
          (x₀ : R.flow.SpaceTime) = pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨τ₀, h₀.1⟩)) →
          τ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x₀ ∧
            (((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x₀ τ :
              R.flow.regularPart) : R.flow.SpaceTime) =
              pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩))

/-- **(c-ii-Gen): the image of a chart slice under `Ψ_v` is open in the slice manifold** (port
of `PastSliceActionSliceOpenStatement`, `Fin 2 ↦ Fin k`). PROVED: `pastSliceActionSliceOpenGen`. -/
def PastSliceActionSliceOpenStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ∀ (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin k)) (τ₀ : ℝ)
        (h₀ : τ₀ ∈ c.openTimes), τ₀ < -1 / 2 →
        ∃ g : c.Carrier → SliceManifold R.flow τ₀ c.dim,
          (∀ b, ((g b : R.flow.regularPart) : R.flow.SpaceTime) =
            pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨τ₀, h₀.1⟩))) ∧ IsOpen (range g)

/-- **(c-iii-Gen): the transported carrier map is an isometry for the flow-box metric** (port of
`PastSliceActionFlowBoxIsometryStatement`, `Fin 2 ↦ Fin k`). Closed over (c-iii-a-Gen):
`pastSliceActionFlowBoxIsometryGen_of_sliceIsometry`. -/
def PastSliceActionFlowBoxIsometryStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ φ ψ : R.flow.RegularChart,
          φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
        (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin k)) (τ₀ : ℝ)
        (S : Opens (SliceManifold R.flow τ₀ c.dim)),
        (∀ y ∈ S, c.openTimes ∩ Iio (-1 / 2) ⊆
          (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes (y : R.flow.regularPart)) →
        ∀ f : c.Carrier → S, Function.Surjective f →
        (∀ (b : c.Carrier) (τ : ℝ) (h : τ ∈ c.openTimes), τ < -1 / 2 →
          (((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint
              ((f b : SliceManifold R.flow τ₀ c.dim) : R.flow.regularPart) τ :
              R.flow.regularPart) : R.flow.SpaceTime) =
            pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩))) →
        ∀ τ ∈ c.openTimes, τ < -1 / 2 → ∀ a b : c.Carrier,
          riemannianEDistOf (SliceManifold.flowBoxMetric hI hIn hcompat S τ) (f a) (f b) =
            riemannianEDistOf (c.metric τ) a b

/-! ## The slice action on slice manifolds (port of `…PastSliceChartProof.lean`) -/

section SliceActionGen

variable {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ} {yinf : Fin k → F.SpaceTime → ℝ}
  {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t}

/-- `Ψ_{-w} (Ψ_w x) = x`. -/
theorem PastSliceActionCoreGen.point_neg (hΨ : PastSliceActionCoreGen F yinf Ψ)
    {x : F.SpaceTime} (hx : x ∈ pastRegularPart F) (w : EuclideanSpace ℝ (Fin k)) :
    pastSliceActionPointGen Ψ (-w) (pastSliceActionPointGen Ψ w x) = x := by
  rw [← hΨ.point_add hx, neg_add_cancel, hΨ.point_zero hx]

/-- **The action near `s = 0` stays in one slice manifold**. -/
theorem exists_eventually_pastSliceActionPointGen_mem_range
    (hΨ : PastSliceActionCoreGen F yinf Ψ) {x : F.SpaceTime} (hx : x ∈ pastRegularPart F)
    {t : ℝ} (ht : (x.time : ℝ) = t) (w : EuclideanSpace ℝ (Fin k)) :
    ∃ m, ∀ᶠ s in 𝓝 (0 : ℝ), pastSliceActionPointGen Ψ (s • w) x ∈
      range (fun z : SliceManifold F t m => ((z : F.regularPart) : F.SpaceTime)) := by
  subst ht
  obtain ⟨m, z, hz⟩ := exists_sliceManifold_coe_eq_of_mem_regularPart hx.1 rfl
  obtain ⟨φ, ⟨hφt, hφn⟩, a, rfl⟩ := z.exists_eq_toSliceManifold
  obtain ⟨γ, -, -, hev⟩ := hΨ.integralCurve φ x.time hφt hx.2 a w
  have hz' : φ.toSpaceTime (a, ⟨x.time, hφt.1⟩) = x := hz
  refine ⟨m, hev.mono fun s hs => ⟨φ.toSliceManifold hφt hφn (γ s), ?_⟩⟩
  rw [hz'] at hs
  exact hs.symm

/-- **`Ψ_w` maps `SliceManifold F t n` into itself** at times `t < -1/2`. -/
theorem exists_sliceManifold_pastSliceActionPointGen (hΨ : PastSliceActionCoreGen F yinf Ψ)
    {t : ℝ} {n : ℕ} (htn : t < -1 / 2) (z : SliceManifold F t n)
    (w : EuclideanSpace ℝ (Fin k)) :
    ∃ z' : SliceManifold F t n, ((z' : F.regularPart) : F.SpaceTime) =
      pastSliceActionPointGen Ψ w ((z : F.regularPart) : F.SpaceTime) := by
  have hx : ((z : F.regularPart) : F.SpaceTime) ∈ pastRegularPart F :=
    ⟨(z : F.regularPart).2, by rw [z.time_val]; exact htn⟩
  let A : ℕ → Set ℝ := fun m => {s | pastSliceActionPointGen Ψ (s • w)
    ((z : F.regularPart) : F.SpaceTime) ∈
      range (fun z : SliceManifold F t m => ((z : F.regularPart) : F.SpaceTime))}
  have hloc : ∀ s₀ : ℝ, ∃ m, ∀ᶠ s in 𝓝 s₀, s ∈ A m := by
    intro s₀
    obtain ⟨m, hm⟩ := exists_eventually_pastSliceActionPointGen_mem_range hΨ
      (hΨ.mem_past hx (s₀ • w)) z.time_val w
    refine ⟨m, ?_⟩
    have hte : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 0) := by
      simpa using (continuous_sub_right s₀).tendsto s₀
    filter_upwards [hte.eventually hm] with s hs
    simp only [A, mem_ofPred_eq]
    rwa [show s • w = (s - s₀) • w + s₀ • w by rw [← add_smul, sub_add_cancel],
      hΨ.point_add hx]
  have hdisj : ∀ s m k, s ∈ A m → s ∈ A k → m = k := by
    rintro s m k ⟨z₁, h₁⟩ ⟨z₂, h₂⟩
    exact sliceManifold_dim_eq_of_coe_eq z₁ z₂ (h₁.trans h₂.symm)
  have hopen : IsOpen (A n) := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    obtain ⟨k, hk⟩ := hloc s₀
    obtain rfl := hdisj s₀ n k hs₀ hk.self_of_nhds
    exact hk
  have hclosed : IsClosed (A n) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro s₀ hs₀
    obtain ⟨k, hk⟩ := hloc s₀
    filter_upwards [hk] with s hs
    rw [mem_compl_iff]
    intro hsn
    obtain rfl := hdisj s k n hs hsn
    exact hs₀ hk.self_of_nhds
  have h0 : (0 : ℝ) ∈ A n := ⟨z, by rw [zero_smul, hΨ.point_zero hx]⟩
  have h1 : (1 : ℝ) ∈ A n := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩]
    exact mem_univ _
  obtain ⟨z', hz'⟩ := h1
  exact ⟨z', hz'.trans (by rw [one_smul])⟩

/-- **The slice action on a slice manifold**: `Ψ_w` as a map of `SliceManifold F t n`. -/
def pastSliceActionSliceMapGen (hΨ : PastSliceActionCoreGen F yinf Ψ) {t : ℝ} {n : ℕ}
    (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin k)) (z : SliceManifold F t n) :
    SliceManifold F t n :=
  (exists_sliceManifold_pastSliceActionPointGen hΨ htn z w).choose

/-- The point of space-time underlying `Ψ_w z`. -/
theorem coe_pastSliceActionSliceMapGen (hΨ : PastSliceActionCoreGen F yinf Ψ) {t : ℝ} {n : ℕ}
    (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin k)) (z : SliceManifold F t n) :
    ((pastSliceActionSliceMapGen hΨ htn w z : F.regularPart) : F.SpaceTime) =
      pastSliceActionPointGen Ψ w ((z : F.regularPart) : F.SpaceTime) :=
  (exists_sliceManifold_pastSliceActionPointGen hΨ htn z w).choose_spec

/-- `Ψ_{-w} ∘ Ψ_w = id` on the slice manifold. -/
theorem pastSliceActionSliceMapGen_neg (hΨ : PastSliceActionCoreGen F yinf Ψ) {t : ℝ} {n : ℕ}
    (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin k)) (z : SliceManifold F t n) :
    pastSliceActionSliceMapGen hΨ htn (-w) (pastSliceActionSliceMapGen hΨ htn w z) = z := by
  have hx : ((z : F.regularPart) : F.SpaceTime) ∈ pastRegularPart F :=
    ⟨(z : F.regularPart).2, by rw [z.time_val]; exact htn⟩
  refine SliceManifold.ext (Subtype.ext ?_)
  rw [coe_pastSliceActionSliceMapGen, coe_pastSliceActionSliceMapGen, hΨ.point_neg hx]

/-- Given the joint continuity of (S3′-b-Gen), `Ψ_w` is continuous on the slice manifold. -/
theorem continuous_pastSliceActionSliceMapGen (hΨ : PastSliceActionCoreGen F yinf Ψ)
    (hB : ContinuousOn (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F))
    {t : ℝ} {n : ℕ} (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin k)) :
    Continuous (pastSliceActionSliceMapGen (n := n) hΨ htn w) := by
  rw [isEmbedding_sliceManifold_coe_spaceTime.continuous_iff]
  have hc := hB.comp_continuous
    (continuous_const.prodMk isEmbedding_sliceManifold_coe_spaceTime.continuous)
    (fun z : SliceManifold F t n => ⟨mem_univ w,
      ⟨(z : F.regularPart).2, by rw [z.time_val]; exact htn⟩⟩)
  refine hc.congr fun z => ?_
  exact (coe_pastSliceActionSliceMapGen hΨ htn w z).symm

/-- **`Ψ_w` is a homeomorphism of the slice manifold**, with inverse `Ψ_{-w}`. -/
def pastSliceActionSliceHomeomorphGen (hΨ : PastSliceActionCoreGen F yinf Ψ)
    (hB : ContinuousOn (fun q : EuclideanSpace ℝ (Fin k) × F.SpaceTime =>
      pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart F))
    {t : ℝ} {n : ℕ} (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin k)) :
    SliceManifold F t n ≃ₜ SliceManifold F t n where
  toFun := pastSliceActionSliceMapGen hΨ htn w
  invFun := pastSliceActionSliceMapGen hΨ htn (-w)
  left_inv z := pastSliceActionSliceMapGen_neg hΨ htn w z
  right_inv z := by
    have h := pastSliceActionSliceMapGen_neg hΨ htn (-w) z
    rwa [neg_neg] at h
  continuous_toFun := continuous_pastSliceActionSliceMapGen hΨ hB htn w
  continuous_invFun := continuous_pastSliceActionSliceMapGen hΨ hB htn (-w)

end SliceActionGen

/-- **(c-ii-Gen), proved**: the image of a chart slice under `Ψ_v` is open in the slice manifold
(the homeomorphism `pastSliceActionSliceHomeomorphGen`, from the proved (S3′-b-Gen)). -/
theorem pastSliceActionSliceOpenGen : PastSliceActionSliceOpenStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines Ψ hΨ c v τ₀ h₀ hτ₀
  let T := pastSliceActionSliceHomeomorphGen (n := c.dim) hΨ
    (pastSliceActionContinuityGen' k R hconc htimes yinf hids hcont hlines Ψ hΨ) hτ₀ v
  refine ⟨T ∘ c.toSliceManifold h₀ rfl, fun b =>
    coe_pastSliceActionSliceMapGen hΨ hτ₀ v (c.toSliceManifold h₀ rfl b), ?_⟩
  rw [range_comp]
  exact T.isOpenMap _ (c.isOpen_range_toSliceManifold h₀ rfl)

/-- **`Ψ_v` is an isometry of the slice metric** `d_{g_t}` of `SliceManifold F t n`, from
(c-iii-a-Gen) for `Ψ_v` and `Ψ_{-v}`. -/
theorem riemannianEDistOf_pastSliceActionSliceMapGen
    (hiso : PastSliceActionSliceIsometryStatementGen'.{u}) {k : ℕ}
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0} (hconc : R.flow.IsHConcentrated H)
    (htimes : R.times = Iic 0) (yinf : Fin k → R.flow.SpaceTime → ℝ)
    (hids : PastChartIdentitiesGen' R.flow yinf)
    (hcont : ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow))
    (hlines : PastSliceLinesGen R.flow yinf)
    (Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t)
    (hΨ : PastSliceActionCoreGen R.flow yinf Ψ) {t : ℝ} {n : ℕ} (htn : t < -1 / 2)
    (v : EuclideanSpace ℝ (Fin k)) (x y : SliceManifold R.flow t n) :
    riemannianEDistOf (SliceManifold.metric R.flow t n) (pastSliceActionSliceMapGen hΨ htn v x)
        (pastSliceActionSliceMapGen hΨ htn v y) =
      riemannianEDistOf (SliceManifold.metric R.flow t n) x y := by
  have hle : ∀ (w : EuclideanSpace ℝ (Fin k)) (x y : SliceManifold R.flow t n),
      riemannianEDistOf (SliceManifold.metric R.flow t n)
          (pastSliceActionSliceMapGen hΨ htn w x) (pastSliceActionSliceMapGen hΨ htn w y) ≤
        riemannianEDistOf (SliceManifold.metric R.flow t n) x y := fun w =>
    riemannianEDistOf_map_le_of_locally_le _ _ fun p => by
      obtain ⟨U, hU, h⟩ :=
        hiso k R hconc htimes yinf hids hcont hlines Ψ hΨ t n htn w p
      exact ⟨U, hU, fun a ha b hb => h a ha b hb _ _
        (coe_pastSliceActionSliceMapGen hΨ htn w a) (coe_pastSliceActionSliceMapGen hΨ htn w b)⟩
  refine le_antisymm (hle v x y) ?_
  have h := hle (-v) (pastSliceActionSliceMapGen hΨ htn v x)
    (pastSliceActionSliceMapGen hΨ htn v y)
  rwa [pastSliceActionSliceMapGen_neg, pastSliceActionSliceMapGen_neg] at h

/-- **(c-iii-Gen) over (c-iii-a-Gen)** (port of `pastSliceActionFlowBoxIsometry_of_children`, with
the proved (S3′-b-Gen)). -/
theorem pastSliceActionFlowBoxIsometryGen_of_sliceIsometry
    (hiso : PastSliceActionSliceIsometryStatementGen'.{u}) :
    PastSliceActionFlowBoxIsometryStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines Ψ hΨ hI hIn hcompat c v τ₀ S hsurv f hfs hfw
    τ hτ hτ' a b
  have hr : ∀ y ∈ S, τ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : R.flow.regularPart) := fun y hy => hsurv y hy ⟨hτ, hτ'⟩
  let Φ := SliceManifold.flowBoxMap hI hIn hcompat S τ hr
  let T := pastSliceActionSliceHomeomorphGen (n := c.dim) hΨ
    (pastSliceActionContinuityGen' k R hconc htimes yinf hids hcont hlines Ψ hΨ) hτ' v
  let ι := c.toSliceManifold hτ (n := c.dim) rfl
  have hΦ : Topology.IsOpenEmbedding Φ :=
    SliceManifold.isOpenEmbedding_flowBoxMap hI hIn hcompat S τ hr
  have hι : Topology.IsOpenEmbedding ι := c.isOpenEmbedding_toSliceManifold hτ rfl
  have key : ∀ b, Φ (f b) = T (ι b) := fun b => SliceManifold.ext (Subtype.ext
    ((hfw b τ hτ hτ').trans (coe_pastSliceActionSliceMapGen hΨ hτ' v (ι b)).symm))
  have hTiso : ∀ x y, riemannianEDistOf (SliceManifold.metric R.flow τ c.dim) (T x) (T y) =
      riemannianEDistOf (SliceManifold.metric R.flow τ c.dim) x y :=
    riemannianEDistOf_pastSliceActionSliceMapGen hiso R hconc htimes yinf hids hcont hlines Ψ hΨ
      hτ' v
  have hinj : Function.Injective f := fun a b hab =>
    c.injective_toSliceManifold hτ rfl (T.injective ((key a).symm.trans
      ((congrArg Φ hab).trans (key b))))
  have hfc : Continuous f := by
    rw [hΦ.isEmbedding.continuous_iff]
    have hcomp : Φ ∘ f = T ∘ ι := funext key
    rw [hcomp]
    exact T.continuous.comp hι.continuous
  have hfo : IsOpenMap f := by
    intro U hU
    have himg : f '' U = Φ ⁻¹' (T '' (ι '' U)) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨ι p, ⟨p, hp, rfl⟩, (key p).symm⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, hx⟩
        obtain ⟨p', rfl⟩ := hfs x
        refine ⟨p', ?_, rfl⟩
        have hpp : ι p' = ι p := T.injective ((key p').symm.trans hx.symm)
        rw [hι.injective hpp]
        exact hp
    rw [himg]
    exact (T.isOpenMap _ (hι.isOpenMap U hU)).preimage hΦ.continuous
  have hloc : ∀ p : c.Carrier, ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf (SliceManifold.flowBoxMetric hI hIn hcompat S τ) (f a) (f b) =
        riemannianEDistOf (c.metric τ) a b := by
    intro p
    obtain ⟨U₁, hU₁, h₁⟩ := c.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq hτ rfl p
    obtain ⟨V, hV, h₂⟩ :=
      SliceManifold.exists_mem_nhds_riemannianEDistOf_flowBoxMetric_eq hI hIn hcompat S τ hr (f p)
    obtain ⟨W, hWsub, hWo, hpW⟩ :=
      mem_nhds_iff.1 (inter_mem hU₁ (hfc.continuousAt.preimage_mem_nhds hV))
    refine ⟨W, hWo.mem_nhds hpW, hWo, fun a ha b hb => ?_⟩
    rw [← h₂ _ (hWsub ha).2 _ (hWsub hb).2]
    change riemannianEDistOf _ (Φ (f a)) (Φ (f b)) = _
    rw [key, key, hTiso, h₁ a (hWsub ha).1 b (hWsub hb).1]
  refine le_antisymm (riemannianEDistOf_map_le_of_locally_le _ _ (fun p => ?_) a b) ?_
  · obtain ⟨U, hU, -, h⟩ := hloc p
    exact ⟨U, hU, fun a ha b hb => (h a ha b hb).le⟩
  · have : LocallyCompactSpace c.Carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡 c.dim)
    let g := Function.surjInv hfs
    have hgf : ∀ a, g (f a) = a := Function.leftInverse_surjInv ⟨hinj, hfs⟩
    have hle := riemannianEDistOf_map_le_of_locally_le
      (SliceManifold.flowBoxMetric hI hIn hcompat S τ) (c.metric τ) (f := g) (fun q => by
        obtain ⟨U, hU, hUo, h⟩ := hloc (g q)
        refine ⟨f '' U, (hfo U hUo).mem_nhds ⟨g q, mem_of_mem_nhds hU,
          Function.surjInv_eq hfs q⟩, ?_⟩
        rintro _ ⟨a', ha', rfl⟩ _ ⟨b', hb', rfl⟩
        rw [hgf, hgf, h a' ha' b' hb']) (f a) (f b)
    rwa [hgf, hgf] at hle

/-! ## (c-i-Gen): `Ψ_v` maps chart worldlines to worldlines (port of
`…PastSliceWorldlineProof.lean`) -/

section WorldlineGen

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {k : ℕ} {yinf : Fin k → R.flow.SpaceTime → ℝ}
  {Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t}

/-- `y∞ ∘ c_τ` is the same function of the carrier at all open chart times `< -1/2`. -/
theorem pastChartSliceFunctionGen_eq (htimes : R.times = Iic 0)
    (hids : PastChartIdentitiesGen' R.flow yinf) (c : R.flow.RegularChart) {τ τ' : ℝ}
    (hτ : τ ∈ c.openTimes) (hτ' : τ' ∈ c.openTimes) (hτl : τ < -1 / 2) (hτ'l : τ' < -1 / 2)
    (l : Fin k) :
    (fun q => yinf l (c.toSpaceTime (q, ⟨τ, hτ.1⟩))) =
      fun q => yinf l (c.toSpaceTime (q, ⟨τ', hτ'.1⟩)) :=
  funext fun q => pastChartTimeConstGen' k R htimes yinf hids c q ⟨τ, hτ.1⟩ ⟨τ', hτ'.1⟩ hτ hτ'
    hτl hτ'l l

/-- **The chart gradients of `y∞` are time independent** at open chart times `< -1/2` (port of
`pastChartGradientTimeIndependent'_of_child` over the proved `ricciFlowParallelGradientConst`). -/
theorem pastChartGradientTimeIndependentGen (htimes : R.times = Iic 0)
    (hids : PastChartIdentitiesGen' R.flow yinf) (c : R.flow.RegularChart) {τ τ' : ℝ}
    (hτ : τ ∈ c.openTimes) (hτ' : τ' ∈ c.openTimes) (hτl : τ < -1 / 2) (hτ'l : τ' < -1 / 2)
    (l : Fin k) (p : c.Carrier) :
    gradientFun (c.metric τ) (fun q => yinf l (c.toSpaceTime (q, ⟨τ, hτ.1⟩))) p =
      gradientFun (c.metric τ') (fun q => yinf l (c.toSpaceTime (q, ⟨τ', hτ'.1⟩))) p := by
  set J := c.openTimes ∩ Iio (-1 / 2)
  have hJo : IsOpen J := isOpen_openTimes_inter_Iio htimes c
  have hJ : J.OrdConnected := c.ordConnected_openTimes.inter ordConnected_Iio
  have hRF : RicciFlow.Geometry.IsRicciFlowOn c.metric J :=
    c.isRicciFlowOn.mono fun _ h => h.1.1
  set f := fun q => yinf l (c.toSpaceTime (q, ⟨τ, hτ.1⟩))
  have hf : ∀ σ (hσ : σ ∈ J), (fun q => yinf l (c.toSpaceTime (q, ⟨σ, hσ.1.1⟩))) = f :=
    fun σ hσ => pastChartSliceFunctionGen_eq htimes hids c hσ.1 hτ hσ.2 hτl l
  have hsm : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ f := hids.2.2 c τ hτ.1 hτl l
  have hhess : ∀ σ ∈ J, ∀ q, hessTensorAt (c.metric σ) f q = 0 := by
    intro σ hσ q
    rw [← hf σ hσ]
    exact (hids.1 c σ hσ.1.1 hσ.2).2 l q
  have h := ricciFlowParallelGradientConst c.dim c.Carrier c.metric J hJo hJ hRF f hsm hhess τ
    ⟨hτ, hτl⟩ τ' ⟨hτ', hτ'l⟩ p
  rw [hf τ' ⟨hτ', hτ'l⟩]
  exact h

/-- The slice field of a chart is the same at all open times `< -1/2`. -/
theorem pastSliceWorldlineGen_field_eq (htimes : R.times = Iic 0)
    (hids : PastChartIdentitiesGen' R.flow yinf) (c : R.flow.RegularChart) {σ σ' : ℝ}
    (hσ : σ ∈ c.openTimes) (hσ' : σ' ∈ c.openTimes) (hσl : σ < -1 / 2) (hσ'l : σ' < -1 / 2)
    (v : EuclideanSpace ℝ (Fin k)) :
    pastChartSliceFieldGen R.flow yinf c hσ.1 v =
      pastChartSliceFieldGen R.flow yinf c hσ'.1 v := by
  funext p
  simp only [pastChartSliceFieldGen]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pastChartGradientTimeIndependentGen htimes hids c hσ hσ' hσl hσ'l a p]

/-- **One chart flow at all open times**: in a chart `c` through `b`, one curve `γ` and one
`ε > 0` give `Ψ_{r v}(c(b, σ)) = c(γ r, σ)` for `|r| < ε` at every open time `σ < -1/2`. -/
theorem pastSliceWorldlineGen_flow (htimes : R.times = Iic 0)
    (hids : PastChartIdentitiesGen' R.flow yinf) (hΨ : PastSliceActionCoreGen R.flow yinf Ψ)
    (c : R.flow.RegularChart) (b : c.Carrier) {σ₁ : ℝ} (hσ₁ : σ₁ ∈ c.openTimes)
    (hσ₁l : σ₁ < -1 / 2) (v : EuclideanSpace ℝ (Fin k)) :
    ∃ (γ : ℝ → c.Carrier) (ε : ℝ), 0 < ε ∧ ∀ (σ : ℝ) (hσ : σ ∈ c.openTimes), σ < -1 / 2 →
      ∀ r ∈ Ioo (-ε) ε, pastSliceActionPointGen Ψ (r • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ r, ⟨σ, hσ.1⟩) := by
  obtain ⟨γ, hγ0, hγ, -⟩ := hΨ.integralCurve c σ₁ hσ₁ hσ₁l b v
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hγ
  have hγs : ∀ s₀ ∈ Ioo (-ε) ε,
      IsMIntegralCurveAt γ (pastChartSliceFieldGen R.flow yinf c hσ₁.1 v) s₀ := by
    intro s₀ hs₀
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with t ht
    exact hball (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
  refine ⟨γ, ε, hε, fun σ hσ hσl => ?_⟩
  have hx : c.toSpaceTime (b, ⟨σ, hσ.1⟩) ∈ pastRegularPart R.flow :=
    pastSliceWorldline_chart_mem c b hσ hσl
  have hK : ∀ s₀ ∈ Ioo (-ε) ε, ∀ᶠ s in 𝓝 s₀,
      pastSliceActionPointGen Ψ ((s - s₀) • v) (c.toSpaceTime (γ s₀, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s, ⟨σ, hσ.1⟩) := by
    intro s₀ hs₀
    obtain ⟨η, hη0, hη, hev⟩ := hΨ.integralCurve c σ hσ hσl (γ s₀) v
    rw [pastSliceWorldlineGen_field_eq htimes hids c hσ hσ₁ hσl hσ₁l v] at hη
    have hγ' : IsMIntegralCurveAt (γ ∘ (· + s₀))
        (pastChartSliceFieldGen R.flow yinf c hσ₁.1 v) 0 := by
      simpa using (hγs s₀ hs₀).comp_add s₀
    have hE := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (pastChartSliceFieldGen_contMDiffAt c hσ₁.1 v (fun a => hids.2.2 c σ₁ hσ₁.1 hσ₁l a)
        (η 0)) hη hγ' (by simp [hη0])
    have ht : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 0) := by
      simpa using (tendsto_id.sub_const s₀ : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀)
        (𝓝 (s₀ - s₀)))
    filter_upwards [ht.eventually (hev.and hE)] with s hs
    rw [hs.1, hs.2]
    simp
  have hopen : ∀ s₀ ∈ Ioo (-ε) ε,
      pastSliceActionPointGen Ψ (s₀ • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s₀, ⟨σ, hσ.1⟩) → ∀ᶠ s in 𝓝 s₀,
      pastSliceActionPointGen Ψ (s • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s, ⟨σ, hσ.1⟩) := by
    intro s₀ hs₀ h
    filter_upwards [hK s₀ hs₀] with s hs
    rw [← hs, ← h, ← hΨ.point_add hx, ← add_smul, sub_add_cancel]
  set U : Set ℝ := {r | ∀ᶠ s in 𝓝 r,
    pastSliceActionPointGen Ψ (s • v) (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
      c.toSpaceTime (γ s, ⟨σ, hσ.1⟩)} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun r hr => eventually_eventually_nhds.2 hr
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hU0 : (0 : ℝ) ∈ U := hopen 0 h0 (by rw [zero_smul, hγ0, hΨ.point_zero hx])
  have hcl : closure U ∩ Ioo (-ε) ε ⊆ U := by
    rintro s₀ ⟨hs₀c, hs₀⟩
    refine hopen s₀ hs₀ ?_
    obtain ⟨s, hsK, hsU⟩ := mem_closure_iff_nhds.1 hs₀c _ (hK s₀ hs₀)
    have hPs := (show s ∈ U from hsU).self_of_nhds
    have hK' : pastSliceActionPointGen Ψ ((s - s₀) • v) (c.toSpaceTime (γ s₀, ⟨σ, hσ.1⟩)) =
        c.toSpaceTime (γ s, ⟨σ, hσ.1⟩) := hsK
    rw [← hK'] at hPs
    have hsv : s₀ • v = -((s - s₀) • v) + s • v := by
      rw [sub_smul]
      abel
    rw [hsv, hΨ.point_add hx, hPs,
      hΨ.point_neg (pastSliceWorldline_chart_mem c (γ s₀) hσ hσl)]
  have hsub := isPreconnected_Ioo.subset_of_closure_inter_subset hUo ⟨0, h0, hU0⟩ hcl
  exact fun r hr => (hsub hr).self_of_nhds

/-- **`σ ↦ Ψ_w(c(b, σ))` is a chart worldline near `σ₁`** (port of
`PastSliceChartWorldlineNear`). -/
def PastSliceChartWorldlineNearGen {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {k : ℕ}
    (Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t)
    (c : R.flow.RegularChart) (b : c.Carrier) (σ₁ : ℝ) (w : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ (c' : R.flow.RegularChart) (b' : c'.Carrier), ∀ᶠ σ in 𝓝 σ₁,
    ∃ (hσ : σ ∈ c.openTimes) (hσ' : σ ∈ c'.openTimes), σ < -1 / 2 ∧
      pastSliceActionPointGen Ψ w (c.toSpaceTime (b, ⟨σ, hσ.1⟩)) =
        c'.toSpaceTime (b', ⟨σ, hσ'.1⟩)

/-- **The action along a chart worldline is a chart worldline**, near every open time
`σ₁ < -1/2`. -/
theorem pastSliceWorldlineGen_local (htimes : R.times = Iic 0)
    (hids : PastChartIdentitiesGen' R.flow yinf) (hΨ : PastSliceActionCoreGen R.flow yinf Ψ)
    (hcompat : ∀ φ ψ : R.flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (c : R.flow.RegularChart) (b : c.Carrier) {σ₁ : ℝ} (hσ₁ : σ₁ ∈ c.openTimes)
    (hσ₁l : σ₁ < -1 / 2) (w : EuclideanSpace ℝ (Fin k)) :
    PastSliceChartWorldlineNearGen Ψ c b σ₁ w := by
  have hx₁ := pastSliceWorldline_chart_mem c b hσ₁ hσ₁l
  have hopen : IsOpen {s : ℝ | PastSliceChartWorldlineNearGen Ψ c b σ₁ (s • w)} := by
    refine isOpen_iff_mem_nhds.2 fun s₀ ⟨c', b', hev⟩ => ?_
    obtain ⟨-, hσ₁', -, -⟩ := hev.self_of_nhds
    obtain ⟨γ, ε, hε, hγ⟩ := pastSliceWorldlineGen_flow htimes hids hΨ c' b' hσ₁' hσ₁l w
    filter_upwards [Ioo_mem_nhds (show s₀ - ε < s₀ by linarith)
      (show s₀ < s₀ + ε by linarith)] with s hs
    refine ⟨c', γ (s - s₀), hev.mono fun σ ⟨hσ, hσ', hσl, e⟩ => ⟨hσ, hσ', hσl, ?_⟩⟩
    have hsw : s • w = (s - s₀) • w + s₀ • w := by rw [← add_smul, sub_add_cancel]
    rw [hsw, hΨ.point_add (pastSliceWorldline_chart_mem c b hσ hσl), e]
    exact hγ σ hσ' hσl _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hclosed : closure {s : ℝ | PastSliceChartWorldlineNearGen Ψ c b σ₁ (s • w)} ⊆
      {s : ℝ | PastSliceChartWorldlineNearGen Ψ c b σ₁ (s • w)} := by
    intro s₀ hs₀
    have hy := hΨ.mem_past hx₁ (s₀ • w)
    obtain ⟨c'', hc''N, ⟨b'', t⟩, ht⟩ := mem_regularPart.1 hy.1
    have hyt : ((pastSliceActionPointGen Ψ (s₀ • w)
        (c.toSpaceTime (b, ⟨σ₁, hσ₁.1⟩))).time : ℝ) = σ₁ := by
      simp [pastSliceActionPointGen]
    have htt : (t : ℝ) = σ₁ := by
      have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) ht
      simp only [RegularChart.toSpaceTime_time] at h
      rw [h, hyt]
    have hσ₁'' : σ₁ ∈ c''.openTimes := ⟨by rw [← htt]; exact t.2, by rw [← hyt]; exact hc''N⟩
    obtain rfl : t = ⟨σ₁, hσ₁''.1⟩ := Subtype.ext htt
    obtain ⟨η, ε, hε, hη⟩ := pastSliceWorldlineGen_flow htimes hids hΨ c'' b'' hσ₁'' hσ₁l (-w)
    obtain ⟨s, ⟨c', b', hev⟩, hds⟩ := Metric.mem_closure_iff.1 hs₀ ε hε
    have hr : s₀ - s ∈ Ioo (-ε) ε := by
      rw [Real.dist_eq, abs_lt] at hds
      constructor <;> linarith [hds.1, hds.2]
    obtain ⟨hσ₁c, hσ₁', hσ₁l', e₁⟩ := hev.self_of_nhds
    have hmeet : c'.toSpaceTime (b', ⟨σ₁, hσ₁'.1⟩) =
        c''.toSpaceTime (η (s₀ - s), ⟨σ₁, hσ₁''.1⟩) := by
      rw [← e₁, ← hη σ₁ hσ₁'' hσ₁l _ hr, ht, ← hΨ.point_add hx₁]
      congr 1
      rw [smul_neg, sub_smul]
      abel
    obtain ⟨χ, U, Jx, -, hbU, hχ, hJx, -, -, -, -, hcomm⟩ :=
      hcompat c' c'' (b', ⟨σ₁, hσ₁'⟩) (η (s₀ - s), ⟨σ₁, hσ₁''⟩) (Subtype.ext hmeet)
    have hJn : Jx ∈ 𝓝 σ₁ := by
      have hJx' : Jx ∈ 𝓝[R.times] σ₁ := hJx
      rwa [htimes, nhdsWithin_eq_nhds.2 (Iic_mem_nhds (by linarith : σ₁ < 0))] at hJx'
    have hχ' : χ b' = η (s₀ - s) := hχ
    have hJ'' := isOpen_openTimes_inter_Iio htimes c''
    refine ⟨c'', b'', ?_⟩
    filter_upwards [hev, hJn, hJ''.mem_nhds ⟨hσ₁'', hσ₁l⟩] with σ ⟨hσ, hσ', hσl, e⟩ hσJ hσ''
    refine ⟨hσ, hσ''.1, hσl, ?_⟩
    have hc : c'.toSpaceTime (b', ⟨σ, hσ'.1⟩) =
        c''.toSpaceTime (η (s₀ - s), ⟨σ, hσ''.1.1⟩) := by
      have h := congrArg Subtype.val (hcomm b' hbU σ hσ' hσ''.1 hσJ)
      rw [hχ'] at h
      exact h
    have hsw : s₀ • w = (s₀ - s) • w + s • w := by rw [← add_smul, sub_add_cancel]
    have hneg := hΨ.point_neg
      (pastSliceWorldline_chart_mem c'' b'' hσ''.1 hσl) (-((s₀ - s) • w))
    rw [neg_neg] at hneg
    rw [hsw, hΨ.point_add (pastSliceWorldline_chart_mem c b hσ hσl), e,
      hc, ← hη σ hσ''.1 hσl _ hr, smul_neg]
    exact hneg
  have h0 : PastSliceChartWorldlineNearGen Ψ c b σ₁ ((0 : ℝ) • w) := by
    refine ⟨c, b, ?_⟩
    filter_upwards [(isOpen_openTimes_inter_Iio htimes c).mem_nhds ⟨hσ₁, hσ₁l⟩] with σ hσ
    refine ⟨hσ.1, hσ.1, hσ.2, ?_⟩
    rw [zero_smul, hΨ.point_zero (pastSliceWorldline_chart_mem c b hσ.1 hσ.2)]
  have huniv := isPreconnected_univ.subset_of_closure_inter_subset hopen ⟨0, mem_univ _, h0⟩
    (fun s hs => hclosed hs.1)
  simpa using huniv (mem_univ (1 : ℝ))

end WorldlineGen

/-- **(c-i-Gen), proved**: `Ψ_v` commutes with `∂_𝔱` on chart worldlines (port of
`pastSliceActionWorldline`). -/
theorem pastSliceActionWorldlineGen : PastSliceActionWorldlineStatementGen'.{u} := by
  intro k R H _ htimes yinf hids _ _ Ψ hΨ hI hIn hcompat c v b τ₀ τ h₀ h hτ₀ hτ x₀ hx₀
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  have hreg : ∀ σ (hσ : σ ∈ c.openTimes ∩ Iio (-1 / 2)),
      pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨σ, hσ.1.1⟩)) ∈ R.flow.regularPart :=
    fun σ hσ => hΨ.regular _ (pastSliceWorldline_chart_mem c b hσ.1 hσ.2) v
  classical
  let Γ : ℝ → R.flow.regularPart := fun σ =>
    if hσ : σ ∈ c.openTimes ∩ Iio (-1 / 2) then ⟨_, hreg σ hσ⟩ else x₀
  have hΓ : ∀ σ (hσ : σ ∈ c.openTimes ∩ Iio (-1 / 2)), (Γ σ : R.flow.SpaceTime) =
      pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨σ, hσ.1.1⟩)) := fun σ hσ => by
    simp only [Γ]
    split_ifs
    rfl
  have hseg : uIcc τ₀ τ ⊆ c.openTimes ∩ Iio (-1 / 2) :=
    (c.ordConnected_openTimes.inter ordConnected_Iio).uIcc_subset ⟨h₀, hτ₀⟩ ⟨h, hτ⟩
  have hx₀t : 𝓢.time x₀ = τ₀ := by
    change ((x₀ : R.flow.SpaceTime).time : ℝ) = τ₀
    rw [hx₀]
    simp [pastSliceActionPointGen]
  have hW : 𝓢.IsWorldlineOn Γ (uIcc τ₀ τ) := by
    intro s hs
    have hsJ := hseg hs
    obtain ⟨c', b', hev⟩ := pastSliceWorldlineGen_local htimes hids hΨ hcompat c b hsJ.1 hsJ.2 v
    refine ⟨c'.toRegularPartChart, ⟨c', rfl⟩, b', ?_⟩
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with σ ⟨hσ, hσ', hσl, e⟩
    refine ⟨hσ', Subtype.ext ?_⟩
    rw [hΓ σ ⟨hσ, hσl⟩]
    exact e
  have hS : 𝓢.SurvivesTo x₀ τ (Γ τ) := by
    refine ⟨Γ, ?_, ?_, rfl⟩
    · rw [hx₀t]
      exact hW
    · rw [hx₀t]
      exact Subtype.ext ((hΓ τ₀ ⟨h₀, hτ₀⟩).trans hx₀.symm)
  refine ⟨hS.mem_survivalTimes, ?_⟩
  rw [hS.survivalPoint_eq, hΓ τ ⟨h, hτ⟩]

/-! ## The closers -/

/-- **(S3′-c-Gen) over (c-i-Gen), (c-ii-Gen), (c-iii-Gen)** (port of
`pastSliceActionChart'_of_children`, `Fin 2 ↦ Fin k`): the flow-box chart over the open image
`S = Ψ_v(c_{τ₀}(M'))` with times `J = c.openTimes ∩ (-∞, -1/2)`; `c' = c`, `f = id` when
`J = ∅`. -/
theorem pastSliceActionChartGen'_of_children (hW : PastSliceActionWorldlineStatementGen'.{u})
    (hO : PastSliceActionSliceOpenStatementGen'.{u})
    (hM : PastSliceActionFlowBoxIsometryStatementGen'.{u}) :
    PastSliceActionChartStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines Ψ hΨ c v
  set J : Set ℝ := c.openTimes ∩ Iio (-1 / 2) with hJdef
  rcases J.eq_empty_or_nonempty with hJe | ⟨τ₀, hτ₀⟩
  · refine ⟨c, id, ?_, ?_, ?_⟩
    · rw [hJe]; exact empty_subset _
    · intro b τ hτ hτ'
      exact absurd (show (τ : ℝ) ∈ J from ⟨hτ, hτ'⟩) (by rw [hJe]; exact notMem_empty _)
    · intro τ hτ hτ'
      exact absurd (show τ ∈ J from ⟨hτ, hτ'⟩) (by rw [hJe]; exact notMem_empty _)
  have hI : R.times.OrdConnected := by rw [htimes]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [htimes]
    exact ⟨-1, by norm_num [mem_Iic], 0, by norm_num [mem_Iic], by norm_num⟩
  have hcompat : ∀ φ ψ : R.flow.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      hconc.transitionsTimeIndependent
  set 𝓢 := R.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  have hJc : J.OrdConnected := c.ordConnected_openTimes.inter ordConnected_Iio
  have hJI : J ⊆ R.times := fun r hr => c.times_subset hr.1.1
  have hJ : ∀ r ∈ J, J ∈ 𝓝[R.times] r := fun r hr =>
    inter_mem (c.openTimes_mem_nhdsWithin r hr.1)
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2))
  obtain ⟨g, hg, hgo⟩ := hO k R hconc htimes yinf hids hcont hlines Ψ hΨ c v τ₀ hτ₀.1 hτ₀.2
  let S : Opens (SliceManifold R.flow τ₀ c.dim) := ⟨range g, hgo⟩
  have hW' : ∀ (b : c.Carrier) (τ : ℝ) (h : τ ∈ c.openTimes), τ < -1 / 2 →
      τ ∈ 𝓢.survivalTimes (g b : R.flow.regularPart) ∧
        ((𝓢.survivalPoint (g b : R.flow.regularPart) τ : R.flow.regularPart) :
          R.flow.SpaceTime) = pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩)) :=
    fun b τ h hτ => hW k R hconc htimes yinf hids hcont hlines Ψ hΨ hI hIn hcompat c v b τ₀ τ
      hτ₀.1 h hτ₀.2 hτ _ (hg b)
  have hsurv : ∀ y ∈ S, J ⊆ 𝓢.survivalTimes (y : R.flow.regularPart) := by
    rintro _ ⟨b, rfl⟩ τ hτ
    exact (hW' b τ hτ.1 hτ.2).1
  let f : c.Carrier → S := fun b => ⟨g b, b, rfl⟩
  have hfs : Function.Surjective f := by
    rintro ⟨_, b, rfl⟩
    exact ⟨b, rfl⟩
  have hfw : ∀ (b : c.Carrier) (τ : ℝ) (h : τ ∈ c.openTimes), τ < -1 / 2 →
      ((𝓢.survivalPoint ((f b : SliceManifold R.flow τ₀ c.dim) : R.flow.regularPart) τ :
        R.flow.regularPart) : R.flow.SpaceTime) =
        pastSliceActionPointGen Ψ v (c.toSpaceTime (b, ⟨τ, h.1⟩)) :=
    fun b τ h hτ => (hW' b τ h hτ).2
  refine ⟨RegularChart.flowBox hI hIn hcompat S hJc hJI hJ hsurv, f, subset_rfl, ?_, ?_⟩
  · intro b τ hτ hτ'
    refine ⟨⟨hτ, hτ'⟩, ?_⟩
    refine (SliceManifold.mk_flowBoxSlice hI hIn hcompat S τ (hJI ⟨hτ, hτ'⟩) _ (f b)).trans ?_
    exact hfw b τ hτ hτ'
  · exact hM k R hconc htimes yinf hids hcont hlines Ψ hΨ hI hIn hcompat c v τ₀ S hsurv f hfs hfw

/-- **(S3′-c-Gen) over (c-iii-a-Gen)**: (c-i-Gen) and (c-ii-Gen) are proved, (c-iii-Gen) rests on
(c-iii-a-Gen) and the proved (S3′-b-Gen). -/
theorem pastSliceActionChartGen'_of_sliceIsometry
    (hiso : PastSliceActionSliceIsometryStatementGen'.{u}) :
    PastSliceActionChartStatementGen'.{u} :=
  pastSliceActionChartGen'_of_children pastSliceActionWorldlineGen pastSliceActionSliceOpenGen
    (pastSliceActionFlowBoxIsometryGen_of_sliceIsometry hiso)

/-! ## `n = 4` -/

/-- **The `n = 4` child (c-iii-a) from (c-iii-a-Gen)** at `k = 2` (the vocabularies agree
definitionally). -/
theorem pastSliceActionSliceIsometry_of_gen
    (hiso : PastSliceActionSliceIsometryStatementGen'.{u}) :
    PastSliceActionSliceIsometryStatement.{u} := by
  intro R H hconc htimes yinf hids hcont hlines Ψ hΨ t n ht v p
  exact hiso 2 R hconc htimes yinf hids hcont hlines Ψ hΨ.toGen t n ht v p

/-- **(S3′-c) at `n = 4` over (c-iii-a)**: (c-i) is the proved `pastSliceActionWorldline`, (c-ii)
and (c-iii) use the proved (S3′-b) `pastSliceActionContinuity'`. -/
theorem pastSliceActionChart'_of_sliceIsometry
    (hiso : PastSliceActionSliceIsometryStatement.{u}) : PastSliceActionChartStatement'.{u} :=
  pastSliceActionChart'_of_children pastSliceActionWorldline
    (pastSliceActionSliceOpen_of_continuity pastSliceActionContinuity')
    (pastSliceActionFlowBoxIsometry_of_children pastSliceActionContinuity' hiso)

/-- **(S3′-c) at `n = 4` over (c-iii-a-Gen)**. -/
theorem pastSliceActionChart'_of_sliceIsometryGen
    (hiso : PastSliceActionSliceIsometryStatementGen'.{u}) : PastSliceActionChartStatement'.{u} :=
  pastSliceActionChart'_of_sliceIsometry (pastSliceActionSliceIsometry_of_gen hiso)

/-! ## (c-iii-a-Gen) over two children

On a slice manifold `SliceManifold F t n` (`t < -1/2`) the coordinates `y∞ₐ ∘ val` are smooth
with orthonormal parallel gradients (`sliceSplitIdentities`, any `k`). Two children remain:

* (c-iii-a-1-Gen) `PastSliceGradientCompleteStatementGen'`: their gradients are complete (port of
  the proved `n = 4` child (a-i) `pastSliceGradientComplete`,
  `CentredLimitSpacetimeSplittingPastSliceCoreProof.lean:195`, 75 lines, `Fin 2 ↦ Fin k`).
* (c-iii-a-2-Gen) `ParallelGradientRadialIsometricActionStatementGen`: generic Riemannian
  geometry, complete parallel orthonormal gradients generate an `ℝᵏ`-action with radial integral
  curves and isometric time-`v` maps (the proof of `parallelGradientTranslationGen`,
  `CentredLimitFlatTranslationLeavesGenProof.lean:42`, which shows both: `hrad` and
  `radial_isometry`).

The closer `pastSliceActionSliceIsometryGen'_of_children` identifies `Ψ_v` with `Φ(·, v)` on the
slice manifold: locally by the chart characterization `integralCurve` of `PastSliceActionCoreGen`
pulled back along the isometric chart slice map (`integralCurveLocalPull`, `gradientFun_localPull`,
`localPullMetric_sliceMetric`) and uniqueness of integral curves; globally in `s ↦ s v` by the
continuation argument of `pastSliceActionChartCurveGen'`. So `Ψ_v` is a global isometry of
`d_{g_t}` and `U = univ` works. `k = 0` is direct (`Ψ_0 = id`); for `k ≥ 1` slice manifolds of
dimension `0` are empty at times `< -1/2`. -/

section SliceIsometryGen

variable {I : Set ℝ}

/-- **`y∞ₐ` on a slice manifold, `k` coordinates** (port of `pastSliceCoord`). -/
def pastSliceCoordGen (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ) (t : ℝ)
    (n : ℕ) (a : Fin k) (z : SliceManifold F t n) : ℝ :=
  yinf a ((z : F.regularPart) : F.SpaceTime)

/-- **Child (c-iii-a-1-Gen): complete slice gradients** (port of
`PastSliceGradientCompleteStatement'`, `Fin 2 ↦ Fin k`; Bamler III line 7131, Theorem 15.50). With
the binders of (S3′-Gen), on every slice manifold `SliceManifold R.flow t n` with `t < -1/2` and
`n ≠ 0`, each gradient `∇(y∞ₐ ∘ val)` of the slice metric has a global integral curve through every
point.

*Why true.* As for `k = 2`: the line of `PastSliceLinesGen` through `z` in direction `a` is a
regular `d_t`-`1`-Lipschitz curve `γ` with `y∞ₐ(γ σ) = y∞ₐ(z) + σ`; it stays in the slice manifold
(slice manifolds of different dimensions are disjoint open pieces of `ℛ_t`), is
`d_{g_t}`-`1`-Lipschitz (`d_t = d_{g_t}` locally, Lebesgue number), and `|∇y∞ₐ| = 1`
(`sliceSplitIdentities`), so `calibratedLineIntegralCurve` makes it an integral curve of `∇y∞ₐ`.
`k` enters only through the index `a`. *Check.* `k = 0`: vacuous (no `a`). `k = 1`: the single
line. *`n = 4` counterpart.* `PastSliceGradientCompleteStatement'`, PROVED
(`pastSliceGradientComplete`, `CentredLimitSpacetimeSplittingPastSliceCoreProof.lean:195`).
*Size.* Port of 75 lines. -/
def PastSliceGradientCompleteStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ t : ℝ, t < -1 / 2 → ∀ n : ℕ, n ≠ 0 → ∀ (a : Fin k) (z : SliceManifold R.flow t n),
      ∃ γ : ℝ → SliceManifold R.flow t n, γ 0 = z ∧
        IsMIntegralCurve γ
          (gradientFun (SliceManifold.metric R.flow t n) (pastSliceCoordGen R.flow yinf t n a))

/-- **Child (c-iii-a-2-Gen, generic): complete parallel orthonormal gradients generate an
isometric `ℝᵏ`-action with radial integral curves.** On a Hausdorff Riemannian manifold, `k`
smooth functions with orthonormal parallel gradients whose integral curves are complete give
`Φ : M → ℝᵏ → M` with the action law, radial curves `s ↦ Φ(x, s v)` integral curves of
`Σₐ vₐ ∇yₐ`, and each `Φ(·, v)` preserving the Riemannian distance.

*Why true.* This is what the proof of `parallelGradientTranslationGen`
(`CentredLimitFlatTranslationLeavesGenProof.lean:42`) establishes: the parallel gradients commute
(torsion free), `commutingFlowAction` (Lee Thm 9.42) gives the smooth action `Φ₀` with
`∂ᵥΦ₀ · b = Σ bₐ ∇yₐ`, so the radial curves have derivative `Σ vₐ ∇yₐ` (`hrad` there, an integral
curve), and `Φ₀(·, v)` is an isometric diffeomorphism (`ParallelRadialGen.radial_isometry`,
`riemannianEDistOf_pullbackMetricCross`). Only the clause list differs from
`ParallelGradientTranslationStatementGen` (radial curves added; shift and speed dropped).
*Check.* `k = 0`: `Φ(x, 0) = x`. `k = 1`: the flow of one parallel unit (Killing) field.
*`n = 4` counterpart.* `ParallelGradientRadialActionStatement` (`k = 2`, without the isometry
clause), PROVED (`parallelGradientRadialAction`). *Size.* Port of ~190 lines (the
`parallelGradientTranslationGen` proof with the final `refine` changed). -/
def ParallelGradientRadialIsometricActionStatementGen : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (yS a) x = 0) →
    (∀ a x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (gradientFun g (yS a))) →
    ∃ Φ : M → EuclideanSpace ℝ (Fin k) → M, (∀ x, Φ x 0 = x) ∧
      (∀ x v w, Φ (Φ x v) w = Φ x (v + w)) ∧
      (∀ x v, IsMIntegralCurve (fun s : ℝ => Φ x (s • v))
        (fun p => ∑ a, v a • gradientFun g (yS a) p)) ∧
      ∀ x x' v, riemannianEDistOf g (Φ x v) (Φ x' v) = riemannianEDistOf g x x'

/-- **The slice identities at a time `< -1/2`, `k` coordinates** (port of
`pastSliceCoord_identities`; `sliceSplitIdentities` is generic in `k`). -/
theorem pastSliceCoordGen_identities {F : MetricFlow.{u} I} (hI : I.OrdConnected)
    (hIn : I.Nontrivial) {k : ℕ} {yinf : Fin k → F.SpaceTime → ℝ}
    (hids : PastChartIdentitiesGen' F yinf) {t : ℝ} (ht : t < -1 / 2) (hIt : I ∈ 𝓝 t) (n : ℕ)
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))] :
    (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (pastSliceCoordGen F yinf t n a)) ∧
    (∀ a b z, (SliceManifold.metric F t n).inner z
      (gradientFun (SliceManifold.metric F t n) (pastSliceCoordGen F yinf t n a) z)
      (gradientFun (SliceManifold.metric F t n) (pastSliceCoordGen F yinf t n b) z) =
        if a = b then 1 else 0) ∧
    ∀ a z, hessTensorAt (SliceManifold.metric F t n) (pastSliceCoordGen F yinf t n a) z = 0 := by
  have hsm : ∀ (c : F.RegularChart) (hc : t ∈ c.times), t ∈ interior c.times → c.dim = n →
      ∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => yinf a (c.toSpaceTime (q, ⟨t, hc⟩))) :=
    fun c hc _ _ a => hids.2.2 c t hc ht a
  obtain ⟨ho, hh⟩ := sliceSplitIdentities F hI hIn t n k hIt yinf
    (fun c hc _ _ _ => hids.1 c t hc ht) hsm
  exact ⟨fun a => contMDiff_sliceManifold_of_charts F hIt (yinf a)
    fun c hc h hn => hsm c hc h hn a, ho, hh⟩

/-- **Slice manifolds of dimension `0` are empty at times `< -1/2`** when `k ≥ 1` (port of
`pastSliceManifold_dim_ne_zero`). -/
theorem pastSliceManifoldGen_dim_ne_zero {F : MetricFlow.{u} I} {k : ℕ}
    {yinf : Fin k → F.SpaceTime → ℝ} (hids : PastChartIdentitiesGen' F yinf) (hk : 0 < k)
    {t : ℝ} (ht : t < -1 / 2) {n : ℕ} (z : SliceManifold F t n) : n ≠ 0 := by
  rintro rfl
  obtain ⟨φ, h, a, -⟩ := z.exists_eq_toSliceManifold
  have h1 := (hids.1 φ t h.1.1 ht).1 ⟨0, hk⟩ ⟨0, hk⟩ a
  have hsub : ∀ w : EuclideanSpace ℝ (Fin φ.dim), w = 0 := fun w => by
    ext i
    exact absurd i.2 (by omega)
  rw [hsub (gradientFun (φ.metric t) _ a)] at h1
  have h2 := ((φ.metric t).inner a).map_zero₂ 0
  exact zero_ne_one (h2.symm.trans (h1.trans (ite_eq_left rfl)))

/-- **Local orbits of the slice action are radial curves of `Φ`**: in a chart `c` at an open time
`τ < -1/2`, if `Φ` is an action on `SliceManifold F τ n` whose radial curves are integral curves of
`Σₐ vₐ ∇(y∞ₐ ∘ val)`, then `Ψ_{r v}(c(b, τ)) = Φ(c_τ b, r v)` for `r` near `0`. -/
theorem pastSliceActionPointGen_eventually_eq_radial {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {k : ℕ} {yinf : Fin k → R.flow.SpaceTime → ℝ}
    {Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t}
    (hids : PastChartIdentitiesGen' R.flow yinf) (hΨ : PastSliceActionCoreGen R.flow yinf Ψ)
    (c : R.flow.RegularChart) {τ : ℝ} (hτ : τ ∈ c.openTimes) (hτl : τ < -1 / 2) {n : ℕ}
    (hcn : c.dim = n)
    (hsm : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (pastSliceCoordGen R.flow yinf τ n a))
    (Φ : SliceManifold R.flow τ n → EuclideanSpace ℝ (Fin k) → SliceManifold R.flow τ n)
    (hΦ0 : ∀ x, Φ x 0 = x)
    (hΦcurve : ∀ x v, IsMIntegralCurve (fun s : ℝ => Φ x (s • v))
      (fun p => ∑ a, v a • gradientFun (SliceManifold.metric R.flow τ n)
        (pastSliceCoordGen R.flow yinf τ n a) p))
    (b : c.Carrier) (v : EuclideanSpace ℝ (Fin k)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), pastSliceActionPointGen Ψ (r • v) (c.toSpaceTime (b, ⟨τ, hτ.1⟩)) =
      ((Φ (c.toSliceManifold hτ hcn b) (r • v) : R.flow.regularPart) : R.flow.SpaceTime) := by
  subst hcn
  set ι := c.toSliceManifold hτ (rfl : c.dim = c.dim) with hι
  have hloc := c.isLocalDiffeomorph_toSliceManifold hτ (rfl : c.dim = c.dim)
  have hgrad : ∀ (a : Fin k) (p : c.Carrier),
      gradientFun (c.metric τ) (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ.1⟩))) p =
        (hloc.mfderivToContinuousLinearEquiv (by simp) p).symm
          (gradientFun (SliceManifold.metric R.flow τ c.dim)
            (pastSliceCoordGen R.flow yinf τ c.dim a) (ι p)) := by
    intro a p
    have h := gradientFun_localPull (SliceManifold.metric R.flow τ c.dim) ι hloc
      (pastSliceCoordGen R.flow yinf τ c.dim a) p ((hsm a).mdifferentiableAt (by simp))
    rw [c.localPullMetric_sliceMetric hτ rfl] at h
    exact h
  have hrel : ∀ p, mfderiv (𝓡 c.dim) (𝓡 c.dim) ι p
      (pastChartSliceFieldGen R.flow yinf c hτ.1 v p) =
        ∑ a, v a • gradientFun (SliceManifold.metric R.flow τ c.dim)
          (pastSliceCoordGen R.flow yinf τ c.dim a) (ι p) := by
    intro p
    rw [← hloc.mfderivToContinuousLinearEquiv_coe (by simp) p]
    simp only [pastChartSliceFieldGen, hgrad, map_sum, map_smul, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨γ, hγ0, hγ, hev⟩ := integralCurveLocalPull c.dim c.dim c.Carrier
    (SliceManifold R.flow τ c.dim) ι hloc _ _ hrel b (fun s => Φ (ι b) (s • v))
    (by simp only [zero_smul, hΦ0]) (hΦcurve (ι b) v)
  obtain ⟨γ', hγ'0, hγ', hev'⟩ := hΨ.integralCurve c τ hτ hτl b v
  have heq : γ' =ᶠ[𝓝 0] γ :=
    isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (pastChartSliceFieldGen_contMDiffAt c hτ.1 v (fun a => hids.2.2 c τ hτ.1 hτl a) (γ' 0))
      hγ' hγ (by rw [hγ'0, hγ0])
  filter_upwards [hev, hev', heq] with s hs hs' he
  rw [hs', he, ← hs]
  rfl

end SliceIsometryGen

/-- **(c-iii-a-Gen) over its two children**: `Ψ_v = Φ(·, v)` on the slice manifold, a global
isometry of `d_{g_t}`. -/
theorem pastSliceActionSliceIsometryGen'_of_children
    (hA : PastSliceGradientCompleteStatementGen'.{u})
    (hB : ParallelGradientRadialIsometricActionStatementGen.{u}) :
    PastSliceActionSliceIsometryStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines Ψ hΨ t n ht v p
  have hpast : ∀ x : SliceManifold R.flow t n,
      ((x : R.flow.regularPart) : R.flow.SpaceTime) ∈ pastRegularPart R.flow :=
    fun x => ⟨(x : R.flow.regularPart).2, by rw [x.time_val]; exact ht⟩
  refine ⟨univ, univ_mem, fun x _ y _ z w hz hw => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `k = 0`: `v = 0` and `Ψ_0 = id`
    obtain rfl : v = 0 := Subsingleton.elim v 0
    rw [hΨ.point_zero (hpast x)] at hz
    rw [hΨ.point_zero (hpast y)] at hw
    obtain rfl : z = x := SliceManifold.ext (Subtype.ext hz)
    obtain rfl : w = y := SliceManifold.ext (Subtype.ext hw)
    exact le_rfl
  have hn : n ≠ 0 := pastSliceManifoldGen_dim_ne_zero hids hk ht p
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨hI, hIn, hIt⟩ := past_times_props htimes ht
  obtain ⟨hsm, horth, hpar⟩ := pastSliceCoordGen_identities hI hIn hids ht hIt n
  obtain ⟨Φ, hΦ0, hΦadd, hΦcurve, hΦiso⟩ := hB n k (SliceManifold R.flow t n)
    (SliceManifold.metric R.flow t n) (pastSliceCoordGen R.flow yinf t n) hsm horth hpar
    (hA k R hconc htimes yinf hids hcont hlines t ht n hn)
  -- local orbits
  have hloc : ∀ q : SliceManifold R.flow t n, ∀ᶠ r in 𝓝 (0 : ℝ),
      pastSliceActionPointGen Ψ (r • v) ((q : R.flow.regularPart) : R.flow.SpaceTime) =
        ((Φ q (r • v) : R.flow.regularPart) : R.flow.SpaceTime) := by
    intro q
    obtain ⟨c, ⟨hτ, hcn⟩, b, rfl⟩ := q.exists_eq_toSliceManifold
    exact pastSliceActionPointGen_eventually_eq_radial hids hΨ c hτ ht hcn hsm Φ hΦ0 hΦcurve b v
  -- continuation along `s ↦ s v`
  have hident : ∀ x : SliceManifold R.flow t n,
      pastSliceActionPointGen Ψ v ((x : R.flow.regularPart) : R.flow.SpaceTime) =
        ((Φ x v : R.flow.regularPart) : R.flow.SpaceTime) := by
    intro x
    set A : ℝ → R.flow.SpaceTime := fun s =>
      pastSliceActionPointGen Ψ (s • v) ((x : R.flow.regularPart) : R.flow.SpaceTime) with hAdef
    set P : ℝ → R.flow.SpaceTime := fun s =>
      ((Φ x (s • v) : R.flow.regularPart) : R.flow.SpaceTime) with hPdef
    have hcancel : ∀ y ∈ pastRegularPart R.flow, ∀ r : ℝ,
        pastSliceActionPointGen Ψ ((-r) • v) (pastSliceActionPointGen Ψ (r • v) y) = y := by
      intro y hy r
      rw [neg_smul]
      exact hΨ.point_neg hy _
    have hA : ∀ s, A s ∈ pastRegularPart R.flow := fun s => hΨ.mem_past (hpast x) _
    have hlocP : ∀ σ : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ),
        pastSliceActionPointGen Ψ (r • v) (P σ) = P (σ + r) := by
      intro σ
      filter_upwards [hloc (Φ x (σ • v))] with r hr
      simp only [hPdef]
      rw [hr, hΦadd, ← add_smul]
    set U : Set ℝ := {σ | ∀ᶠ r in 𝓝 σ, A r = P r} with hUdef
    set V : Set ℝ := {σ | ∀ᶠ r in 𝓝 σ, A r ≠ P r} with hVdef
    have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
    have hVo : IsOpen V := isOpen_setOfPred_eventually_nhds
    have hUV : Disjoint U V := by
      refine Set.disjoint_left.2 fun σ h1 h2 => ?_
      obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
      exact hr2 hr1
    have hsub : ∀ σ : ℝ, Tendsto (fun r : ℝ => r - σ) (𝓝 σ) (𝓝 0) := by
      intro σ
      have h := (continuous_id.sub continuous_const).tendsto (x := σ) (f := fun r : ℝ => r - σ)
      simpa using h
    have hAadd : ∀ σ r : ℝ, A r = pastSliceActionPointGen Ψ ((r - σ) • v) (A σ) := by
      intro σ r
      simp only [hAdef]
      rw [← hΨ.point_add (hpast x), ← add_smul, sub_add_cancel]
    have hSUV : univ ⊆ U ∪ V := by
      intro σ _
      by_cases hAP : A σ = P σ
      · left
        filter_upwards [(hsub σ).eventually (hlocP σ)] with r hr
        have hr' : pastSliceActionPointGen Ψ ((r - σ) • v) (P σ) = P r := by
          simpa only [add_sub_cancel] using hr
        rw [hAadd σ r, hAP, hr']
      · right
        filter_upwards [(hsub σ).eventually (hlocP σ)] with r hr hAPr
        have hr' : pastSliceActionPointGen Ψ ((r - σ) • v) (P σ) = P r := by
          simpa only [add_sub_cancel] using hr
        apply hAP
        have h := congrArg (pastSliceActionPointGen Ψ ((-(r - σ)) • v)) (hAadd σ r)
        rw [hcancel _ (hA σ)] at h
        rw [← h, hAPr, ← hr', hcancel _ (hpast _)]
    have h0U : (0 : ℝ) ∈ univ ∩ U := by
      refine ⟨mem_univ _, ?_⟩
      filter_upwards [(hsub 0).eventually (hlocP 0)] with r hr
      have hr' : pastSliceActionPointGen Ψ ((r - 0) • v) (P 0) = P r := by
        simpa only [sub_zero, zero_add] using hr
      have hA0 : A 0 = P 0 := by
        simp only [hAdef, hPdef, zero_smul, hΦ0]
        exact hΨ.point_zero (hpast x)
      rw [hAadd 0 r, hA0, hr']
    have hSU : univ ⊆ U :=
      isPreconnected_univ.subset_left_of_subset_union hUo hVo hUV hSUV ⟨0, h0U⟩
    have h1 := (hSU (mem_univ (1 : ℝ))).self_of_nhds
    simpa only [hAdef, hPdef, one_smul] using h1
  have hzx : z = Φ x v := SliceManifold.ext (Subtype.ext (hz.trans (hident x)))
  have hwy : w = Φ y v := SliceManifold.ext (Subtype.ext (hw.trans (hident y)))
  rw [hzx, hwy, hΦiso]

/-- **(S3′-c-Gen) over the two children of (c-iii-a-Gen)**. -/
theorem pastSliceActionChartGen'_of_isometryChildren
    (hA : PastSliceGradientCompleteStatementGen'.{u})
    (hB : ParallelGradientRadialIsometricActionStatementGen.{u}) :
    PastSliceActionChartStatementGen'.{u} :=
  pastSliceActionChartGen'_of_sliceIsometry (pastSliceActionSliceIsometryGen'_of_children hA hB)

/-- **(S3′-c) at `n = 4` over the two children of (c-iii-a-Gen)**. -/
theorem pastSliceActionChart'_of_isometryChildren
    (hA : PastSliceGradientCompleteStatementGen'.{u})
    (hB : ParallelGradientRadialIsometricActionStatementGen.{u}) :
    PastSliceActionChartStatement'.{u} :=
  pastSliceActionChart'_of_sliceIsometryGen (pastSliceActionSliceIsometryGen'_of_children hA hB)

/-! ## (c-iii-a-2-Gen), proved

The proof of `parallelGradientTranslationGen` (`CentredLimitFlatTranslationLeavesGenProof.lean:42`,
job J177), with the clause list of `ParallelGradientRadialIsometricActionStatementGen`: the radial
curves are integral curves by `hrad`, the time-`v` maps are isometries by `radial_isometry`. -/

section RadialIsometric

open Bundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator (inner_gradientFun gradientFun_contMDiffAt)

/-- **Child (c-iii-a-2-Gen), proved**: complete parallel orthonormal gradients generate an
isometric `ℝᵏ`-action whose radial curves are integral curves of `Σₐ vₐ ∇yₐ`. -/
theorem parallelGradientRadialIsometricActionGen :
    ParallelGradientRadialIsometricActionStatementGen.{u} := by
  intro d k _ M _ _ _ _ g yS hyS horth hpar hcomp
  set X : Fin k → (x : M) → TangentSpace (𝓡 d) x := fun a x => gradientFun g (yS a) x with hX
  have hXs : ∀ a, ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun x => (⟨x, X a x⟩ : TangentBundle (𝓡 d) M)) :=
    fun a x => gradientFun_contMDiffAt g ((hyS a).contMDiffAt)
  have hLC : ∀ a (y : M) (v : TangentSpace (𝓡 d) y),
      (LeviCivita (I := 𝓡 d) g) (X a) y v = 0 :=
    fun a y v => ParallelRadialGen.leviCivita_gradient_eq_zero g (hyS a) (hpar a y) v
  have hbr : ∀ a b (x : M), VectorField.mlieBracket (𝓡 d) (X a) (X b) x = 0 := by
    intro a b x
    have hA : MDiffAt (T% (X a)) x := ((hXs a) x).mdifferentiableAt (by simp)
    have hB : MDiffAt (T% (X b)) x := ((hXs b) x).mdifferentiableAt (by simp)
    rw [← (CovariantDerivative.torsion_eq_zero_iff (LeviCivita (I := 𝓡 d) g)).mp
      (LeviCivita_torsion_eq_zero (I := 𝓡 d) g) hA hB, hLC, hLC, sub_zero]
  obtain ⟨Φ₀, h0, -, hadd, hsm, hderiv⟩ :=
    RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (𝓡 d) M (Fin k) X univ isOpen_univ
      hXs (fun a b x _ => hbr a b x)
      (fun a x _ => by
        obtain ⟨γ, hγ0, hγ⟩ := hcomp a x
        exact ⟨γ, hγ0, hγ, fun _ => trivial⟩)
  set e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ) with he
  have hea : ∀ (v : EuclideanSpace ℝ (Fin k)) a, e v a = v a := fun _ _ => rfl
  have hΦ₀s : ContMDiff ((𝓡 d).prod 𝓘(ℝ, Fin k → ℝ)) (𝓡 d) ∞
      (fun p : M × (Fin k → ℝ) => Φ₀ p.1 p.2) := by
    rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact hsm
  have hΦs : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 d) ∞
      (fun p : M × EuclideanSpace ℝ (Fin k) => Φ₀ p.1 (e p.2)) :=
    hΦ₀s.comp (contMDiff_fst.prodMk (e.contDiff.contMDiff.comp contMDiff_snd))
  have hslice : ∀ w : Fin k → ℝ, ContMDiff (𝓡 d) (𝓡 d) ∞ fun q => Φ₀ q w :=
    fun w => hΦ₀s.comp (contMDiff_id.prodMk (contMDiff_const (c := w)))
  -- the radial curves `τ ↦ Φ(x, τ v)`
  have hrad : ∀ (x : M) (v : EuclideanSpace ℝ (Fin k)) (τ : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun τ : ℝ => Φ₀ x (e (τ • v))) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, v a • X a (Φ₀ x (e (τ • v))))) := by
    intro x v τ
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin k → ℝ) (fun τ : ℝ => e (τ • v)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (e v)) := by
      refine hasMFDerivAt_iff_hasFDerivAt.2 ((e.hasFDerivAt.comp τ
        ((hasDerivAt_id' τ).smul_const v).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext_ring ?_))
      simp only [one_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe]
      exact (one_smul ℝ (e v)).symm
    have hΦx : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) :=
      ((hΦ₀s.comp (contMDiff_const.prodMk contMDiff_id)) (e (τ • v))).mdifferentiableAt
        (by simp)
    refine (hΦx.hasMFDerivAt.comp τ hc).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) ((1 : ℝ) • e v) =
      (1 : ℝ) • ∑ a, v a • X a (Φ₀ x (e (τ • v)))
    rw [one_smul, one_smul, hderiv x (mem_univ x)]
    exact Finset.sum_congr rfl fun i _ => by rw [hea]
  refine ⟨fun x v => Φ₀ x (e v), fun x => ?_, fun x v w => ?_, fun x v τ => hrad x v τ,
    fun x x' v => ?_⟩
  · change Φ₀ x (e 0) = x
    rw [map_zero]
    exact h0 x (mem_univ x)
  · change Φ₀ (Φ₀ x (e v)) (e w) = Φ₀ x (e (v + w))
    rw [hadd x (mem_univ x), map_add]
  · -- `Φ(·, v)` is an isometric diffeomorphism
    let ψ : M ≃ₘ⟮𝓡 d, 𝓡 d⟯ M :=
      { toFun := fun q => Φ₀ q (e v)
        invFun := fun q => Φ₀ q (e (-v))
        left_inv := fun q => by
          change Φ₀ (Φ₀ q (e v)) (e (-v)) = q
          rw [hadd q (mem_univ q), ← map_add, add_neg_cancel, map_zero, h0 q (mem_univ q)]
        right_inv := fun q => by
          change Φ₀ (Φ₀ q (e (-v))) (e v) = q
          rw [hadd q (mem_univ q), ← map_add, neg_add_cancel, map_zero, h0 q (mem_univ q)]
        contMDiff_toFun := hslice (e v)
        contMDiff_invFun := hslice (e (-v)) }
    have hiso : ∀ (p : M) (w₁ w₂ : TangentSpace (𝓡 d) p),
        g.inner (Φ₀ p (e v)) (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ₀ q (e v)) p w₁)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ₀ q (e v)) p w₂) = g.inner p w₁ w₂ :=
      fun p w₁ w₂ => ParallelRadialGen.radial_isometry g X (fun a => (hXs a).of_le (by simp))
        hLC isOpen_univ (ε := ‖v‖ + 1) (by positivity) (fun q s => Φ₀ q (e s))
        hΦs.contMDiffOn (fun q _ => by
          rw [map_zero]
          exact h0 q (mem_univ q))
        (fun q _ s _ τ _ => hrad q s τ) (mem_univ p) (mem_ball_zero_iff.2 (lt_add_one _))
        w₁ w₂
    have hpull : Diffeomorph.pullbackMetricCross g ψ = g := by
      refine SmoothRiemannianMetric.ext_inner fun p w₁ w₂ => ?_
      rw [Diffeomorph.pullbackMetricCross_inner]
      exact hiso p w₁ w₂
    calc riemannianEDistOf g (Φ₀ x (e v)) (Φ₀ x' (e v)) = riemannianEDistOf g (ψ x) (ψ x') :=
          rfl
      _ = riemannianEDistOf (Diffeomorph.pullbackMetricCross g ψ) x x' :=
          (DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g ψ x x').symm
      _ = riemannianEDistOf g x x' := by rw [hpull]

end RadialIsometric

/-- **(c-iii-a-Gen) over (c-iii-a-1-Gen) alone**. -/
theorem pastSliceActionSliceIsometryGen'_of_gradientComplete
    (hA : PastSliceGradientCompleteStatementGen'.{u}) :
    PastSliceActionSliceIsometryStatementGen'.{u} :=
  pastSliceActionSliceIsometryGen'_of_children hA parallelGradientRadialIsometricActionGen

/-- **(S3′-c-Gen) over (c-iii-a-1-Gen) alone**. -/
theorem pastSliceActionChartGen'_of_gradientComplete
    (hA : PastSliceGradientCompleteStatementGen'.{u}) : PastSliceActionChartStatementGen'.{u} :=
  pastSliceActionChartGen'_of_isometryChildren hA parallelGradientRadialIsometricActionGen

/-- **(S3′-c) at `n = 4` over (c-iii-a-1-Gen) alone**. -/
theorem pastSliceActionChart'_of_gradientComplete
    (hA : PastSliceGradientCompleteStatementGen'.{u}) : PastSliceActionChartStatement'.{u} :=
  pastSliceActionChart'_of_isometryChildren hA parallelGradientRadialIsometricActionGen

/-! ## (c-iii-a-1-Gen), proved

The proof of the `n = 4` child (a-i) `pastSliceGradientComplete`
(`CentredLimitSpacetimeSplittingPastSliceCoreProof.lean:195`), `Fin 2 ↦ Fin k`. -/

section GradientComplete

open DifferentialGeometry.Geometry.Connection

open WindowLineComponentLeavesProof in
/-- **Child (c-iii-a-1-Gen), proved**: complete slice gradients at times `< -1/2`, `k`
coordinates. -/
theorem pastSliceGradientCompleteGen : PastSliceGradientCompleteStatementGen'.{u} := by
  intro k R H _ htimes yinf hids _ hlines t ht n hn a x
  have ht0 : t ∈ R.times := by
    rw [htimes]
    exact mem_Iic.2 (by linarith)
  let tt : R.times := ⟨t, ht0⟩
  have hxreg : (⟨tt, SliceManifold.toSlice ht0 x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    rw [SliceManifold.mk_toSlice]
    exact (x : R.flow.regularPart).2
  obtain ⟨γ, hγ0, hreg, hlipγ, hcal⟩ := hlines tt ht (SliceManifold.toSlice ht0 x) hxreg a
  have hγc : Continuous γ := hlipγ.continuous
  have hacc : IsLeftAccumulationTime R.times t :=
    SliceManifold.isLeftAccumulationTime_of_ne_zero hn x
  have en := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := n) ht0 fun _ => hacc
  -- every regular point of the slice lies in a slice manifold of some dimension
  have hcover : ∀ y : R.flow.Slice tt, (⟨tt, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∃ m, ∃ w : SliceManifold R.flow t m, SliceManifold.toSlice ht0 w = y := by
    intro y hy
    obtain ⟨φ, hφ, ⟨b, s, hs⟩, hp⟩ := hy
    have hpt : s = t := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hp
    subst hpt
    have hopen : s ∈ φ.openTimes := ⟨hs, hφ⟩
    obtain ⟨w, hw⟩ := (SliceManifold.mem_range_coe_iff (F := R.flow) (t := s)
      (n := φ.dim)).2 ⟨φ, ⟨hopen, rfl⟩, b, hp⟩
    exact ⟨φ.dim, w, (SliceManifold.toSlice_eq_iff ht0 w y).2 hw⟩
  let G : Set ℝ := γ ⁻¹' range (SliceManifold.toSlice (F := R.flow) (n := n) ht0)
  have hGo : IsOpen G := en.isOpen_range.preimage hγc
  have hGc : IsOpen Gᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro σ hσ
    obtain ⟨m, w, hw⟩ := hcover (γ σ) (hreg σ)
    have em := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := m) ht0 fun _ => hacc
    refine Filter.mem_of_superset
      (hγc.continuousAt.preimage_mem_nhds (em.isOpen_range.mem_nhds ⟨w, hw⟩)) ?_
    rintro τ ⟨w', hw'⟩ ⟨z, hz⟩
    have hm : m = n := dim_eq_of_coe_eq w' z
      ((SliceManifold.mk_toSlice ht0 w').symm.trans (by
        rw [hw', ← hz]
        exact SliceManifold.mk_toSlice ht0 z))
    subst hm
    exact hσ ⟨w, hw⟩
  have hGuniv : G = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.1 hGc, hGo⟩ ⟨0, ⟨x, hγ0.symm⟩⟩
  have hG : ∀ σ, ∃ w : SliceManifold R.flow t n, SliceManifold.toSlice ht0 w = γ σ :=
    fun σ => show σ ∈ G by rw [hGuniv]; exact mem_univ σ
  choose Γ hΓ using hG
  have hcomp : SliceManifold.toSlice ht0 ∘ Γ = γ := funext hΓ
  have hpt : ∀ z : SliceManifold R.flow t n,
      ((z : R.flow.regularPart) : R.flow.SpaceTime) = ⟨tt, SliceManifold.toSlice ht0 z⟩ :=
    fun z => (SliceManifold.mk_toSlice ht0 z).symm
  have hΓ0 : Γ 0 = x := SliceManifold.injective_toSlice ht0 ((hΓ 0).trans hγ0)
  have hΓc : Continuous Γ := en.isEmbedding.continuous_iff.2 (by rw [hcomp]; exact hγc)
  have hΓlip : ∀ σ σ', riemannianEDistOf (SliceManifold.metric R.flow t n) (Γ σ) (Γ σ') ≤
      ENNReal.ofReal |σ - σ'| := by
    intro σ σ'
    refine le_ofReal_abs_of_locally_le (γ := Γ)
      (fun z w => riemannianEDistOf (SliceManifold.metric R.flow t n) z w)
      (fun z w => edist (SliceManifold.toSlice ht0 z) (SliceManifold.toSlice ht0 w))
      (fun z w v => riemannianEDistOf_triangle _ z w v) (fun p => ?_) hΓc (fun σ σ' => ?_) σ σ'
    · obtain ⟨V, hV, hVeq⟩ := SliceManifold.exists_mem_nhds_edist_toSlice_eq ht0 p
      exact ⟨V, hV, fun z hz w hw => (hVeq z hz w hw).ge⟩
    · simp only [hΓ]
      refine (hlipγ.edist_le_mul σ σ').trans_eq ?_
      rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  obtain ⟨hI, hIn, hIt⟩ := past_times_props htimes ht
  obtain ⟨hsm, horth, -⟩ := pastSliceCoordGen_identities hI hIn hids ht hIt n
  refine ⟨Γ, hΓ0, calibratedLineIntegralCurve n _ (SliceManifold.metric R.flow t n)
    (pastSliceCoordGen R.flow yinf t n a) (hsm a) (fun z => by simpa using horth a a z) Γ hΓc
    hΓlip fun σ => ?_⟩
  change yinf a _ = yinf a _ + σ
  rw [hΓ0, hpt (Γ σ), hpt x, hΓ σ]
  exact hcal σ

end GradientComplete

/-- **(c-iii-a-Gen), proved**: the slice action is an isometry of every slice metric. -/
theorem pastSliceActionSliceIsometryGen' : PastSliceActionSliceIsometryStatementGen'.{u} :=
  pastSliceActionSliceIsometryGen'_of_gradientComplete pastSliceGradientCompleteGen

/-- **(S3′-c-Gen), proved (achart)**: the slice action maps regular charts onto regular charts,
with `k` coordinates. -/
theorem pastSliceActionChartGen' : PastSliceActionChartStatementGen'.{u} :=
  pastSliceActionChartGen'_of_gradientComplete pastSliceGradientCompleteGen

/-- **(c-iii-a) at `n = 4`, proved**. -/
theorem pastSliceActionSliceIsometry : PastSliceActionSliceIsometryStatement.{u} :=
  pastSliceActionSliceIsometry_of_gen pastSliceActionSliceIsometryGen'

/-- **(S3′-c) at `n = 4`, proved**. -/
theorem pastSliceActionChart' : PastSliceActionChartStatement'.{u} :=
  pastSliceActionChart'_of_gradientComplete pastSliceGradientCompleteGen

end RicciFlow.Bamler.Structure
