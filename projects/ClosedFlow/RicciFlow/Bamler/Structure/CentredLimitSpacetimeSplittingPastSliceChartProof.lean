/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingPastSliceChartChildren
import RicciFlow.Bamler.MetricFlow.FlowBoxDistance
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison

/-! # (c-ii) and (c-iii) of (S3′-c): the slice action on slice manifolds

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343).

The children (c-ii) `PastSliceActionSliceOpenStatement` and (c-iii)
`PastSliceActionFlowBoxIsometryStatement` of
`CentredLimitSpacetimeSplittingPastSliceChartChildren.lean`.

`PastSliceActionCore` controls `v ↦ Ψ_v x` (the field `lipschitz` is in `v`), but says nothing
about the regularity of `x ↦ Ψ_v x`. So the closures rest on:

* the sibling (S3′-b) `PastSliceActionContinuityStatement'` (joint continuity of the action on
  `ℝ² × ℛ_{<-1/2}`), for the continuity of `x ↦ Ψ_v x`;
* for (c-iii) only, the new child `PastSliceActionSliceIsometryStatement`: `Ψ_v` is locally
  `1`-Lipschitz for the distance of the slice metric `g_t` of `SliceManifold F t n`.

## Main results

* `exists_sliceManifold_pastSliceActionPoint`: `Ψ_w` maps `SliceManifold F t n` (`t < -1/2`)
  into itself, from `PastSliceActionCore` alone. The dimension of `Ψ_{s w} x` is locally constant
  in `s` (`PastSliceActionCore.integralCurve` with the action law) and so constant.
* `pastSliceActionSliceHomeomorph`: given the continuity of (S3′-b), `Ψ_w` is a homeomorphism of
  `SliceManifold F t n` with inverse `Ψ_{-w}`.
* `pastSliceActionSliceOpen_of_continuity`: (c-ii) over (S3′-b).
* `pastSliceActionFlowBoxIsometry_of_children`: (c-iii) over (S3′-b) and the isometry child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (c-iii-a): the slice action is locally `1`-Lipschitz for the slice metric**. With the
binders of (S3′-c), at a time `t < -1/2`, every point `p` of `SliceManifold F t n` has a
neighbourhood on which `d_{g_t}(Ψ_v x, Ψ_v y) ≤ d_{g_t}(x, y)`.

True: on `SliceManifold F t n` the action `s ↦ Ψ_{s v}` is the flow of the complete field
`Σₐ vₐ ∇y∞ₐ` (`PastSliceActionCore.integralCurve` with the action law), whose gradients are
parallel (`PastChartIdentities'`), hence Killing; so `Ψ_v` is a smooth bijection with
`Ψ_v^* g_t = g_t` and preserves the lengths of curves. -/
def PastSliceActionSliceIsometryStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ →
      ∀ (t : ℝ) (n : ℕ), t < -1 / 2 → ∀ (v : EuclideanSpace ℝ (Fin 2))
        (p : SliceManifold R.flow t n), ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
          ∀ z w : SliceManifold R.flow t n,
          ((z : R.flow.regularPart) : R.flow.SpaceTime) =
              pastSliceActionPoint Ψ v ((x : R.flow.regularPart) : R.flow.SpaceTime) →
          ((w : R.flow.regularPart) : R.flow.SpaceTime) =
              pastSliceActionPoint Ψ v ((y : R.flow.regularPart) : R.flow.SpaceTime) →
          riemannianEDistOf (SliceManifold.metric R.flow t n) z w ≤
            riemannianEDistOf (SliceManifold.metric R.flow t n) x y

section Action

variable {I : Set ℝ} {F : MetricFlow.{u} I} {yinf : Fin 2 → F.SpaceTime → ℝ}
  {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin 2) → F.Slice t → F.Slice t}

/-- The action law in space-time: `Ψ_{v + w} x = Ψ_v (Ψ_w x)`. -/
theorem pastSliceActionPoint_add_of_core (hΨ : PastSliceActionCore F yinf Ψ) {x : F.SpaceTime}
    (hx : x ∈ pastRegularPart F) (v w : EuclideanSpace ℝ (Fin 2)) :
    pastSliceActionPoint Ψ (v + w) x =
      pastSliceActionPoint Ψ v (pastSliceActionPoint Ψ w x) := by
  change (⟨x.time, Ψ x.time (v + w) x.point⟩ : F.SpaceTime) =
    ⟨x.time, Ψ x.time v (Ψ x.time w x.point)⟩
  rw [hΨ.add x hx]

/-- The action law at `0` in space-time: `Ψ_0 x = x`. -/
theorem pastSliceActionPoint_zero_of_core (hΨ : PastSliceActionCore F yinf Ψ) {x : F.SpaceTime}
    (hx : x ∈ pastRegularPart F) : pastSliceActionPoint Ψ 0 x = x := by
  change (⟨x.time, Ψ x.time 0 x.point⟩ : F.SpaceTime) = x
  rw [hΨ.zero x hx]

/-- `Ψ_{-w} (Ψ_w x) = x`. -/
theorem pastSliceActionPoint_neg_of_core (hΨ : PastSliceActionCore F yinf Ψ) {x : F.SpaceTime}
    (hx : x ∈ pastRegularPart F) (w : EuclideanSpace ℝ (Fin 2)) :
    pastSliceActionPoint Ψ (-w) (pastSliceActionPoint Ψ w x) = x := by
  rw [← pastSliceActionPoint_add_of_core hΨ hx, neg_add_cancel,
    pastSliceActionPoint_zero_of_core hΨ hx]

/-- `ℛ_{<-1/2}` is invariant under the action. -/
theorem pastSliceActionPoint_mem_of_core (hΨ : PastSliceActionCore F yinf Ψ) {x : F.SpaceTime}
    (hx : x ∈ pastRegularPart F) (w : EuclideanSpace ℝ (Fin 2)) :
    pastSliceActionPoint Ψ w x ∈ pastRegularPart F :=
  ⟨hΨ.regular x hx w, hx.2⟩

end Action

section SliceDim

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A regular point at time `t` is a point of some slice manifold `SliceManifold F t m`. -/
theorem exists_sliceManifold_coe_eq_of_mem_regularPart {x : F.SpaceTime}
    (hx : x ∈ F.regularPart) {t : ℝ} (ht : (x.time : ℝ) = t) :
    ∃ m, ∃ z : SliceManifold F t m, ((z : F.regularPart) : F.SpaceTime) = x := by
  subst ht
  obtain ⟨φ, hφ, ⟨a, s⟩, hs⟩ := mem_regularPart.1 hx
  have hst : (s : ℝ) = x.time := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) hs
  have ht : (x.time : ℝ) ∈ φ.openTimes := ⟨by rw [← hst]; exact s.2, hφ⟩
  obtain rfl : s = ⟨x.time, ht.1⟩ := Subtype.ext hst
  exact ⟨φ.dim, φ.toSliceManifold ht rfl a, hs⟩

/-- Slice manifolds of different dimensions at one time are disjoint. -/
theorem sliceManifold_dim_eq_of_coe_eq {t : ℝ} {m k : ℕ} (z : SliceManifold F t m)
    (z' : SliceManifold F t k)
    (h : ((z : F.regularPart) : F.SpaceTime) = ((z' : F.regularPart) : F.SpaceTime)) :
    m = k := by
  obtain ⟨φ, ⟨ht, hk⟩, a, rfl⟩ := z'.exists_eq_toSliceManifold
  exact (z.dim_eq_of_toSpaceTime_eq φ ht.1 h.symm).symm.trans hk

end SliceDim

section SliceAction

variable {I : Set ℝ} {F : MetricFlow.{u} I} {yinf : Fin 2 → F.SpaceTime → ℝ}
  {Ψ : ∀ t : I, EuclideanSpace ℝ (Fin 2) → F.Slice t → F.Slice t}

/-- **The action near `s = 0` stays in one slice manifold** (`PastSliceActionCore.integralCurve`
in a chart through `x`). -/
theorem exists_eventually_pastSliceActionPoint_mem_range (hΨ : PastSliceActionCore F yinf Ψ)
    {x : F.SpaceTime} (hx : x ∈ pastRegularPart F) {t : ℝ} (ht : (x.time : ℝ) = t)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ m, ∀ᶠ s in 𝓝 (0 : ℝ), pastSliceActionPoint Ψ (s • w) x ∈
      range (fun z : SliceManifold F t m => ((z : F.regularPart) : F.SpaceTime)) := by
  subst ht
  obtain ⟨m, z, hz⟩ := exists_sliceManifold_coe_eq_of_mem_regularPart hx.1 rfl
  obtain ⟨φ, ⟨hφt, hφn⟩, a, rfl⟩ := z.exists_eq_toSliceManifold
  obtain ⟨γ, -, -, hev⟩ := hΨ.integralCurve φ x.time hφt hx.2 a w
  have hz' : φ.toSpaceTime (a, ⟨x.time, hφt.1⟩) = x := hz
  refine ⟨m, hev.mono fun s hs => ⟨φ.toSliceManifold hφt hφn (γ s), ?_⟩⟩
  rw [hz'] at hs
  exact hs.symm

/-- **`Ψ_w` maps `SliceManifold F t n` into itself** at times `t < -1/2`: the set of `s` with
`Ψ_{s w} x ∈ SliceManifold F t n` is open and closed (the dimension is locally constant in `s`),
and contains `0`. -/
theorem exists_sliceManifold_pastSliceActionPoint (hΨ : PastSliceActionCore F yinf Ψ) {t : ℝ}
    {n : ℕ} (htn : t < -1 / 2) (z : SliceManifold F t n) (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ z' : SliceManifold F t n, ((z' : F.regularPart) : F.SpaceTime) =
      pastSliceActionPoint Ψ w ((z : F.regularPart) : F.SpaceTime) := by
  have hx : ((z : F.regularPart) : F.SpaceTime) ∈ pastRegularPart F :=
    ⟨(z : F.regularPart).2, by rw [z.time_val]; exact htn⟩
  let A : ℕ → Set ℝ := fun m => {s | pastSliceActionPoint Ψ (s • w)
    ((z : F.regularPart) : F.SpaceTime) ∈
      range (fun z : SliceManifold F t m => ((z : F.regularPart) : F.SpaceTime))}
  have hloc : ∀ s₀ : ℝ, ∃ m, ∀ᶠ s in 𝓝 s₀, s ∈ A m := by
    intro s₀
    obtain ⟨m, hm⟩ := exists_eventually_pastSliceActionPoint_mem_range hΨ
      (pastSliceActionPoint_mem_of_core hΨ hx (s₀ • w)) z.time_val w
    refine ⟨m, ?_⟩
    have hte : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 0) := by
      simpa using (continuous_sub_right s₀).tendsto s₀
    filter_upwards [hte.eventually hm] with s hs
    simp only [A, mem_ofPred_eq]
    rwa [show s • w = (s - s₀) • w + s₀ • w by rw [← add_smul, sub_add_cancel],
      pastSliceActionPoint_add_of_core hΨ hx]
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
  have h0 : (0 : ℝ) ∈ A n := ⟨z, by
    rw [zero_smul, pastSliceActionPoint_zero_of_core hΨ hx]⟩
  have h1 : (1 : ℝ) ∈ A n := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩]
    exact mem_univ _
  obtain ⟨z', hz'⟩ := h1
  exact ⟨z', hz'.trans (by rw [one_smul])⟩

/-- **The slice action on a slice manifold**: `Ψ_w` as a map of `SliceManifold F t n`. -/
def pastSliceActionSliceMap (hΨ : PastSliceActionCore F yinf Ψ) {t : ℝ} {n : ℕ}
    (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin 2)) (z : SliceManifold F t n) :
    SliceManifold F t n :=
  (exists_sliceManifold_pastSliceActionPoint hΨ htn z w).choose

/-- The point of space-time underlying `Ψ_w z`. -/
theorem coe_pastSliceActionSliceMap (hΨ : PastSliceActionCore F yinf Ψ) {t : ℝ} {n : ℕ}
    (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin 2)) (z : SliceManifold F t n) :
    ((pastSliceActionSliceMap hΨ htn w z : F.regularPart) : F.SpaceTime) =
      pastSliceActionPoint Ψ w ((z : F.regularPart) : F.SpaceTime) :=
  (exists_sliceManifold_pastSliceActionPoint hΨ htn z w).choose_spec

/-- `Ψ_{-w} ∘ Ψ_w = id` on the slice manifold. -/
theorem pastSliceActionSliceMap_neg (hΨ : PastSliceActionCore F yinf Ψ) {t : ℝ} {n : ℕ}
    (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin 2)) (z : SliceManifold F t n) :
    pastSliceActionSliceMap hΨ htn (-w) (pastSliceActionSliceMap hΨ htn w z) = z := by
  have hx : ((z : F.regularPart) : F.SpaceTime) ∈ pastRegularPart F :=
    ⟨(z : F.regularPart).2, by rw [z.time_val]; exact htn⟩
  refine SliceManifold.ext (Subtype.ext ?_)
  rw [coe_pastSliceActionSliceMap, coe_pastSliceActionSliceMap,
    pastSliceActionPoint_neg_of_core hΨ hx]

/-- The coercion of the slice manifold into space-time is an embedding. -/
theorem isEmbedding_sliceManifold_coe_spaceTime {t : ℝ} {n : ℕ} :
    Topology.IsEmbedding (fun z : SliceManifold F t n => ((z : F.regularPart) : F.SpaceTime)) :=
  Topology.IsEmbedding.subtypeVal.comp SliceManifold.isEmbedding_val

/-- Given the joint continuity of (S3′-b), `Ψ_w` is continuous on the slice manifold. -/
theorem continuous_pastSliceActionSliceMap (hΨ : PastSliceActionCore F yinf Ψ)
    (hB : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F))
    {t : ℝ} {n : ℕ} (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin 2)) :
    Continuous (pastSliceActionSliceMap (n := n) hΨ htn w) := by
  rw [isEmbedding_sliceManifold_coe_spaceTime.continuous_iff]
  have hc := hB.comp_continuous
    (continuous_const.prodMk isEmbedding_sliceManifold_coe_spaceTime.continuous)
    (fun z : SliceManifold F t n => ⟨mem_univ w,
      ⟨(z : F.regularPart).2, by rw [z.time_val]; exact htn⟩⟩)
  refine hc.congr fun z => ?_
  exact (coe_pastSliceActionSliceMap hΨ htn w z).symm

/-- **`Ψ_w` is a homeomorphism of the slice manifold**, with inverse `Ψ_{-w}`, given the joint
continuity of (S3′-b). -/
def pastSliceActionSliceHomeomorph (hΨ : PastSliceActionCore F yinf Ψ)
    (hB : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × F.SpaceTime =>
      pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart F))
    {t : ℝ} {n : ℕ} (htn : t < -1 / 2) (w : EuclideanSpace ℝ (Fin 2)) :
    SliceManifold F t n ≃ₜ SliceManifold F t n where
  toFun := pastSliceActionSliceMap hΨ htn w
  invFun := pastSliceActionSliceMap hΨ htn (-w)
  left_inv z := pastSliceActionSliceMap_neg hΨ htn w z
  right_inv z := by
    have h := pastSliceActionSliceMap_neg hΨ htn (-w) z
    rwa [neg_neg] at h
  continuous_toFun := continuous_pastSliceActionSliceMap hΨ hB htn w
  continuous_invFun := continuous_pastSliceActionSliceMap hΨ hB htn (-w)

end SliceAction

/-- **(c-ii) over (S3′-b)**: the image of a chart slice under `Ψ_v` is open in the slice
manifold, as the image of the open chart slice under the homeomorphism
`pastSliceActionSliceHomeomorph`. -/
theorem pastSliceActionSliceOpen_of_continuity
    (hB : PastSliceActionContinuityStatement'.{u}) :
    PastSliceActionSliceOpenStatement.{u} := by
  intro R H hconc htimes yinf hids hcont hlines Ψ hΨ c v τ₀ h₀ hτ₀
  let T := pastSliceActionSliceHomeomorph (n := c.dim) hΨ
    (hB R hconc htimes yinf hids hcont hlines Ψ hΨ) hτ₀ v
  refine ⟨T ∘ c.toSliceManifold h₀ rfl, fun b =>
    coe_pastSliceActionSliceMap hΨ hτ₀ v (c.toSliceManifold h₀ rfl b), ?_⟩
  rw [range_comp]
  exact T.isOpenMap _ (c.isOpen_range_toSliceManifold h₀ rfl)

/-- **`Ψ_v` is an isometry of the slice metric** `d_{g_t}` of `SliceManifold F t n`, from the
local child (c-iii-a) for `Ψ_v` and `Ψ_{-v}` (`riemannianEDistOf_map_le_of_locally_le`). -/
theorem riemannianEDistOf_pastSliceActionSliceMap (hiso : PastSliceActionSliceIsometryStatement.{u})
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0} (hconc : R.flow.IsHConcentrated H)
    (htimes : R.times = Iic 0) (yinf : Fin 2 → R.flow.SpaceTime → ℝ)
    (hids : PastChartIdentities' R.flow yinf)
    (hcont : ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow))
    (hlines : PastSliceLines R.flow yinf)
    (Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t)
    (hΨ : PastSliceActionCore R.flow yinf Ψ) {t : ℝ} {n : ℕ} (htn : t < -1 / 2)
    (v : EuclideanSpace ℝ (Fin 2)) (x y : SliceManifold R.flow t n) :
    riemannianEDistOf (SliceManifold.metric R.flow t n) (pastSliceActionSliceMap hΨ htn v x)
        (pastSliceActionSliceMap hΨ htn v y) =
      riemannianEDistOf (SliceManifold.metric R.flow t n) x y := by
  have hle : ∀ (w : EuclideanSpace ℝ (Fin 2)) (x y : SliceManifold R.flow t n),
      riemannianEDistOf (SliceManifold.metric R.flow t n) (pastSliceActionSliceMap hΨ htn w x)
          (pastSliceActionSliceMap hΨ htn w y) ≤
        riemannianEDistOf (SliceManifold.metric R.flow t n) x y := fun w =>
    riemannianEDistOf_map_le_of_locally_le _ _ fun p => by
      obtain ⟨U, hU, h⟩ :=
        hiso R hconc htimes yinf hids hcont hlines Ψ hΨ t n htn w p
      exact ⟨U, hU, fun a ha b hb => h a ha b hb _ _ (coe_pastSliceActionSliceMap hΨ htn w a)
        (coe_pastSliceActionSliceMap hΨ htn w b)⟩
  refine le_antisymm (hle v x y) ?_
  have h := hle (-v) (pastSliceActionSliceMap hΨ htn v x) (pastSliceActionSliceMap hΨ htn v y)
  rwa [pastSliceActionSliceMap_neg, pastSliceActionSliceMap_neg] at h

/-- **(c-iii) over (S3′-b) and (c-iii-a)**: write `Φ_τ` for the flow-box map of `S` at `τ ∈ J`,
`ι = c_τ` the chart slice map and `T = Ψ_v` on `SliceManifold F τ (dim c)`. Then
`Φ_τ ∘ f = T ∘ ι`, with `Φ_τ` an open embedding, `T` a homeomorphism and an isometry of `d_{g_τ}`
and `ι` an open embedding. So `f` is a homeomorphism `M' → S`, and near every point
`d_{Φ_τ^* g_τ}(f a, f b) = d_{g_τ}(Φ_τ f a, Φ_τ f b) = d_{g_τ}(ι a, ι b) = d_{g^c_τ}(a, b)`; both
`f` and its inverse are then globally `1`-Lipschitz (`riemannianEDistOf_map_le_of_locally_le`). -/
theorem pastSliceActionFlowBoxIsometry_of_children
    (hB : PastSliceActionContinuityStatement'.{u})
    (hiso : PastSliceActionSliceIsometryStatement.{u}) :
    PastSliceActionFlowBoxIsometryStatement.{u} := by
  intro R H hconc htimes yinf hids hcont hlines Ψ hΨ hI hIn hcompat c v τ₀ S hsurv f hfs hfw
    τ hτ hτ' a b
  have hr : ∀ y ∈ S, τ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes
      (y : R.flow.regularPart) := fun y hy => hsurv y hy ⟨hτ, hτ'⟩
  let Φ := SliceManifold.flowBoxMap hI hIn hcompat S τ hr
  let T := pastSliceActionSliceHomeomorph (n := c.dim) hΨ
    (hB R hconc htimes yinf hids hcont hlines Ψ hΨ) hτ' v
  let ι := c.toSliceManifold hτ (n := c.dim) rfl
  have hΦ : Topology.IsOpenEmbedding Φ :=
    SliceManifold.isOpenEmbedding_flowBoxMap hI hIn hcompat S τ hr
  have hι : Topology.IsOpenEmbedding ι := c.isOpenEmbedding_toSliceManifold hτ rfl
  have key : ∀ b, Φ (f b) = T (ι b) := fun b => SliceManifold.ext (Subtype.ext
    ((hfw b τ hτ hτ').trans (coe_pastSliceActionSliceMap hΨ hτ' v (ι b)).symm))
  have hTiso : ∀ x y, riemannianEDistOf (SliceManifold.metric R.flow τ c.dim) (T x) (T y) =
      riemannianEDistOf (SliceManifold.metric R.flow τ c.dim) x y :=
    riemannianEDistOf_pastSliceActionSliceMap hiso R hconc htimes yinf hids hcont hlines Ψ hΨ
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

end RicciFlow.Bamler.Structure
