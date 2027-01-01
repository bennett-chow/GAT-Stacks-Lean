/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCoreLocal
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas

/-! # The local maps of one atlas member into the rows

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21), in atlas form (`ConvergenceChart`).

For a subsequence `τ` of the window sequence and an atlas member `K` of the window family along
`τ`, stage `k` of `K` is a regular chart of the window of row `Z (φ (τ k + M))`, whose slices are
subtypes of the row manifold. This file defines

* `lrglDom U`: the points of the space-time of `R` at window times whose window point lies in
  `U` (for `U` the image of `K.lim`, the open set `W_K`);
* `lrglMap K k`: the local map `ψ^K_k : X^∞ → M_{φ(τ k + M)}`,
  `ψ^K_k(φ_∞(p, t)) = φ_k(toCarrier_k p, t)`, read in the row manifold, and the pole off `W_K`;

and proves that `lrglDom U` is open for open `U` (`isOpen_lrglDom`) and that the local maps are
eventually injective on same-time pairs (`lrglMap_eventually_injective`).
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
variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
  (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)

/-- **The window domain of a set of window points**: the points of the space-time of `R` at
window times `Ioo a 0` whose window point lies in `U`. -/
def lrglDom (U : Set (limitRowWindow Z φ R M a none).flow.SpaceTime) : Set R.flow.SpaceTime :=
  {x | ∃ hsw : (x.time : ℝ) ∈ Ioo a 0, limitRowWindowPoint Z φ R M a x.time.2 hsw x.point ∈ U}

variable {Z φ R M a}

/-- `lrglDom U` is open for open `U` (as for `isOpen_limitRowStar`). -/
theorem isOpen_lrglDom (hR : R.times = Iic 0)
    {U : Set (limitRowWindow Z φ R M a none).flow.SpaceTime} (hU : IsOpen U) :
    IsOpen (lrglDom Z φ R M a U) := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  set J : Set ℝ := (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times with hJdef
  have hJ : ∀ t : J, IsLeftAccumulationTime J t := by
    intro t
    have hJc : J.OrdConnected :=
      (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJc t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  set e := R.flow.restrictSpaceTimeHomeomorph (inter_subset_right : J ⊆ R.times) hJ
  have hO : IsOpen {x : R.flow.SpaceTime | (x.time : ℝ) ∈ J} := by
    have he : {x : R.flow.SpaceTime | (x.time : ℝ) ∈ J} =
        (fun x : R.flow.SpaceTime => (x.time : ℝ)) ⁻¹' Ioo a 0 := by
      ext x
      exact ⟨fun h => h.1.2, fun h => ⟨⟨(show (x.time : ℝ) < 0 from h.2).le, h⟩, x.time.2⟩⟩
    rw [he]
    exact isOpen_Ioo.preimage R.flow.continuous_time
  have hset : lrglDom Z φ R M a U = Subtype.val '' (e.symm ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨hsw, hx⟩
      exact ⟨⟨x, ⟨⟨hsw.2.le, hsw⟩, x.time.2⟩⟩, hx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hys, rfl⟩
      exact ⟨hy.1.2, hys⟩
  rw [hset]
  exact hO.isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage e.symm.continuous)

variable {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
  (Iic (0 : ℝ))} {τ : ℕ → ℕ}

/-- The domain `W_K` of an atlas member: `lrglDom` of the image of its limit chart. -/
abbrev lrglChartDom (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
    ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0)) :
    Set R.flow.SpaceTime :=
  lrglDom Z φ R M a (range K.lim.toSpaceTime)

open scoped Classical in
/-- **The local map of an atlas member into row `φ (τ k + M)`**: `ψ^K_k(φ_∞(p, t)) =
φ_k(toCarrier_k p, t)`, read in the row manifold through the support subtype, and the pole off
`W_K` or off the stage chart times. -/
def lrglMap (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
    ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    (k : ℕ) (x : R.flow.SpaceTime) : (Z (φ (τ k + M))).M :=
  if h : x ∈ lrglChartDom K then
    if ht : ((Classical.choose h.choose_spec).2 : ℝ) ∈ (K.chart k).times then
      ((K.chart k).slice ⟨_, ht⟩ (K.toCarrier k (Classical.choose h.choose_spec).1)).val
    else (Z (φ (τ k + M))).p
  else (Z (φ (τ k + M))).p

/-- **The local map at a chart point**: on `W_K`, at stage times containing the chart time,
`ψ^K_k(x)` is the stage point of any chart preimage of the window point of `x`. -/
theorem lrglMap_eq (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
    ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0))
    (k : ℕ) {x : R.flow.SpaceTime} (hx : x ∈ lrglChartDom K) (q : K.lim.Carrier × K.lim.times)
    (hq : K.lim.toSpaceTime q = limitRowWindowPoint Z φ R M a x.time.2 hx.choose x.point)
    (ht : (q.2 : ℝ) ∈ (K.chart k).times) :
    lrglMap K k x = ((K.chart k).slice ⟨_, ht⟩ (K.toCarrier k q.1)).val := by
  classical
  have hc : Classical.choose hx.choose_spec = q :=
    K.lim.injective_toSpaceTime ((Classical.choose_spec hx.choose_spec).trans hq.symm)
  have key : ∀ q' : K.lim.Carrier × K.lim.times, q' = q →
      (if ht' : (q'.2 : ℝ) ∈ (K.chart k).times then
        ((K.chart k).slice ⟨_, ht'⟩ (K.toCarrier k q'.1)).val
      else (Z (φ (τ k + M))).p) = ((K.chart k).slice ⟨_, ht⟩ (K.toCarrier k q.1)).val := by
    rintro q' rfl
    exact dite_eq_left ht
  rw [lrglMap, dite_eq_left hx]
  exact key _ hc

/-- **Eventual injectivity of the local maps on same-time pairs**: for large `k`, the
time-preserving map `x ↦ (ψ^K_k x, T_k + t(x))` is injective on `W_K`. -/
theorem lrglMap_eventually_injective
    (K : ConvergenceChart (fun o => limitRowWindow Z φ R M a (o.map τ))
      ((limitRowWindowCorrespondence Z φ R C M a).reindex (Option.map τ)) (∅ ∩ Ioo a 0)) :
    ∀ᶠ k in atTop, ∀ x ∈ lrglChartDom K, ∀ y ∈ lrglChartDom K, (x.time : ℝ) = y.time →
      lrglMap K k x = lrglMap K k y → x = y := by
  filter_upwards [K.eventually_embedding] with k hk
  obtain ⟨hsub, hinj, -⟩ := hk
  intro x hx y hy hxy hmap
  obtain ⟨qx, hqx⟩ := hx.choose_spec
  obtain ⟨qy, hqy⟩ := hy.choose_spec
  have hx' := lrglMap_eq K k hx qx hqx (hsub qx.2.2)
  have hy' := lrglMap_eq K k hy qy hqy (hsub qy.2.2)
  rw [hx', hy'] at hmap
  have htx : (qx.2 : ℝ) = x.time := congrArg (fun z => (z.time : ℝ)) hqx
  have hty : (qy.2 : ℝ) = y.time := congrArg (fun z => (z.time : ℝ)) hqy
  obtain ⟨px, tx⟩ := qx
  obtain ⟨py, ty⟩ := qy
  obtain rfl : tx = ty := Subtype.ext (htx.trans (hxy.trans hty.symm))
  have hs := Subtype.val_injective hmap
  have hc := hinj ((K.chart k).injective_slice _ hs)
  subst hc
  have hw := hqx.symm.trans hqy
  obtain ⟨⟨t1, h1⟩, p1⟩ := x
  obtain ⟨⟨t2, h2⟩, p2⟩ := y
  obtain rfl : t1 = t2 := hxy
  obtain rfl := eq_of_heq (SpaceTime.mk.inj hw).2
  rfl

end RicciFlow.Bamler.Structure
