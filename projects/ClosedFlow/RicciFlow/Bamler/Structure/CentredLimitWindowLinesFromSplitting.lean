/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingChildren
import RicciFlow.Bamler.Structure.WindowLineComponentLeavesProof
import RicciFlow.Bamler.Structure.CalibratedLineIntegralCurveProof

/-! # (α2a′) and (γ1a) from the spacetime splitting `ℛ_{<-1/2} ≅ ℛ' × ℝ²`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
(equation `eq_RR_RR_star_R_n_2`; Theorem 15.50 `Thm_limit_from_strong_splitting`, spacetime
clause line 5343). Units as in `CentredLimitFlatTranslationSliceChildren.lean`.

* `centredLimitWindowGradientLines'_of_spacetimeSplitting`: (α2a′)
  `CentredLimitWindowGradientLinesStatement'` from the splitting node
  `CentredLimitSpacetimeSplittingStatement` and (γ2) `CalibratedLineIntegralCurveStatement`,
  without the Theorem 15.50 premises and without (γ1a), (γ1b).
* `centredWindowLimitLines_of_spacetimeSplitting`: (γ1a) `CentredWindowLimitLinesStatement` from
  the splitting node and the Proposition 16.1 binder `EpsRegCodimTwoDomainStatement` (which (γ1a)
  does not bind; it is proved as `epsRegCodimTwoDomain`).

## Proof of (α2a′)

(1) The splitting along `κ₁ ∘ ψ` gives `ξ`, the tied `y∞` and the action `Ψ`. (2) The reach of
`Lc` and the tie give `yS = y∞` on `S` (`tendsto_nhds_unique`). (3) The line through `x ∈ S` is
`σ ↦ Ψ_{σ e_a}(x)` in the slice `-5/8`: regular, `1`-Lipschitz for `d_t`, calibrated by the
shift clause. It lifts to the `4`-dimensional slice manifold (`exists_sliceManifold_lift`, the
clopen argument of `windowSliceManifoldLine`), `1`-Lipschitz for `d_g`. (4) Each `Ψ_v(x)` is a
window point: the chart clause of the splitting maps the window chart of `x` to a chart whose
times contain `(-3/4, -1/2)` (`mem_windowSlicePoints_of_action`); the range of the line is
preconnected, so it stays in the component `S`. (5) `openSubsetLipschitzLift` gives the bound for
`d_S`. (6) (γ2) turns the line into an integral curve of `∇yS_a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

namespace CentredLimitWindowLinesFromSplitting

open WindowLineComponentLeavesProof

/-- A point of the slice manifold at `-5/8` is a regular point at a time `< -1/2`. -/
theorem mem_pastRegularPart {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (q : SliceManifold R.flow (-5 / 8) 4) :
    ((q : R.flow.regularPart) : R.flow.SpaceTime) ∈ pastRegularPart R.flow := by
  simp only [pastRegularPart, mem_ofPred_eq]
  refine ⟨(q : R.flow.regularPart).2, ?_⟩
  rw [SliceManifold.time_val]
  norm_num

/-- The coordinate line `σ ↦ σ e_a` is `1`-Lipschitz. -/
theorem lipschitzWith_single (a : Fin 2) :
    LipschitzWith 1 fun σ : ℝ => EuclideanSpace.single a σ :=
  LipschitzWith.of_dist_le_mul fun σ σ' => by
    have h : dist (EuclideanSpace.single a σ) (EuclideanSpace.single a σ') = dist σ σ' := by
      simp
    exact h.le.trans_eq (by rw [NNReal.coe_one, one_mul])

/-- **The lift of a regular `1`-Lipschitz curve of the slice `-5/8` through a point of the
`4`-dimensional slice manifold** (the clopen argument of `windowSliceManifoldLine`, for a given
curve): it lifts to a continuous curve of the slice manifold, `1`-Lipschitz for `d_g`. -/
theorem exists_sliceManifold_lift (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (ht : (-5 / 8 : ℝ) ∈ R.times) (x : SliceManifold R.flow (-5 / 8) 4)
    (γ : ℝ → R.flow.Slice ⟨-5 / 8, ht⟩) (hγ0 : γ 0 = SliceManifold.toSlice ht x)
    (hreg : ∀ σ, (⟨⟨-5 / 8, ht⟩, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
    (hlipγ : LipschitzWith 1 γ) :
    ∃ Γ : ℝ → SliceManifold R.flow (-5 / 8) 4, (∀ σ, SliceManifold.toSlice ht (Γ σ) = γ σ) ∧
      Continuous Γ ∧
      ∀ σ σ', riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4) (Γ σ) (Γ σ') ≤
        ENNReal.ofReal |σ - σ'| := by
  let tt : R.times := ⟨-5 / 8, ht⟩
  have hγc : Continuous γ := hlipγ.continuous
  have hacc : ∀ m : ℕ, SliceManifold R.flow (-5 / 8) m → IsLeftAccumulationTime R.times (-5 / 8) :=
    fun _ _ => SliceManifold.isLeftAccumulationTime_of_ne_zero (by norm_num) x
  have e4 := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := 4) ht (hacc 4)
  have hcover : ∀ y : R.flow.Slice tt, (⟨tt, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
      ∃ m, ∃ w : SliceManifold R.flow (-5 / 8) m, SliceManifold.toSlice ht w = y := by
    intro y hy
    obtain ⟨φ, hφ, ⟨b, s, hs⟩, hp⟩ := hy
    have hpt : s = -5 / 8 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hp
    subst hpt
    have hopen : (-5 / 8 : ℝ) ∈ φ.openTimes := ⟨hs, hφ⟩
    obtain ⟨w, hw⟩ := (SliceManifold.mem_range_coe_iff (F := R.flow) (t := -5 / 8)
      (n := φ.dim)).2 ⟨φ, ⟨hopen, rfl⟩, b, hp⟩
    exact ⟨φ.dim, w, (SliceManifold.toSlice_eq_iff ht w y).2 hw⟩
  let G : Set ℝ := γ ⁻¹' range (SliceManifold.toSlice (F := R.flow) (n := 4) ht)
  have hGo : IsOpen G := e4.isOpen_range.preimage hγc
  have hGc : IsOpen Gᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro σ hσ
    obtain ⟨m, w, hw⟩ := hcover (γ σ) (hreg σ)
    have em := SliceManifold.isOpenEmbedding_toSlice (F := R.flow) (n := m) ht (hacc m)
    refine Filter.mem_of_superset
      (hγc.continuousAt.preimage_mem_nhds (em.isOpen_range.mem_nhds ⟨w, hw⟩)) ?_
    rintro τ ⟨w', hw'⟩ ⟨z, hz⟩
    have hm : m = 4 := dim_eq_of_coe_eq w' z
      ((SliceManifold.mk_toSlice ht w').symm.trans (by
        rw [hw', ← hz]
        exact SliceManifold.mk_toSlice ht z))
    subst hm
    exact hσ ⟨w, hw⟩
  have hGuniv : G = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.1 hGc, hGo⟩ ⟨0, ⟨x, hγ0.symm⟩⟩
  have hG : ∀ σ, ∃ w : SliceManifold R.flow (-5 / 8) 4, SliceManifold.toSlice ht w = γ σ :=
    fun σ => show σ ∈ G by rw [hGuniv]; exact mem_univ σ
  choose Γ hΓ using hG
  have hcomp : SliceManifold.toSlice ht ∘ Γ = γ := funext hΓ
  have hΓc : Continuous Γ := e4.isEmbedding.continuous_iff.2 (by rw [hcomp]; exact hγc)
  refine ⟨Γ, hΓ, hΓc, fun σ σ' => ?_⟩
  refine le_ofReal_abs_of_locally_le (γ := Γ)
    (fun z w => riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) 4) z w)
    (fun z w => edist (SliceManifold.toSlice ht z) (SliceManifold.toSlice ht w))
    (fun z w v => riemannianEDistOf_triangle _ z w v) (fun p => ?_) hΓc (fun σ σ' => ?_) σ σ'
  · obtain ⟨V, hV, hVeq⟩ := SliceManifold.exists_mem_nhds_edist_toSlice_eq ht p
    exact ⟨V, hV, fun z hz w hw => (hVeq z hz w hw).ge⟩
  · simp only [hΓ]
    refine (hlipγ.edist_le_mul σ σ').trans_eq ?_
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]

/-- **The action preserves window points** (the chart clause of the splitting): if `x` lies on a
regular chart whose times contain the window `(-3/4, -1/2)`, then so does `Ψ_v(x)`. -/
theorem mem_windowSlicePoints_of_action {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {yinf : Fin 2 → R.flow.SpaceTime → ℝ}
    {Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t}
    (hΨ : IsPastSpacetimeSplitting R.flow yinf Ψ) (ht : (-5 / 8 : ℝ) ∈ R.times)
    {x w : SliceManifold R.flow (-5 / 8) 4} (hx : x ∈ windowSlicePoints R.flow)
    (v : EuclideanSpace ℝ (Fin 2))
    (hw : SliceManifold.toSlice ht w = Ψ ⟨-5 / 8, ht⟩ v (SliceManifold.toSlice ht x)) :
    w ∈ windowSlicePoints R.flow := by
  obtain ⟨c', b, h₁, hJ, hb⟩ := hx
  obtain ⟨c'', f, hsub, hmap, -⟩ := hΨ.chart c' v
  obtain ⟨h₂, he⟩ := hmap b ⟨-5 / 8, h₁⟩ (mem_openTimes_of_window c' hJ) (by norm_num)
  refine ⟨c'', f b, h₂, fun s hs => hsub ⟨⟨hJ hs, mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) hJ)⟩, hs.2⟩, ?_⟩
  rw [he, hb, ← SliceManifold.mk_toSlice ht x, ← SliceManifold.mk_toSlice ht w, hw]
  all_goals rfl

/-- Within-`C` convergence passes to subsequences (file-local copy of
`LimitRowPointsConvergeWithin.comp`). -/
theorem pointsConvergeComp [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s : ℝ} {x : ∀ n, (Z (φ (σ n))).M} {q : R.flow.SpaceTime}
    (hc : CentredLimitPointsConverge C σ (fun _ => s) x q) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    CentredLimitPointsConverge C (σ ∘ κ) (fun _ => s) (fun k => x (κ k)) q := by
  obtain ⟨xs, hxs, hc⟩ := hc
  exact ⟨fun k => xs (κ k), fun k => hxs (κ k),
    MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hκ hc⟩

end CentredLimitWindowLinesFromSplitting

open CentredLimitWindowLinesFromSplitting

/-- **(α2a′) from the spacetime splitting** (Bamler III line 7131). The splitting along
`κ₁ ∘ ψ` gives `ξ`, the tied `y∞` and `Ψ`; the reach gives `yS = y∞` on `S`; the line
`σ ↦ Ψ_{σ e_a}(x)` stays in `S` (window points are preserved by the chart clause), is
`1`-Lipschitz for `d_S` and calibrated, and (γ2) makes it an integral curve of `∇yS_a`. -/
theorem centredLimitWindowGradientLines'_of_spacetimeSplitting
    (hS : CentredLimitSpacetimeSplittingStatement.{u} E)
    (hC : CalibratedLineIntegralCurveStatement.{u}) :
    CentredLimitWindowGradientLinesStatement'.{u} E := by
  intro _ hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim x₀ Lc κ₁ hκ₁ hreach ψ hψ yS hcl
    hgr _ a x
  obtain ⟨ξ, hξ, yinf, Ψ, htie, hΨ⟩ := hS hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    (κ₁ ∘ ψ) (hκ₁.comp hψ)
  have hid : ∀ (x' : windowSliceComponent R.flow x₀) (b : Fin 2), yS b x' =
      yinf b (((x' : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) :
        R.flow.SpaceTime) := by
    intro x' b
    have hr := pointsConvergeComp (hreach x') (hψ.comp hξ)
    have ht' := htie _ (mem_pastRegularPart (x' : SliceManifold R.flow (-5 / 8) 4))
    rw [SliceManifold.time_val] at ht'
    have h1 := ht' _ hr b
    have h2 := (hcl.tendsto_at b x').comp hξ.tendsto_atTop
    exact tendsto_nhds_unique h2 h1
  set xs : SliceManifold R.flow (-5 / 8) 4 := (x : SliceManifold R.flow (-5 / 8) 4)
  have ht : (-5 / 8 : ℝ) ∈ R.times := by
    rw [← xs.time_val]
    exact Subtype.property _
  have hq : (⟨⟨-5 / 8, ht⟩, SliceManifold.toSlice ht xs⟩ : R.flow.SpaceTime) ∈
      pastRegularPart R.flow := by
    rw [SliceManifold.mk_toSlice ht xs]
    exact mem_pastRegularPart xs
  have h0 : Ψ ⟨-5 / 8, ht⟩ (EuclideanSpace.single a (0 : ℝ)) (SliceManifold.toSlice ht xs) =
      SliceManifold.toSlice ht xs := by
    rw [show EuclideanSpace.single a (0 : ℝ) = 0 by simp]
    exact hΨ.zero _ hq
  have hlip : LipschitzWith 1 fun σ : ℝ =>
      Ψ ⟨-5 / 8, ht⟩ (EuclideanSpace.single a σ) (SliceManifold.toSlice ht xs) := by
    have := (hΨ.lipschitz _ hq).comp (lipschitzWith_single a)
    rwa [mul_one] at this
  obtain ⟨Γ, hΓ, hΓc, hΓlip⟩ := exists_sliceManifold_lift R ht xs
    (fun σ => Ψ ⟨-5 / 8, ht⟩ (EuclideanSpace.single a σ) (SliceManifold.toSlice ht xs)) h0
    (fun σ => hΨ.regular _ hq (EuclideanSpace.single a σ)) hlip
  have hΓ0 : Γ 0 = xs := SliceManifold.injective_toSlice ht ((hΓ 0).trans h0)
  have hxw : xs ∈ windowSlicePoints R.flow := windowSliceComponent_subset R.flow x₀ x.2
  have hwin : ∀ σ, Γ σ ∈ windowSlicePoints R.flow := fun σ =>
    mem_windowSlicePoints_of_action hΨ ht hxw _ (hΓ σ)
  have hsub : range Γ ⊆ connectedComponentIn (windowSlicePoints R.flow) x₀ := by
    have h' := (isPreconnected_range hΓc).subset_connectedComponentIn
      (x := xs) ⟨0, hΓ0⟩ (range_subset_iff.2 hwin)
    rwa [← connectedComponentIn_eq x.2] at h'
  have hcal : ∀ σ, yinf a ((Γ σ : R.flow.regularPart) : R.flow.SpaceTime) =
      yinf a ((Γ 0 : R.flow.regularPart) : R.flow.SpaceTime) + σ := by
    intro σ
    rw [hΓ0, ← SliceManifold.mk_toSlice ht (Γ σ), hΓ σ, ← SliceManifold.mk_toSlice ht xs]
    have h2 : (EuclideanSpace.single a σ : EuclideanSpace ℝ (Fin 2)) a = σ := by
      simp
    exact (hΨ.shift _ hq (EuclideanSpace.single a σ) a).trans (by rw [h2])
  let γ : ℝ → windowSliceComponent R.flow x₀ := fun σ => ⟨Γ σ, hsub ⟨σ, rfl⟩⟩
  have hγc : Continuous γ := hΓc.subtype_mk _
  have hγL := openSubsetLipschitzLift 4 (SliceManifold R.flow (-5 / 8) 4)
    (SliceManifold.metric R.flow (-5 / 8) 4) (windowSliceComponent R.flow x₀) γ hγc hΓlip
  refine ⟨γ, Subtype.ext hΓ0, hC 4 _ (windowSliceMetric R.flow x₀) (yS a) (hcl.1 a)
    (fun x' => by simpa using hgr a a x') γ hγc hγL fun σ => ?_⟩
  rw [hid, hid]
  exact hcal σ

/-- **(γ1a) from the spacetime splitting.** The tie restricts from `ℛ_{<-1/2}` to the slice
manifold at `-5/8`, the identities restrict from `(-∞, -1/2)` to the window, and the slice line
through `x` is `σ ↦ Ψ_{σ e_l}(x)`. The Theorem 15.50 premises of (γ1a) are not used; the
Proposition 16.1 binder of the splitting node is supplied as `hP` (proved:
`epsRegCodimTwoDomain`). -/
theorem centredWindowLimitLines_of_spacetimeSplitting
    (hS : CentredLimitSpacetimeSplittingStatement.{u} E)
    (hP : EpsRegCodimTwoDomainStatement.{u} E) :
    CentredWindowLimitLinesStatement.{u} E := by
  intro _ _ _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  obtain ⟨ξ, hξ, yinf, Ψ, htie, hΨ⟩ := hS hP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    κ₁ hκ₁
  refine ⟨ξ, hξ, yinf, fun x => ?_, fun c s hs hw => hΨ.identities.1 c s hs hw.2,
    fun c s hs hw => hΨ.identities.2 c s hs hw.2, ?_⟩
  · have ht' := htie _ (mem_pastRegularPart x)
    rwa [SliceManifold.time_val] at ht'
  · intro t ht x hx l
    have hq : (⟨t, x⟩ : R.flow.SpaceTime) ∈ pastRegularPart R.flow := by
      simp only [pastRegularPart, mem_ofPred_eq]
      exact ⟨hx, ht.2⟩
    have hlip : LipschitzWith 1 fun σ : ℝ => Ψ t (EuclideanSpace.single l σ) x := by
      have := (hΨ.lipschitz _ hq).comp (lipschitzWith_single l)
      rwa [mul_one] at this
    refine ⟨fun σ => Ψ t (EuclideanSpace.single l σ) x, ?_,
      fun σ => hΨ.regular _ hq (EuclideanSpace.single l σ), hlip, fun σ => ?_⟩
    · change Ψ t (EuclideanSpace.single l (0 : ℝ)) x = x
      rw [show EuclideanSpace.single l (0 : ℝ) = 0 by simp]
      exact hΨ.zero _ hq
    · have h2 : (EuclideanSpace.single l σ : EuclideanSpace ℝ (Fin 2)) l = σ := by
        simp
      exact (hΨ.shift _ hq (EuclideanSpace.single l σ) l).trans (by rw [h2])

end RicciFlow.Bamler.Structure
