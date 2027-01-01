/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSegmentStepGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberClosedGenSplit

/-! # (ST-b) of (SL-1-Gen), proved: chart transport moves lifts by at most the chart distance

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143 (`F_τ` is a local isometry). Target: (ST-b) `WindowChartLiftDisplacementStatementGen n`
(`CentredWindowLevelSegmentStepGenSplit.lean`), job J402. Proved here for every `n`:
`windowChartLiftDisplacementGen`.

## Proof

* `c'.dim = n` (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`, `c'(b, -1/2) = c(qs, -1/2)`).
* `g'(τ) = g'(-1/2)` on `c'`: `Rm = 0`, hence `Ric = 0`, on `[τ, -1/2)` (`hRm`), and the Ricci flow
  equation makes `t ↦ g'(t)` constant on `[τ, -1/2]` (`liftDisplacementGen_metric_const`, a copy of
  the private `windowStepGen_metric_const` with a general left end).
* Let `U'`, `U` be the local-isometry neighbourhoods (`RegularChart.localIsometry`) of `b` for
  `c'` at `-1/2` and of `qs` for `c` at `-1/2`. The set of `b''` in `interior U'` whose time-`-1/2`
  point lies in the open set `c(interior U × c.times)` (open embedding) is a neighbourhood of `b`;
  a Riemannian `g'(τ)`-ball of radius `ε` lies in it (`exists_riemannianBallOf_subset_of_mem_nhds`).
* For `b''` in the ball, `c'(b'', -1/2) = c(q'', -1/2)` with `q'' ∈ U`, so
  `d_{g(-1/2)}(qs, q'') = d_{-1/2}(c(qs), c(q'')) = d_{-1/2}(c'(b), c'(b'')) = d_{g'(-1/2)}(b, b'')
  = d_{g'(τ)}(b, b'') < ∞`, and finite distance puts `q''` in the component of `qs`.

No use of `hLim`, CSR, curvature decay, `hstar`, `NashRowOriginalRadius*`, A-Gen, M-Gen.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

section Generic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A metric with `Rm = 0` at `x` has `Ric = 0` at `x` (copy of the private
`windowStepGen_ricci_eq_zero`, `CentredLimitWindowFiberClosedGenSplit.lean`). -/
theorem liftDisplacementGen_ricci_eq_zero [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (x : M) (hRm : metricRm04At g x = 0)
    (v w : TangentSpace I x) : ricciTensor (I := I) g x v w = 0 := by
  have hvv : ∀ v : TangentSpace I x, ricciTensor (I := I) g x v v = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp
    let : Nontrivial E' := ⟨⟨v, 0, hv⟩⟩
    let : NeZero (Module.finrank ℝ E') := ⟨(Module.finrank_pos (R := ℝ) (M := E')).ne'⟩
    have hvpos : 0 < g.inner x v v := g.pos x v hv
    obtain ⟨e, hON, hperp⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_perp_pos (I := I) g x v hvpos
    rw [← DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricci_eq_sum_perp
      (I := I) g x v hvpos e hON hperp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [g.symm x, ← DifferentialGeometry.rm04_eq_inner_riem]
    simp [metricRm04StandardAt, hRm]
  have hpol := hvv (v + w)
  simp only [map_add, FunLike.coe_add, Pi.add_apply] at hpol
  rw [hvv v, hvv w, ricciTensor_symm g x w v] at hpol
  linarith

/-- A Ricci flow with `Ric = 0` on `[a, b)` has the same metric at `a` and `b` (copy of the
private `windowStepGen_metric_const`, `CentredLimitWindowFiberClosedGenSplit.lean`). -/
theorem liftDisplacementGen_metric_const (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hric : ∀ s ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      ricciTensor (I := I) (g s) x v w = 0)
    (x : M) (v w : TangentSpace I x) : (g a).inner x v w = (g b).inner x v w := by
  have hcont : ContinuousOn (fun r => (g r).inner x v w) (Icc a b) := fun t ht =>
    ((hg.equation t (hJ ht) x v w).continuousWithinAt).mono hJ
  have hder : ∀ t ∈ Ico a b, HasDerivWithinAt (fun r => (g r).inner x v w) 0 (Ici t) t := by
    intro t ht
    have h := hg.equation t (hJ (Ico_subset_Icc_self ht)) x v w
    rw [hric t ht x v w, mul_zero] at h
    refine h.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Icc_mem_nhdsGE ht.2) fun r hr => hJ ⟨ht.1.trans hr.1, hr.2⟩
  exact (constant_of_has_deriv_right_zero hcont hder b (right_mem_Icc.2 hab)).symm

end Generic

/-- **(ST-b) of (SL-1-Gen), proved** (Bamler III lines 7137–7143): a chart `c'` over
`[τ, -1/2]` whose time-`(-1/2)` point at `b` is `c(qs, -1/2)` moves lifts by at most the
`g'(τ)`-distance. -/
theorem windowChartLiftDisplacementGen (n : ℕ) :
    WindowChartLiftDisplacementStatementGen.{u} n := by
  intro R hRm c hq hcd τ hτ c' b _hτ' h₁ hI qs hbase
  have hd : c'.dim = n :=
    (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c' c h₁ hq hbase).trans hcd
  have hIcc : Icc τ (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le hτ.le]
    exact hI
  have hmeq : c'.metric τ = c'.metric (-1 / 2) :=
    SmoothRiemannianMetric.ext_inner fun x v w =>
      liftDisplacementGen_metric_const c'.metric c'.isRicciFlowOn hτ.le hIcc
        (fun s hs y v w => liftDisplacementGen_ricci_eq_zero _ y
          (hRm c' s (hIcc (Ico_subset_Icc_self hs)) hs.2 hd y) v w) x v w
  -- the local-isometry neighbourhoods at `-1/2`
  obtain ⟨U', hU', hU'iso⟩ := c'.localIsometry ⟨-1 / 2, h₁⟩ b
  obtain ⟨U, hU, hUiso⟩ := c.localIsometry ⟨-1 / 2, hq⟩ qs
  have hO : IsOpen (c.toSpaceTime '' (interior U ×ˢ univ)) :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _ (isOpen_interior.prod isOpen_univ)
  have hcont : Continuous fun b'' : c'.Carrier => c'.toSpaceTime (b'', ⟨-1 / 2, h₁⟩) :=
    c'.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hW : interior U' ∩ (fun b'' : c'.Carrier => c'.toSpaceTime (b'', ⟨-1 / 2, h₁⟩)) ⁻¹'
      (c.toSpaceTime '' (interior U ×ˢ univ)) ∈ 𝓝 b :=
    inter_mem (interior_mem_nhds.2 hU') ((hO.preimage hcont).mem_nhds
      ⟨(qs, ⟨-1 / 2, hq⟩), ⟨mem_interior_iff_mem_nhds.2 hU, mem_univ _⟩, hbase.symm⟩)
  obtain ⟨r, hr, hball⟩ := exists_riemannianBallOf_subset_of_mem_nhds (c'.metric τ) b hW
  refine ⟨r, hr, fun b'' hb'' => ?_⟩
  obtain ⟨hb''U', ⟨q'', t⟩, ⟨hq''U, -⟩, heq⟩ := hball hb''
  have ht : t = ⟨-1 / 2, hq⟩ := Subtype.ext (by
    simpa using congrArg (fun w : R.flow.SpaceTime => (w.time : ℝ)) heq)
  subst ht
  have hs0 : c'.slice ⟨-1 / 2, h₁⟩ b = c.slice ⟨-1 / 2, hq⟩ qs :=
    (c'.eq_slice_of_toSpaceTime_eq (t := ⟨-1 / 2, h₁⟩) (y := c.slice ⟨-1 / 2, hq⟩ qs) hbase).2
  have hs1 : c'.slice ⟨-1 / 2, h₁⟩ b'' = c.slice ⟨-1 / 2, hq⟩ q'' :=
    (c'.eq_slice_of_toSpaceTime_eq (t := ⟨-1 / 2, h₁⟩) (y := c.slice ⟨-1 / 2, hq⟩ q'')
      heq.symm).2
  have hdist : riemannianEDistOf (c.metric (-1 / 2)) qs q'' =
      riemannianEDistOf (c'.metric τ) b b'' := by
    rw [hmeq, ← hUiso qs (mem_of_mem_nhds hU) q'' (interior_subset hq''U),
      ← hU'iso b (mem_of_mem_nhds hU') b'' (interior_subset hb''U'), hs0, hs1]
  refine ⟨q'', heq.symm, ?_, hdist.le⟩
  exact mem_connectedComponent_of_riemannianEDistOf_lt_top _
    (hdist ▸ hb''.trans ENNReal.ofReal_lt_top)

end RicciFlow.Bamler.Structure
