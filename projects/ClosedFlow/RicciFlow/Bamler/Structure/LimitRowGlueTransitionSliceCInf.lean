/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionRegularPiece
import RicciFlow.Bamler.Structure.LimitRowGlueCenterSliceMetric
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Analysis.Calculus.IsometryCInfConvergence

/-! # `C^∞` convergence of the slice reads of the transitions, over the isometry bootstrap

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a)); Hamilton 1995, §4.

`limitRowGlueTransitionSliceCInf_of_isometry` proves `LimitRowGlueTransitionSliceCInfStatement E`
from the generic Euclidean statement `IsometryCInfConvergenceStatement`
(`RicciFlow/Analysis/Calculus/IsometryCInfConvergence.lean`), and
`limitRowGlueTransitionSliceCInf_of_isometryBounds` proves it over the single generic child
`IsometryDerivBoundsStatement` (eventual derivative bounds for the isometries, the Christoffel
bootstrap), via `isometryCInfConvergence_of_bounds` (Arzelà–Ascoli). Fix a chart time `s` and
a chart `c'`; write `x(z) = c(c'⁻¹ z, s)`, `U` for the coordinates with `x(z) ∈ W_α ∩ W_β`
and `V ⊇ U` for those with `x(z) ∈ W_α`. The data of the generic statement are:

* `f_k`: the slice reads of `τ_k`;
* `a_k`, `b_k`: the coordinate metrics `rowSliceMetricCoord` of `ψ^α_k`, `ψ^β_k` at time
  `T_k + s`, and `m`: the coordinate metric of `g^∞_s` (`sliceMetricCoord`).

Convergence of `a_k`, `b_k` is `slice_metric`; their eventual smoothness comes from
`eventually_slice_smooth` (`lrgtsc_smooth`); `m` is smooth and positive definite in an atlas
chart. On a compact `K ⊆ U`, for large `k`, `τ_k` maps the slice points over `K` to slice points
over `c'.source` whose coordinates are `ε`-close (`tendsto`, `map_time`; `lrgtsc_honest`), so the
read is honest and `ψ^α_k(x(f_k z)) = ψ^β_k(x z)` (`map_eq`). This gives the `C⁰` convergence
and, by the chain rule `rowSliceMetricCoord_eq_comp` near each point, the isometry equation.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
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

section Atlas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **Smooth slice composites near a compact set.** For a compact set `K` of chart coordinates
whose slice points lie in `W_γ`, there is an open `O ⊇ K` on which `ψ^γ_k ∘ c(c'⁻¹ ·, s)` is
smooth for large `k` (`eventually_slice_smooth` on a compact thickening). -/
theorem lrgtsc_smooth (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (γ : A.ι)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {K : Set (EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact K) (hKt : K ⊆ c'.target)
    (hKd : ∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom γ) :
    ∃ O : Set (EuclideanSpace ℝ (Fin c.dim)), IsOpen O ∧ K ⊆ O ∧ ∀ᶠ k in atTop,
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
        ((fun y => A.map γ k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm) O := by
  set x : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩) with hxdef
  have hxc : ContinuousOn x c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  set S : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ x ⁻¹' A.dom γ with hSdef
  have hSo : IsOpen S := hxc.isOpen_inter_preimage c'.open_target (A.dom_open γ)
  have hKS : K ⊆ S := fun z hz => ⟨hKt hz, hKd z hz⟩
  obtain ⟨δ, hδ, hδS⟩ := hK.exists_cthickening_subset_open hSo hKS
  have hLc : IsCompact (x '' cthickening δ K) :=
    hK.cthickening.image_of_continuousOn (hxc.mono fun z hz => (hδS hz).1)
  have hLW : x '' cthickening δ K ⊆ A.dom γ := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hδS hz).2
  refine ⟨thickening δ K, isOpen_thickening, self_subset_thickening hδ K, ?_⟩
  filter_upwards [A.eventually_slice_smooth γ _ hLc hLW] with k hk
  refine (hk c s hs).comp ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas hc')).mono
      fun z hz => (hδS (thickening_subset_cthickening δ _ hz)).1) ?_
  intro z hz
  exact ⟨z, thickening_subset_cthickening δ _ hz, rfl⟩

/-- **Honest slice reads of the transitions.** On a compact set `K` of chart coordinates whose
slice points lie in `W_α ∩ W_β`, for large `k` the slice read `f_k` of `τ_k` is `ε`-close to the
identity and `ψ^α_k(c(c'⁻¹(f_k z), s)) = ψ^β_k(c(c'⁻¹ z, s))`. -/
theorem lrgtsc_honest (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    {α β : A.ι} {τ : ℕ → R.flow.SpaceTime → R.flow.SpaceTime}
    (h0 : LimitRowGlueTransitionC0 A α β τ) (c : R.flow.RegularChart) {s : ℝ}
    (hs : s ∈ c.times) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {K : Set (EuclideanSpace ℝ (Fin c.dim))} (hK : IsCompact K) (hKt : K ⊆ c'.target)
    (hKd : ∀ z ∈ K, c.toSpaceTime (c'.symm z, ⟨s, hs⟩) ∈ A.dom α ∩ A.dom β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z ∈ K, dist (lrgcRead (τ k) c c' (s, z)) z < ε ∧
      A.map α k (c.toSpaceTime (c'.symm (lrgcRead (τ k) c c' (s, z)), ⟨s, hs⟩)) =
        A.map β k (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)) := by
  set x : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩) with hxdef
  have hxc : ContinuousOn x c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  have hloc : ∀ z ∈ K, ∃ W ∈ 𝓝 z, ∀ᶠ k in atTop, ∀ w ∈ W, ∃ y ∈ c'.source,
      τ k (x w) = c.toSpaceTime (y, ⟨s, hs⟩) ∧ dist (c' y) w < ε := by
    intro z hz
    set N0 : Set R.flow.SpaceTime :=
      c.toSpaceTime '' ((c'.source ∩ c' ⁻¹' ball z (ε / 2)) ×ˢ univ) with hN0def
    have hN0o : IsOpen N0 := c.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((c'.isOpen_inter_preimage isOpen_ball).prod isOpen_univ)
    have hxz : x z ∈ N0 := by
      refine ⟨(c'.symm z, ⟨s, hs⟩), ⟨⟨c'.map_target (hKt hz), ?_⟩, trivial⟩, rfl⟩
      rw [mem_preimage, c'.right_inv (hKt hz)]
      exact mem_ball_self (by positivity)
    obtain ⟨N', hN', hk⟩ := h0.2.2 (x z) (hKd z hz) N0 (hN0o.mem_nhds hxz)
    have hW : x ⁻¹' N' ∩ ball z (ε / 2) ∈ 𝓝 z :=
      inter_mem ((hxc.continuousAt (c'.open_target.mem_nhds (hKt hz))).preimage_mem_nhds hN')
        (ball_mem_nhds z (by positivity))
    refine ⟨_, hW, ?_⟩
    filter_upwards [hk] with k hk w hw
    obtain ⟨⟨y, t'⟩, ⟨⟨hy, hyb⟩, -⟩, hyt⟩ := hk (x w) hw.1
    have ht : t' = ⟨s, hs⟩ := by
      apply Subtype.ext
      have h1 := congrArg (fun q : R.flow.SpaceTime => (q.time : ℝ)) hyt
      simp only [RegularChart.toSpaceTime_time] at h1
      rw [h1, h0.1]
      rfl
    subst ht
    refine ⟨y, hy, hyt.symm, ?_⟩
    have hyb' : dist (c' y) z < ε / 2 := hyb
    have hwz : dist z w < ε / 2 := by
      rw [dist_comm]
      exact hw.2
    calc dist (c' y) w ≤ dist (c' y) z + dist z w := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hyb' hwz
      _ = ε := add_halves ε
  choose! W hW hkW using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover W hW
  have hXc : IsCompact (x '' K) := hK.image_of_continuousOn (hxc.mono hKt)
  have hXW : x '' K ⊆ A.dom α ∩ A.dom β := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKd z hz
  obtain ⟨K', -, -, hK'⟩ := h0.2.1 _ hXc hXW
  filter_upwards [(eventually_all_finset t).2 fun z hz => hkW z (htK z hz), hK'] with k hk hk' z hz
  obtain ⟨z0, hz0, hzz⟩ := mem_iUnion₂.1 (hcov hz)
  obtain ⟨y, hy, hyt, hyd⟩ := hk z0 hz0 z hzz
  have hread : lrgcRead (τ k) c c' (s, z) = c' y := lrgcRead_eq_of_eq _ c c' hs hyt
  refine ⟨hread ▸ hyd, ?_⟩
  rw [hread, c'.left_inv hy, ← hyt]
  exact (hk' (x z) ⟨z, hz, rfl⟩).2

end Atlas

variable (E) in
/-- **`C^∞` convergence of the slice reads of the transitions over the isometry bootstrap**
(`LimitRowGlueTransitionSliceCInfStatement E`, over `IsometryCInfConvergenceStatement`). See the
module docstring. -/
theorem limitRowGlueTransitionSliceCInf_of_isometry
    (hiso : RicciFlow.Analysis.IsometryCInfConvergenceStatement) :
    LimitRowGlueTransitionSliceCInfStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A α β τ h0 hsm c s hs c' hc'
  set x : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime :=
    fun z => c.toSpaceTime (c'.symm z, ⟨s, hs⟩) with hxdef
  have hxc : ContinuousOn x c'.target :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      (c'.continuousOn_symm.prodMk continuousOn_const)
  set V : Set (EuclideanSpace ℝ (Fin c.dim)) := c'.target ∩ x ⁻¹' A.dom α with hVdef
  have hVo : IsOpen V := hxc.isOpen_inter_preimage c'.open_target (A.dom_open α)
  have hUo : IsOpen {z | z ∈ c'.target ∧ x z ∈ A.dom α ∩ A.dom β} :=
    hxc.isOpen_inter_preimage c'.open_target ((A.dom_open α).inter (A.dom_open β))
  refine hiso c.dim _ V (fun k w => lrgcRead (τ k) c c' (s, w))
    (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
      (fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
    (fun k => rowSliceMetricCoord ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
      (fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩))) c')
    (sliceMetricCoord (c.metric s) c') hUo hVo (fun z hz => ⟨hz.1, hz.2.1⟩)
    ((sliceMetricCoord_contDiffOn (c.metric s) hc').mono
      (prod_mono (fun z hz => hz.1) subset_rfl))
    (fun z hz v hv => sliceMetricCoord_pos (c.metric s) hc' hz.1 hv) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z
    exact ⟨((c.metric s).inner (c'.symm z)).bilinearComp
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z),
      fun v w => rfl⟩
  · intro k z
    exact ⟨(((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
      (A.map α k (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)))).bilinearComp
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) ((fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm)
        z)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) ((fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm)
        z), fun v w => rfl⟩
  · intro k z
    exact ⟨(((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
      (A.map β k (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)))).bilinearComp
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) ((fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm)
        z)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) ((fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩))) ∘ c'.symm)
        z), fun v w => rfl⟩
  · intro K hKV hK p
    exact A.slice_metric α c s hs c' hc' K (fun z hz => (hKV hz).1) hK (fun z hz => (hKV hz).2) p
  · intro K hKU hK p
    exact A.slice_metric β c s hs c' hc' K (fun z hz => (hKU hz).1) hK
      (fun z hz => (hKU hz).2.2) p
  · intro K hKV hK
    obtain ⟨O, hO, hKO, hev⟩ :=
      lrgtsc_smooth A α c hs hc' hK (fun z hz => (hKV hz).1) (fun z hz => (hKV hz).2)
    filter_upwards [hev] with k hk z hz v w
    exact (rowSliceMetricCoord_contDiffOn _ _ c' hO hk).contDiffAt
      ((hO.prod isOpen_univ).mem_nhds ⟨hKO hz, trivial⟩)
  · intro K hKU hK
    obtain ⟨O, hO, hKO, hev⟩ :=
      lrgtsc_smooth A β c hs hc' hK (fun z hz => (hKU hz).1) (fun z hz => (hKU hz).2.2)
    filter_upwards [hev] with k hk z hz v w
    exact (rowSliceMetricCoord_contDiffOn _ _ c' hO hk).contDiffAt
      ((hO.prod isOpen_univ).mem_nhds ⟨hKO hz, trivial⟩)
  · intro K hKU hK
    obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hUo hKU
    have hK₁ : IsCompact (cthickening r K) := hK.cthickening
    have hhon := lrgtsc_honest A h0 c hs c' hK₁ (fun z hz => (hrU hz).1)
      (fun z hz => (hrU hz).2) hr
    obtain ⟨O, hO, hK₁O, hevα⟩ := lrgtsc_smooth A α c hs hc' hK₁ (fun z hz => (hrU hz).1)
      (fun z hz => (hrU hz).2.1)
    have hsmK := hsm c s hs c' hc' K hK (fun z hz => (hKU hz).1) (fun z hz => (hKU hz).2)
    filter_upwards [hhon, hevα, hsmK] with k hk1 hk2 hk3 z hz
    refine ⟨hk3 z hz, fun v w => ?_⟩
    have hzK₁ : z ∈ cthickening r K := self_subset_cthickening K hz
    have hfz : lrgcRead (τ k) c c' (s, z) ∈ cthickening r K :=
      mem_cthickening_of_dist_le _ z r K hz (hk1 z hzK₁).1.le
    have hidz : ∀ᶠ z' in 𝓝 z, A.map β k (c.toSpaceTime (c'.symm z', ⟨s, hs⟩)) =
        A.map α k (c.toSpaceTime (c'.symm (lrgcRead (τ k) c c' (s, z')), ⟨s, hs⟩)) := by
      filter_upwards [ball_mem_nhds z hr] with z' hz'
      exact ((hk1 z' (mem_cthickening_of_dist_le z' z r K hz (mem_ball.1 hz').le)).2).symm
    exact rowSliceMetricCoord_eq_comp
      ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s))
      (fun y => A.map β k (c.toSpaceTime (y, ⟨s, hs⟩)))
      (fun y => A.map α k (c.toSpaceTime (y, ⟨s, hs⟩))) c'
      (fun w => lrgcRead (τ k) c c' (s, w)) v w hidz
      (((hk2 _ (hK₁O hfz)).contMDiffAt (hO.mem_nhds (hK₁O hfz))).mdifferentiableAt (by simp))
      ((hk3 z hz).differentiableAt (by simp))
  · intro K hKU hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [lrgtsc_honest A h0 c hs c' hK (fun z hz => (hKU hz).1)
      (fun z hz => (hKU hz).2) hε] with k hk z hz
    rw [dist_comm]
    exact (hk z hz).1

variable (E) in
/-- **`C^∞` convergence of the slice reads of the transitions over the derivative bounds**
(`LimitRowGlueTransitionSliceCInfStatement E`, over the generic child
`IsometryDerivBoundsStatement`; Arzelà–Ascoli is `isometryCInfConvergence_of_bounds`). -/
theorem limitRowGlueTransitionSliceCInf_of_isometryBounds
    (hb : RicciFlow.Analysis.IsometryDerivBoundsStatement) :
    LimitRowGlueTransitionSliceCInfStatement.{u} E :=
  limitRowGlueTransitionSliceCInf_of_isometry E
    (RicciFlow.Analysis.isometryCInfConvergence_of_bounds hb)

end RicciFlow.Bamler.Structure
