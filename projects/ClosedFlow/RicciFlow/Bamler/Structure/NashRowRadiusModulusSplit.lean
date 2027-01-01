/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowRadiusExtensionSplit
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import RicciFlow.Bamler.Regularity.CurvatureRadiusSpatial

/-! # The radius modulus child of `NashRowRadiusExtensionStatement'`, over one spatial child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4838–4842: "By the
definition of `r_Rm` we have `|∇ r_Rm| ≤ 1` and `|∂_t r_Rm²| ≤ C` on `M_i × I_i` … `r_Rm ∘ ψ_i`
… locally uniformly on `ℛ*`", in the general setting `Setting P C W H_n` with
restriction-branch rows `NashSupportRow'`.

`NashRowRadiusModulusStatement'` (`NashRowRadiusExtensionSplit.lean`) is closed over one child
(`nashRowRadiusModulus'_of_children`), the port of `noncollapsedRFLimitTdrrmRadiusModulus`
(`NoncollapsedRFLimitTdrrmRadiusModulus.lean`):

* `NashRowSpatialModulusStatement'` (child, the port of `tdrrm_spatial_modulus`): at `x ∈ ℛ*`
  below the top, one neighbourhood `U` of `x` such that points of `U` have time close to that of
  `x` and families converging to points of `U` are eventually close in the rows, at the time of
  a family converging to `x`.
* `NashSupportRow'.radius_le_of_close` (proved, the port of `radius_le_of_close`): `r_Rm` is
  `1`-Lipschitz in space (`curvatureRadius_le_add_riemannianEDistOf`) and has the square-root
  time modulus `|∂_t r_Rm²| ≤ 2 (n² + 1)` (`curvatureRadius_le_add_sqrt_time`, with
  `NashSupportRow'.isSolutionOn_solution`); the value `⊤` is handled by those bounds.

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` and its consumers,
`NashRowOriginalRadius*`, assertion (g) of `Lem_tdrrm`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-! ## The child -/

variable (E) in
/-- **Child: the spatial and temporal modulus at a point of `ℛ*` below the top** (l.4836–4846,
the uniform charts of Lemma 9.23 and the `2`-Lipschitz maps `ψ_k`), in the general setting with
restriction-branch rows. Let `x ∈ ℛ*` lie below a later limit time and let `ys` converge to `x`
within `C`. For `δ > 0` there is a neighbourhood `U` of `x` such that every `q ∈ U` has
`|t(q) - t(x)| < δ` and, for every family `zs` converging to `q` within `C`, eventually
`d_{g_{t(ys_k)}}(ys_k, zs_k) < δ` in the rows (the row point of `zs_k` measured at the time of
`ys_k`). Along a subsequence `κ`, apply it to the reindexed family (`Setting.comp_strictMono`).

*Why true.* As in `tdrrm_spatial_modulus`: `U` is the image of a product of a small ball and a
short time window in a reference chart `K₀` of the uniform chart clause
(`uniformChartAt_of_export`, `lemma923_chart_uniform_bounded`), whose times have `t(x)` in their
interior (`ConvergenceChart.mem_interior_times`, `x` lies below the top). Along a further
subsequence of every subsequence, another chart `K` covers the clause's neighbourhood; the
worldline of a point of `U` in `K₀` is one in `K` (time-independent slice transitions of the
`H_n`-concentrated limit), and a short path of `K₀` at time `t(x)` is chained through `K`
(`eventually_le_of_local_chain`, `exists_local_eventually_edist_le_pair`; the slice maps are
local isometries and `ψ_k` is eventually `2`-Lipschitz). The row worldline clause
`row_chart_worldline` of `NoncollapsedRFLimit` is replaced by `NashSupportRow'.interior_worldline`
on closed windows in the interior of the chart times (the windows used there are interior
anyway), and the row slice distances by `NashSupportRow'.slice_edist`
(`riemannianEDistOf (ρ.metric t)`); the subsequence principle gives the whole sequence. Port of
`tdrrm_spatial_modulus` (`NoncollapsedRFLimitTdrrmRadiusModulus.lean` l.297–634, about 335 lines,
plus the generic helpers there, which are reused unchanged); est. 350–450 lines, split first. -/
def NashRowSpatialModulusStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ x : (P none).flow.SpaceTime, (∃ s ∈ (P none).times, (x.time : ℝ) < s) →
    x ∈ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ ys : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend x ys o).time) (fun o => (extend x ys o).point) W →
    ∀ δ : ℝ, 0 < δ → ∃ U ∈ 𝓝 x, ∀ q ∈ U, |(q.time : ℝ) - x.time| < δ ∧
      ∀ zs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend q zs o).time) (fun o => (extend q zs o).point) W →
      ∀ᶠ k in atTop, riemannianEDistOf ((ρ k).metric (ys k).time)
        ((ρ k).point (ys k)) ((ρ k).point (zs k)) < ENNReal.ofReal δ

/-! ## The radius bound from closeness -/

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **One-step radius bound from closeness** (l.4839: `|∇ r_Rm| ≤ 1`, `|∂_t r_Rm²| ≤ C`), the
port of `radius_le_of_close`. If the row points of `y, z` are `< e / 2` apart at the time of `y`
and `2 (n² + 1) |t(z) - t(y)| ≤ (e / 2)²`, the radii at `y` and `z` differ by at most `e`. -/
theorem radius_le_of_close (ρ : NashSupportRow'.{u} E τ₀ Y₀ P) (hIn : P.times.Nontrivial)
    (y z : P.flow.SpaceTime) {e : ℝ} (he : 0 < e)
    (hd : riemannianEDistOf (ρ.metric y.time) (ρ.point y) (ρ.point z) < ENNReal.ofReal (e / 2))
    (ht : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |(z.time : ℝ) - y.time| ≤ (e / 2) ^ 2) :
    ρ.radius y ≤ ρ.radius z + ENNReal.ofReal e ∧ ρ.radius z ≤ ρ.radius y + ENNReal.ofReal e := by
  have hy : (y.time : ℝ) ∈ ρ.D := ρ.ambient_subset (P.subset y.time.2)
  have hz : (z.time : ℝ) ∈ ρ.D := ρ.ambient_subset (P.subset z.time.2)
  have hsq : ∀ a b : ℝ, |a - b| = |(z.time : ℝ) - y.time| →
      ENNReal.ofReal (Real.sqrt (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |a - b|)) ≤
        ENNReal.ofReal (e / 2) := by
    intro a b hab
    rw [hab]
    apply ENNReal.ofReal_le_ofReal
    calc Real.sqrt (2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |(z.time : ℝ) - y.time|)
        ≤ Real.sqrt ((e / 2) ^ 2) := Real.sqrt_le_sqrt ht
      _ = e / 2 := Real.sqrt_sq (by linarith)
  have hsum : ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  have hsol := ρ.isSolutionOn_solution hIn
  have hi : ρ.toNashSupportRow.timeInterval.carrier.OrdConnected := ρ.ordConnected
  have hreg : interior ρ.toNashSupportRow.timeInterval.carrier ⊆
      ρ.toNashSupportRow.timeInterval.regular := subset_rfl
  constructor
  · have h1 := curvatureRadius_le_add_riemannianEDistOf ρ.toNashSupportRow.solution
      (ρ.point y) (ρ.point z) y.time
    have h2 := curvatureRadius_le_add_sqrt_time ρ.toNashSupportRow.solution hsol hi hreg hz hy
      (ρ.point z)
    calc ρ.radius y
        ≤ curvatureRadius ρ.toNashSupportRow.solution (ρ.point z) y.time +
            ENNReal.ofReal (e / 2) :=
          h1.trans (add_le_add le_rfl hd.le)
      _ ≤ ρ.radius z + ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
          add_le_add (h2.trans (add_le_add le_rfl (hsq _ _ rfl))) le_rfl
      _ = ρ.radius z + ENNReal.ofReal e := by rw [add_assoc, hsum]
  · have h1 := curvatureRadius_le_add_riemannianEDistOf ρ.toNashSupportRow.solution
      (ρ.point z) (ρ.point y) y.time
    have h2 := curvatureRadius_le_add_sqrt_time ρ.toNashSupportRow.solution hsol hi hreg hy hz
      (ρ.point z)
    calc ρ.radius z
        ≤ curvatureRadius ρ.toNashSupportRow.solution (ρ.point z) y.time +
            ENNReal.ofReal (e / 2) :=
          h2.trans (add_le_add le_rfl (hsq _ _ (abs_sub_comm _ _)))
      _ ≤ ρ.radius y + ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
          add_le_add (h1.trans (add_le_add le_rfl
            ((riemannianEDistOf_comm (ρ.metric y.time) (ρ.point z) (ρ.point y)).trans_le hd.le)))
            le_rfl
      _ = ρ.radius y + ENNReal.ofReal e := by rw [add_assoc, hsum]

end NashSupportRow'

/-! ## The assembly -/

/-- **`NashRowRadiusModulusStatement'` over the spatial child** (l.4836–4846), the port of
`noncollapsedRFLimitTdrrmRadiusModulus`. For finite `ε = e`, take
`δ = min (e / 2) ((e / 2)² / (2 (n² + 1)))` in the spatial child; the time gap converges to
`|t(q) - t(x)| < δ`, and `NashSupportRow'.radius_le_of_close` gives both inequalities. For
`ε = ⊤` both are trivial. -/
theorem nashRowRadiusModulus'_of_children (hsp : NashRowSpatialModulusStatement'.{u} E) :
    NashRowRadiusModulusStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop x hxB hx ys hys ε hε
  by_cases htop : ε = ⊤
  · refine ⟨univ, univ_mem, fun q _ zs _ => Eventually.of_forall fun k => ?_⟩
    simp [htop]
  set e := ε.toReal with he_def
  have hepos : 0 < e := ENNReal.toReal_pos hε.ne' htop
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal htop).symm
  set c : ℝ := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) with hc
  have hcpos : 0 < c := by positivity
  set δ : ℝ := min (e / 2) ((e / 2) ^ 2 / c) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hepos) (by positivity)
  obtain ⟨U, hU, hUb⟩ := hsp P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop x hxB hx ys hys δ hδ
  refine ⟨U, hU, fun q hq zs hzs => ?_⟩
  obtain ⟨hqt, hev⟩ := hUb q hq
  have hgap : Tendsto (fun k => |((zs k).time : ℝ) - (ys k).time|) atTop
      (𝓝 |(q.time : ℝ) - x.time|) := by
    simpa only [SmoothConvergence.extend] using (hzs.1.sub hys.1).abs
  filter_upwards [hev zs hzs, hgap.eventually (gt_mem_nhds hqt)] with k hk hkt
  have hd : riemannianEDistOf ((ρ k).metric (ys k).time) ((ρ k).point (ys k))
      ((ρ k).point (zs k)) < ENNReal.ofReal (e / 2) :=
    hk.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have ht : c * |((zs k).time : ℝ) - (ys k).time| ≤ (e / 2) ^ 2 := by
    have h1 : |((zs k).time : ℝ) - (ys k).time| ≤ (e / 2) ^ 2 / c :=
      hkt.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hcpos, mul_comm] at h1
  rw [hεe]
  exact (ρ k).radius_le_of_close (hIn (some k)) (ys k) (zs k) hepos hd ht

end RicciFlow.Bamler.Structure
