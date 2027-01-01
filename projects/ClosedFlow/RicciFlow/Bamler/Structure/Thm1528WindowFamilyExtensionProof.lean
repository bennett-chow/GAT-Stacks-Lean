/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528WindowSelectionProof
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable

/-! # The single-window extension claim of `Lem_tdrrm`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4815 (the countable
set `Q`) and l.4834–4860 (the extension claim), on the window `(t(z) - 1, 0)` of a far tail of a
limit-row slab limit.

The assembly is Lane C's `noncollapsedRFLimitTdrrmExtension_of_children`, ported to the window
rows of `Thm1528SelectionBridge.lean`. Only one window family is needed here (the comparison
across families is `SelbrCompare`), so Lane C's uniqueness child is not used.

## Proved here

* `ennreal_tendsto_of_forall_close`, `curvatureRadius_le_of_close` — generic cores with no limit
  rows (a filter lemma in `[0, ∞]`, and the radius bound from closeness for any Ricci flow
  solution on an order-connected domain);

* `selbr_window_image_mem_nhds`, `selbr_window_regular` — the window limit flow is an open
  piece of `R`, with the same regular points;
* `selbr_exists_window_family_at` — a window family through any window point;
* `selbrFamilyExtension_of_children` — `SelbrFamilyExtension` for an arbitrary row radius `ρr`
  from three window children: smoothness from a positive `liminf` (`SelbrWindowSmooth`), the
  radius modulus at points of `ℛ*` (`SelbrWindowModulus`, l.4836–4846) and the neighbourhood
  claim (`SelbrWindowNeighbourhood`, l.4848–4859);
* `selbrWindowSmooth_rowRadius` — the smoothness child for the original row radius, from the
  proved chart realization `limitRowWindowChartRealization`.

## Headlines

* `thm1528WindowFamilyExtension_of_children` — `Thm1528WindowFamilyExtensionStatement` over
  `Thm1528WindowSpatialModulusStatement` and `Thm1528WindowNeighbourhoodStatement`;
* `thm1560WindowFamilyExtension_of_children` — `Thm1560WindowFamilyExtensionStatement` over the
  three slab-radius children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Two generic cores (no limit rows) -/

/-- **Convergence from uniform approximation by convergent sequences** (the `limsup ≤ liminf + ε`
step of l.4836–4846). If for every `ε > 0` some sequence converging in `[0, ∞]` is eventually
within `ε` of `r` on both sides, then `r` converges. -/
theorem ennreal_tendsto_of_forall_close {r : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (s : ℕ → ℝ≥0∞) (v : ℝ≥0∞), Tendsto s atTop (𝓝 v) ∧
      ∀ᶠ k in atTop, r k ≤ s k + ε ∧ s k ≤ r k + ε) :
    ∃ v : ℝ≥0∞, Tendsto r atTop (𝓝 v) := by
  have hle : limsup r atTop ≤ liminf r atTop := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
      ENNReal.half_pos (ENNReal.coe_ne_zero.mpr hε.ne')
    obtain ⟨s, v, hzt, hb⟩ := h _ hδ
    have h1 : limsup r atTop ≤ v + (ε : ℝ≥0∞) / 2 := by
      rw [← (hzt.add_const ((ε : ℝ≥0∞) / 2)).limsup_eq]
      exact limsup_le_limsup (hb.mono fun k hk => hk.1)
    have h2 : v ≤ liminf r atTop + (ε : ℝ≥0∞) / 2 := by
      rw [← hzt.liminf_eq, ← liminf_add_const atTop r ((ε : ℝ≥0∞) / 2)
        (by isBoundedDefault) (by isBoundedDefault)]
      exact liminf_le_liminf (hb.mono fun k hk => hk.2)
    calc limsup r atTop ≤ v + (ε : ℝ≥0∞) / 2 := h1
      _ ≤ liminf r atTop + (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := by gcongr
      _ = liminf r atTop + ε := by rw [add_assoc, ENNReal.add_halves]
  exact ⟨_, tendsto_of_liminf_eq_limsup rfl (le_antisymm hle liminf_le_limsup)⟩

section GenericRadius

open scoped Manifold ContDiff

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]

/-- **The curvature radius bound from closeness** (Lane C's `radius_le_of_close`, for any Ricci
flow solution on an order-connected domain): `r_Rm` is `1`-Lipschitz in space
(`curvatureRadius_le_add_riemannianEDistOf`) with `|∂_t r_Rm²| ≤ 2 (n² + 1)`
(`curvatureRadius_le_add_sqrt_time`). -/
theorem curvatureRadius_le_of_close {D : RealTimeInterval} (S : SolutionOn (I := I) (M := N) D)
    (hsol : IsSolutionOn S) (hi : OrdConnected D.carrier) (hreg : interior D.carrier ⊆ D.regular)
    (y z : N) {ty tz : ℝ} (hy : ty ∈ D.carrier) (hz : tz ∈ D.carrier) {e : ℝ} (he : 0 < e)
    (hd : riemannianEDistOf (S.base.metric ty) y z < ENNReal.ofReal (e / 2))
    (ht : 2 * ((Module.finrank ℝ F : ℝ) ^ 2 + 1) * |tz - ty| ≤ (e / 2) ^ 2) :
    curvatureRadius S y ty ≤ curvatureRadius S z tz + ENNReal.ofReal e ∧
      curvatureRadius S z tz ≤ curvatureRadius S y ty + ENNReal.ofReal e := by
  have hsq : ∀ a b : ℝ, |a - b| = |tz - ty| →
      ENNReal.ofReal (Real.sqrt (2 * ((Module.finrank ℝ F : ℝ) ^ 2 + 1) * |a - b|)) ≤
        ENNReal.ofReal (e / 2) := by
    intro a b h
    rw [h]
    apply ENNReal.ofReal_le_ofReal
    calc Real.sqrt (2 * ((Module.finrank ℝ F : ℝ) ^ 2 + 1) * |tz - ty|)
        ≤ Real.sqrt ((e / 2) ^ 2) := Real.sqrt_le_sqrt ht
      _ = e / 2 := Real.sqrt_sq (by linarith)
  have hsum : ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) = ENNReal.ofReal e := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  constructor
  · have h1 := curvatureRadius_le_add_riemannianEDistOf S y z ty
    have h2 := curvatureRadius_le_add_sqrt_time S hsol hi hreg hz hy z
    calc curvatureRadius S y ty
        ≤ curvatureRadius S z ty + ENNReal.ofReal (e / 2) :=
          h1.trans (add_le_add le_rfl hd.le)
      _ ≤ curvatureRadius S z tz + ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
          add_le_add (h2.trans (add_le_add le_rfl (hsq _ _ rfl))) le_rfl
      _ = curvatureRadius S z tz + ENNReal.ofReal e := by rw [add_assoc, hsum]
  · have h1 := curvatureRadius_le_add_riemannianEDistOf S z y ty
    have h2 := curvatureRadius_le_add_sqrt_time S hsol hi hreg hy hz z
    rw [riemannianEDistOf_comm] at h1
    calc curvatureRadius S z tz
        ≤ curvatureRadius S z ty + ENNReal.ofReal (e / 2) :=
          h2.trans (add_le_add le_rfl (hsq _ _ (abs_sub_comm _ _)))
      _ ≤ curvatureRadius S y ty + ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
          add_le_add (h1.trans (add_le_add le_rfl hd.le)) le_rfl
      _ = curvatureRadius S y ty + ENNReal.ofReal e := by rw [add_assoc, hsum]

end GenericRadius

/-! ## The window limit flow inside `R` -/

/-- The window times `(Iic 0 ∩ Ioo a 0) ∩ R.times` are left-accumulation times. -/
theorem selbr_window_leftAcc {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hR : R.times = Iic 0)
    {a : ℝ} (t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ)) :
    IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have h1 : a < (t : ℝ) := t.2.1.2.1
  have h2 : (t : ℝ) < 0 := t.2.1.2.2
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hm : (a + t) / 2 ∈ R.times := hmem _ (by linarith)
  refine isLeftAccumulationTime_of_ordConnected hJ t
    ⟨⟨(a + t) / 2, ⟨⟨show (a + t) / 2 ≤ 0 by linarith, by linarith, by linarith⟩, hm⟩⟩, ?_⟩
  exact show (a + t) / 2 < (t : ℝ) by linarith

/-- **The window limit flow is an open piece of `R`**: the inclusion maps neighbourhoods to
neighbourhoods (`restrictSpaceTimeHomeomorph`; the window times are open). -/
theorem selbr_window_image_mem_nhds [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) {M : ℕ} {a : ℝ}
    {x : (limitRowWindow Z φ R M a none).flow.SpaceTime}
    {U : Set (limitRowWindow Z φ R M a none).flow.SpaceTime} (hU : U ∈ 𝓝 x) :
    (fun w => (R.flow.restrictSpaceTimeEquiv inter_subset_right w).val) '' U ∈
      𝓝 (R.flow.restrictSpaceTimeEquiv inter_subset_right x).val := by
  let h := R.flow.restrictSpaceTimeHomeomorph
    (inter_subset_right : (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times ⊆ R.times)
    (selbr_window_leftAcc hR)
  have hopen : IsOpen {p : R.flow.SpaceTime | (p.time : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times}
      := by
    have he : {p : R.flow.SpaceTime | (p.time : ℝ) ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times} =
        {p : R.flow.SpaceTime | a < (p.time : ℝ)} ∩ {p | (p.time : ℝ) < 0} := by
      ext p
      exact ⟨fun hp => ⟨hp.1.2.1, hp.1.2.2⟩,
        fun hp => ⟨⟨(show (p.time : ℝ) < 0 from hp.2).le, hp.1, hp.2⟩, p.time.2⟩⟩
    rw [he]
    have hc : Continuous fun p : R.flow.SpaceTime => (p.time : ℝ) :=
      R.flow.continuous_time
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have h1 : h '' U ∈ 𝓝 (h x) := h.isOpenMap.image_mem_nhds hU
  have h2 := hopen.isOpenMap_subtype_val.image_mem_nhds h1
  refine mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨w, hw, rfl⟩

/-- Regular points of the window limit flow are regular points of `R`
(`isRegularPoint_restrict_iff`). -/
theorem selbr_window_regular [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hR : R.times = Iic 0) {M : ℕ} {a : ℝ}
    {x : (limitRowWindow Z φ R M a none).flow.SpaceTime}
    (hx : x ∈ (limitRowWindow Z φ R M a none).flow.regularPart) :
    (R.flow.restrictSpaceTimeEquiv inter_subset_right x).val ∈ R.flow.regularPart := by
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  exact (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen
    (selbr_window_leftAcc hR) x).mp hx

/-- **A window family through a window point** (Bamler II, `SYNThmExistencConvSeq`,
`exists_pointConvergesWithin_of_full_times`). -/
theorem selbr_exists_window_family_at [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {a : ℝ} {M : ℕ}
    (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (w : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime) :
    ∃ X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime, X none = w ∧
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
        a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) := by
  have hsw : (w.time : ℝ) ∈ Ioo a 0 := w.time.2.1.2
  have hne : ∀ k, ((limitRowWindow Z (φ ∘ κ) R M a (some k)).times).Nonempty :=
    fun k => ⟨w.time, hS.fullyDefined (some k)
      ⟨⟨((hlt k).trans hsw.1).le, hsw.2.le⟩, hsw⟩⟩
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k)) hne hS.hConcentrated w
  exact ⟨X, hX, hconv⟩

/-! ## The window children, for an arbitrary row radius -/

/-- **Child shape: a positive `liminf` of radii puts the limit in `ℛ*`** (`Cl_rrm_RRstar_conv`
(a), l.4777–4780, on a window): along a strict subsequence `κ`, on a window `(a, 0)` of a tail
`M` with its `Setting`, a window family whose radii `ρr` have positive `liminf` converges to a
point of the smooth-convergence set of that window. -/
def SelbrWindowSmooth [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (a : ℝ) (ha : a < 0) (M : ℕ)
    (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime),
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
      0 < liminf (fun k => ρr (φ (κ (k + M))) (X (some k)).point.val
        ((X (some k)).time : ℝ)) atTop →
      X none ∈ smoothSet
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
        (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
        hS.regularPartsCompatible'

/-- **Child shape: the radius modulus at a point of `ℛ*`** (l.4836–4846, on a window). Along a
strict subsequence `κ`, on a window `(a, 0)` of a tail `M` with its `Setting`, let a window
family `X` converge to a point of `ℛ*`. For every `ε > 0` there is a neighbourhood `U` of the
limit such that the radii along every window family converging to a point of `U` are eventually
within `ε` of those along `X` (in `[0, ∞]`). -/
def SelbrWindowModulus [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (a : ℝ) (ha : a < 0) (M : ℕ)
    (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime),
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
      X none ∈ smoothSet
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
        (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
        hS.regularPartsCompatible' →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ U ∈ 𝓝 (X none),
        ∀ X' : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime, X' none ∈ U →
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            a).PointConvergesWithin (fun o => (X' o).time) (fun o => (X' o).point)
            (∅ ∩ Ioo a 0) →
        ∀ᶠ k in atTop,
          ρr (φ (κ (k + M))) (X (some k)).point.val ((X (some k)).time : ℝ) ≤
              ρr (φ (κ (k + M))) (X' (some k)).point.val ((X' (some k)).time : ℝ) + ε ∧
            ρr (φ (κ (k + M))) (X' (some k)).point.val ((X' (some k)).time : ℝ) ≤
              ρr (φ (κ (k + M))) (X (some k)).point.val ((X (some k)).time : ℝ) + ε

/-- **Child shape: smooth convergence spreads from nearby points of large radius** (l.4848–4859,
Bamler II `SYNConvParabNbhd`, on a window). Along a strict subsequence `κ`, on a window `(a, 0)`
of a tail `M` with its `Setting`, let `x` be a regular point of the window limit and `ε > 0`.
There is a neighbourhood `U` of `x` such that, if a window family converging to a point of `U`
has radii eventually `> ε`, then `x ∈ ℛ*`. -/
def SelbrWindowNeighbourhood [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (a : ℝ) (ha : a < 0) (M : ℕ)
    (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (x : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime),
      x ∈ (limitRowWindow Z (φ ∘ κ) R M a none).flow.regularPart →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ U ∈ 𝓝 x,
        ∀ X' : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime, X' none ∈ U →
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            a).PointConvergesWithin (fun o => (X' o).time) (fun o => (X' o).point)
            (∅ ∩ Ioo a 0) →
        (∀ᶠ k in atTop,
          ε < ρr (φ (κ (k + M))) (X' (some k)).point.val ((X' (some k)).time : ℝ)) →
        x ∈ smoothSet
          (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            a) (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
          hS.regularPartsCompatible'

/-! ## The assembly -/

/-- **`ℛ*` lies in the regular part** (the domain clause of `lemma923_chart_uniform_bounded`),
read in `R`. -/
theorem selbr_smoothSet_regular [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {a : ℝ} (ha : a < 0) {M : ℕ}
    (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {x : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime}
    (hx : x ∈ smoothSet
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
      hS.regularPartsCompatible') :
    x ∈ (limitRowWindow Z (φ ∘ κ) R M a none).flow.regularPart :=
  (lemma923_chart_uniform_bounded hS _ _ _ x hx (limitRowWindow_htop x)).1

/-- **The radii along one window family converge**, given the three window children and
hereditary values on a set `Q` dense in `ℛ(R)` (the core of `selbrFamilyExtension_of_children`). -/
theorem selbr_window_family_tendsto [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hsm : SelbrWindowSmooth Z φ R C ρr) (hmod : SelbrWindowModulus Z φ R C ρr)
    (hnb : SelbrWindowNeighbourhood Z φ R C ρr) {Q : Set R.flow.SpaceTime}
    (hQd : R.flow.regularPart ⊆ closure Q) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (hQ : ∀ q ∈ Q, ∃ v : ℝ≥0∞, Hered (SelbrWindowConv Z φ R C ρr) κ q v)
    {a : ℝ} (ha : a < 0) {M : ℕ} (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime)
    (hconv : (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0)) :
    ∃ v : ℝ≥0∞, Tendsto (fun k => ρr (φ (κ (k + M))) (X (some k)).point.val
      ((X (some k)).time : ℝ)) atTop (𝓝 v) := by
  have hR : R.times = Iic 0 := hZ.2.1
  have near : ∀ U ∈ 𝓝 (X none), X none ∈ (limitRowWindow Z (φ ∘ κ) R M a none).flow.regularPart →
      ∃ q ∈ Q, ∃ Xq : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime, Xq none ∈ U ∧
        (R.flow.restrictSpaceTimeEquiv inter_subset_right (Xq none)).val = q ∧
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (Xq o).time) (fun o => (Xq o).point)
          (∅ ∩ Ioo a 0) := by
    intro U hU hreg
    have hV := selbr_window_image_mem_nhds hR hU
    obtain ⟨q, hqV, hqQ⟩ := mem_closure_iff_nhds.mp (hQd (selbr_window_regular hR hreg)) _ hV
    obtain ⟨w, hwU, rfl⟩ := hqV
    obtain ⟨Xq, hXq, hcq⟩ := selbr_exists_window_family_at hlt hS w
    exact ⟨_, hqQ, Xq, hXq ▸ hwU, by rw [hXq], hcq⟩
  by_cases hx : X none ∈ smoothSet
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
      hS.regularPartsCompatible'
  · -- the limit at a point of `ℛ*`
    have hreg := selbr_smoothSet_regular ha hlt hS hx
    refine ennreal_tendsto_of_forall_close fun ε hε => ?_
    obtain ⟨U, hU, hUb⟩ := hmod κ hκ a ha M hlt hS X hconv hx ε hε
    obtain ⟨q, hqQ, Xq, hXqU, hXq, hcq⟩ := near U hU hreg
    obtain ⟨v, hv⟩ := hQ q hqQ
    exact ⟨_, v, hv.self a M hlt hS Xq hXq hcq, hUb Xq hXqU hcq⟩
  · -- the value `0` off `ℛ*`
    refine ⟨0, ?_⟩
    by_contra hnt
    rw [ENNReal.tendsto_nhds_zero] at hnt
    push Not at hnt
    obtain ⟨ε, hε, hfr⟩ := hnt
    have hfr' : ∃ᶠ k in atTop,
        ε < ρr (φ (κ (k + M))) (X (some k)).point.val ((X (some k)).time : ℝ) := hfr
    obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hepos : 0 < e := ENNReal.ofReal_pos.mp he
    obtain ⟨η, hη, hηε⟩ := extraction_of_frequently_atTop hfr'
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → ℕ, σ = fun k => η k + M := ⟨_, rfl⟩
    have hσ : StrictMono σ := by
      rw [hσdef]
      exact fun _ _ h => Nat.add_lt_add_right (hη h) M
    have hκ₂ : StrictMono (κ ∘ σ) := hκ.comp hσ
    obtain ⟨N₁, hN₁⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim
      (isLimitRowSlabLimit_subseq hZ hκ₂) a
    obtain ⟨hlt₁, hS₁⟩ := hN₁ N₁ le_rfl
    have hg : StrictMono fun k => η (k + N₁) := hη.comp fun _ _ h => Nat.add_lt_add_right h N₁
    have hidx : ∀ k, (κ ∘ σ) (k + N₁) = κ (η (k + N₁) + M) := by
      intro k
      rw [hσdef]
      rfl
    obtain ⟨X₁, hX₁, hc₁, hr₁⟩ := selbr_window_reindex C ρr (κ' := κ ∘ σ) (M' := N₁) hg hidx
      X hconv
    have hgt₁ : ∀ k, ENNReal.ofReal e < ρr (φ ((κ ∘ σ) (k + N₁))) (X₁ (some k)).point.val
        ((X₁ (some k)).time : ℝ) := by
      intro k
      rw [hr₁ k]
      exact heε.trans (hηε _)
    have hlim₁ : 0 < liminf (fun k => ρr (φ ((κ ∘ σ) (k + N₁))) (X₁ (some k)).point.val
        ((X₁ (some k)).time : ℝ)) atTop :=
      he.trans_le (le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun k => (hgt₁ k).le))
    have hx₁ := hsm (κ ∘ σ) hκ₂ a ha N₁ hlt₁ hS₁ X₁ hc₁ hlim₁
    have hreg₁ := selbr_smoothSet_regular ha hlt₁ hS₁ hx₁
    have hreg : X none ∈ (limitRowWindow Z (φ ∘ κ) R M a none).flow.regularPart := by
      rw [← hX₁]
      exact hreg₁
    have hq4 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 4) := ENNReal.ofReal_pos.mpr (by linarith)
    have hq2 : (0 : ℝ≥0∞) < ENNReal.ofReal (e / 2) := ENNReal.ofReal_pos.mpr (by linarith)
    obtain ⟨U₁, hU₁, hb₁⟩ := hmod (κ ∘ σ) hκ₂ a ha N₁ hlt₁ hS₁ X₁ hc₁ hx₁ _ hq4
    obtain ⟨U₂, hU₂, hb₂⟩ := hnb κ hκ a ha M hlt hS (X none) hreg _ hq2
    have hU₁' : U₁ ∈ 𝓝 (X none) := by
      rw [← hX₁]
      exact hU₁
    obtain ⟨q, hqQ, Xq, ⟨hq₁, hq₂⟩, hXq, hcq⟩ := near _ (inter_mem hU₁' hU₂) hreg
    obtain ⟨Xq₁, hXq₁, hcq₁, hrq₁⟩ := selbr_window_reindex C ρr (κ' := κ ∘ σ) (M' := N₁) hg
      hidx Xq hcq
    obtain ⟨v, hv⟩ := hQ q hqQ
    have hzt : Tendsto (fun k => ρr (φ ((κ ∘ σ) (k + N₁))) (Xq₁ (some k)).point.val
        ((Xq₁ (some k)).time : ℝ)) atTop (𝓝 v) :=
      hv σ hσ a N₁ hlt₁ hS₁ Xq₁ (by rw [hXq₁]; exact hXq) hcq₁
    have hge : ENNReal.ofReal e ≤ v + ENNReal.ofReal (e / 4) := by
      refine ge_of_tendsto (hzt.add_const _) ?_
      filter_upwards [hb₁ Xq₁ (by rw [hXq₁]; exact hq₁) hcq₁] with k hk
      exact (hgt₁ k).le.trans hk.1
    have hv2 : ENNReal.ofReal (e / 2) < v := by
      by_contra hcon
      push Not at hcon
      have h3 : v + ENNReal.ofReal (e / 4) ≤ ENNReal.ofReal (e / 2 + e / 4) := by
        rw [ENNReal.ofReal_add (by linarith) (by linarith)]
        gcongr
      have hlt' : ENNReal.ofReal (e / 2 + e / 4) < ENNReal.ofReal e :=
        (ENNReal.ofReal_lt_ofReal_iff hepos).mpr (by linarith)
      exact absurd (hge.trans h3) (not_le.mpr hlt')
    have hconvq : Tendsto (fun k => ρr (φ (κ (k + M))) (Xq (some k)).point.val
        ((Xq (some k)).time : ℝ)) atTop (𝓝 v) := hv.self a M hlt hS Xq hXq hcq
    exact hx (hb₂ Xq hq₂ hcq (hconvq.eventually (lt_mem_nhds hv2)))

/-- **The single-window extension from the three window children** (Lane C's
`noncollapsedRFLimitTdrrmExtension_of_children`, on windows). `Q` is countable and dense in
`ℛ(R)`. At `z` with `t(z) < 0` take one window family `X` on `(t(z) - 1, 0)`. If its limit is in
`ℛ*`, the modulus against a nearby `q ∈ Q` (whose hereditary value is read on the same window)
gives `limsup ≤ liminf + ε`. Otherwise the radii tend to `0`: else a subsequence `η` keeps them
`> e`, the family read along `κ ∘ (η + M)` puts the limit in `ℛ*` of that window, so in `ℛ`; a
nearby `q ∈ Q` has hereditary value `> e / 2` (the modulus along `κ ∘ (η + M)`), and the
neighbourhood child along `κ` puts the limit in `ℛ*`. -/
theorem selbrFamilyExtension_of_children [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (ρr : ∀ i : ℕ, (Z i).M → ℝ → ℝ≥0∞)
    (hsm : SelbrWindowSmooth Z φ R C ρr) (hmod : SelbrWindowModulus Z φ R C ρr)
    (hnb : SelbrWindowNeighbourhood Z φ R C ρr) :
    SelbrFamilyExtension Z φ R C ρr := by
  have hR : R.times = Iic 0 := hZ.2.1
  have : SecondCountableTopology R.flow.regularPart :=
    secondCountableTopology_regularPart_of_ordConnected (by rw [hR]; exact ordConnected_Iic)
      (by rw [hR]; exact ⟨-1, by simp, 0, by simp, by norm_num⟩)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense R.flow.regularPart
  refine ⟨Subtype.val '' D, hDc.image _, fun κ hκ hQ z hz => ?_⟩
  have hQd : R.flow.regularPart ⊆ closure (Subtype.val '' D) := fun x hx =>
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hDd ⟨x, hx⟩, rfl⟩
  obtain ⟨M, hlt, hS, X, hX, hconv⟩ := selbr_exists_window_family hlim hZ hκ hz
  have ha : (z.time : ℝ) - 1 < 0 := by linarith
  obtain ⟨v, hv⟩ := selbr_window_family_tendsto hlim hZ ρr hsm hmod hnb hQd hκ hQ ha hlt hS X
    hconv
  exact ⟨v, _, M, hlt, hS, X, hX, hconv, hv⟩

/-! ## The original row radius -/

/-- **Child shape: the spatial modulus at a point of `ℛ*`** (l.4836–4846, on a window; Lane C's
`tdrrm_spatial_modulus`). Along a strict subsequence `κ`, on a window `(a, 0)` of a tail `M` with
its `Setting`, let a window family `X` converge to a point of `ℛ*`. For every `δ > 0` there is a
neighbourhood `U` of the limit such that for every window family `X'` converging to a point of
`U`, eventually the distance of the row points of `X` and `X'` in the row metric
`g_{Tᵢ + t(X_k)}` at the time of `X` is `< δ`. -/
def SelbrWindowSpatialModulus [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (a : ℝ) (ha : a < 0) (M : ℕ)
    (hlt : ∀ j, (Z (φ (κ (j + M)))).shiftStart < a)
    (hS : Setting (limitRowWindow Z (φ ∘ κ) R M a)
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (X : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime),
      (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
          a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point)
          (∅ ∩ Ioo a 0) →
      X none ∈ smoothSet
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M a)
        (∅ ∩ Ioo a 0) hS.ordConnected_times (limitRowWindow_nontrivial ha hlt hS)
        hS.regularPartsCompatible' →
      ∀ δ : ℝ, 0 < δ → ∃ U ∈ 𝓝 (X none),
        ∀ X' : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime, X' none ∈ U →
        (limitRowWindowCorrespondence Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ) M
            a).PointConvergesWithin (fun o => (X' o).time) (fun o => (X' o).point)
            (∅ ∩ Ioo a 0) →
        ∀ᶠ k in atTop, riemannianEDistOf ((Z (φ (κ (k + M)))).S.base.metric
            ((Z (φ (κ (k + M)))).T + (X (some k)).time))
          (X (some k)).point.val (X' (some k)).point.val < ENNReal.ofReal δ

/-- Slab times of a row are times of its domain after translation by `Tᵢ`. -/
theorem selbr_T_add_mem {Y : ℝ} (Z : LimitRow.{u} E Y) {s : ℝ} (hs : s ∈ Icc Z.shiftStart 0) :
    Z.T + s ∈ Z.D.carrier := by
  have h := Z.shift_slab_subset hs
  simpa only [mem_preimage, div_one] using h

/-- **The radius bound from closeness, original row radius** (`curvatureRadius_le_of_close` at
the times `Tᵢ + s`). -/
theorem selbrRowRadius_le_of_close {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (i : ℕ) (y z : (Z i).M)
    {sy sz : ℝ} (hsy : sy ∈ Icc (Z i).shiftStart 0) (hsz : sz ∈ Icc (Z i).shiftStart 0)
    {e : ℝ} (he : 0 < e)
    (hd : riemannianEDistOf ((Z i).S.base.metric ((Z i).T + sy)) y z < ENNReal.ofReal (e / 2))
    (ht : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) * |sz - sy| ≤ (e / 2) ^ 2) :
    selbrRowRadius Z i y sy ≤ selbrRowRadius Z i z sz + ENNReal.ofReal e ∧
      selbrRowRadius Z i z sz ≤ selbrRowRadius Z i y sy + ENNReal.ofReal e := by
  have hab : |((Z i).T + sz) - ((Z i).T + sy)| = |sz - sy| := by
    congr 1
    ring
  exact curvatureRadius_le_of_close (Z i).S (Z i).isSolutionOn (Z i).interval (Z i).regular y z
    (selbr_T_add_mem (Z i) hsy) (selbr_T_add_mem (Z i) hsz) he hd (by rw [hab]; exact ht)

/-- **The radius modulus for the original row radius from the spatial modulus** (Lane C's
`noncollapsedRFLimitTdrrmRadiusModulus`, on windows). -/
theorem selbrWindowModulus_rowRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hsp : SelbrWindowSpatialModulus Z φ R C) :
    SelbrWindowModulus Z φ R C (selbrRowRadius Z) := by
  intro κ hκ a ha M hlt hS X hconv hx ε hε
  by_cases htop : ε = ⊤
  · exact ⟨univ, univ_mem, fun X' _ _ => Eventually.of_forall fun k => by simp [htop]⟩
  set e := ε.toReal with he_def
  have hepos : 0 < e := ENNReal.toReal_pos hε.ne' htop
  have hεe : ε = ENNReal.ofReal e := (ENNReal.ofReal_toReal htop).symm
  set Cn : ℝ := 2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 1) with hCn
  have hCpos : 0 < Cn := by positivity
  set δ : ℝ := min (e / 2) ((e / 2) ^ 2 / Cn) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hepos) (by positivity)
  obtain ⟨U, hU, hUb⟩ := hsp κ hκ a ha M hlt hS X hconv hx δ hδ
  have hct : Continuous fun w : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime =>
      |(w.time : ℝ) - (X none).time| :=
    continuous_abs.comp
      ((limitRowWindow Z (φ ∘ κ) R M a none).flow.continuous_time.sub continuous_const)
  have hUt : {w : (limitRowWindow Z (φ ∘ κ) R M a none).flow.SpaceTime |
      |(w.time : ℝ) - (X none).time| < δ} ∈ 𝓝 (X none) :=
    (isOpen_lt hct continuous_const).mem_nhds
      (by change |((X none).time : ℝ) - (X none).time| < δ; rw [sub_self, abs_zero]; exact hδ)
  refine ⟨U ∩ _, inter_mem hU hUt, fun X' hX' hc' => ?_⟩
  have hgap : Tendsto (fun k => |((X' (some k)).time : ℝ) - (X (some k)).time|) atTop
      (𝓝 |((X' none).time : ℝ) - (X none).time|) := (hc'.1.sub hconv.1).abs
  have hmem : ∀ (W : ∀ o, (limitRowWindow Z (φ ∘ κ) R M a o).flow.SpaceTime) (k : ℕ),
      ((W (some k)).time : ℝ) ∈ Icc (Z (φ (κ (k + M)))).shiftStart 0 := fun W k =>
    ((limitRowWindow Z (φ ∘ κ) R M a (some k)).subset (W (some k)).time.2).1
  filter_upwards [hUb X' hX'.1 hc', hgap.eventually (gt_mem_nhds hX'.2)] with k hk hkt
  have hd : riemannianEDistOf ((Z (φ (κ (k + M)))).S.base.metric
      ((Z (φ (κ (k + M)))).T + (X (some k)).time)) (X (some k)).point.val
      (X' (some k)).point.val < ENNReal.ofReal (e / 2) :=
    hk.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have ht : Cn * |((X' (some k)).time : ℝ) - (X (some k)).time| ≤ (e / 2) ^ 2 := by
    have h1 : |((X' (some k)).time : ℝ) - (X (some k)).time| ≤ (e / 2) ^ 2 / Cn :=
      hkt.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hCpos, mul_comm] at h1
  rw [hεe]
  exact selbrRowRadius_le_of_close Z _ _ _ (hmem X k) (hmem X' k) hepos hd ht

/-- **The smoothness child for the original row radius** (`Cl_rrm_RRstar_conv` (a)): the proved
chart realization `limitRowWindowChartRealization` and `isSmoothAt_of_eventually_chart_bounds`,
as in `selbr_mem_smoothSet_of_tendsto`. -/
theorem selbrWindowSmooth_rowRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) :
    SelbrWindowSmooth Z φ R C (selbrRowRadius Z) := by
  intro κ hκ a ha M hlt hS X hconv hpos
  have hpos' : 0 < liminf (fun k => curvatureRadius (Z (φ (κ (k + M)))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M a k (X (some k)))
      ((Z (φ (κ (k + M)))).T + (X (some k)).time)) atTop := hpos
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealization _ Z hlim (φ ∘ κ) R _
    (isLimitRowSlabLimit_subseq hZ hκ) a M hS X hconv hpos'
  exact isSmoothAt_of_eventually_chart_bounds X hconv (limitRowWindow_htop (X none)) hr hα hc

variable (E) in
/-- **Child: the spatial modulus on windows** (Bamler III l.4836–4846), for every limit-row
slab limit with tolerances tending to zero: `SelbrWindowSpatialModulus`.

*Why true.* This is Lane C's proved `tdrrm_spatial_modulus` on the window rows. At `x ∈ ℛ*` the
uniform chart clause of Lemma 9.23 (`lemma923_chart_uniform_bounded`, via
`uniformChartAt_of_export`) gives a neighbourhood `W` of `x` covered, along a further
subsequence of every subsequence, by a convergence chart `K` whose maps are eventually
`2`-Lipschitz near each chart point (`exists_local_eventually_edist_le_pair`). Take `U` the image
of a small ball times a short time window in a reference chart `K₀`. The worldline of a point of
`U` in `K₀` is one in `K` (`exists_worldline_of_transitionsTimeIndependent`, the window limit is
`H_n`-concentrated), and a short `K₀`-path at the time of `x` is chained through `K`
(`eventually_le_of_local_chain`). The row charts of the window rows keep their points of the row
manifold across times (the slices of `metricFlowOfRicciFlowOn` are the row manifold with the
distance of `g_{Tᵢ + s}`), so the row distance at the time of `X` is eventually
`< 2 · diam + o(1) < δ`. Lane C's lemma itself is for `NoncollapsedRFLimit` (universe `0`, rows
over `𝓡 n`, open domains), so it cannot be instantiated. -/
def Thm1528WindowSpatialModulusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrWindowSpatialModulus Z φ R C

variable (E) in
/-- **Child: the neighbourhood claim on windows, original row radius** (Bamler III l.4848–4859,
citing Bamler II `SYNConvParabNbhd`, journal Theorem 9.24): `SelbrWindowNeighbourhood` for
`selbrRowRadius`.

*Why true.* Lane C's proved `noncollapsedRFLimitTdrrmNeighbourhoodSmooth`, on the window rows.
Let `x ∈ ℛ` and `ε > 0`, and let `X'` converge to `q` near `x` with `r_Rm(X'_k) > ε`. The rows are
compact smooth Ricci flows, so `P(X'_k; ε)` is unscathed with `|Rm| ≤ ε⁻²`; with the entropy
bound of the rows (noncollapsing), Theorem 9.24 along `κ` gives smooth convergence on a
parabolic neighbourhood `P°(q; c ε)` of the window limit. If `t(q) ≥ t(x)` its backward part
contains `x` once `U` is small compared with `ε`; if `t(q) < t(x)`, assertion (a) of Theorem 9.24
at the worldline point of `x` at time `t(q)`, which survives to `t(x)` (`x ∈ ℛ`), lets the
neighbourhood reach `t(x)`. As the chart topology of `ℛ` is the subspace topology, `x` lies in
it, so `x ∈ ℛ*`. -/
def Thm1528WindowNeighbourhoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrWindowNeighbourhood Z φ R C (selbrRowRadius Z)

/-- **`Thm1528WindowFamilyExtensionStatement` over the spatial modulus and the neighbourhood
claim** (the smoothness child is proved, `selbrWindowSmooth_rowRadius`; the radius modulus
follows from the spatial modulus, `selbrWindowModulus_rowRadius`). -/
theorem thm1528WindowFamilyExtension_of_children
    (hsp : Thm1528WindowSpatialModulusStatement.{u} E)
    (hnb : Thm1528WindowNeighbourhoodStatement.{u} E) :
    Thm1528WindowFamilyExtensionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrFamilyExtension_of_children hlim hZ _ (selbrWindowSmooth_rowRadius hlim hZ)
    (selbrWindowModulus_rowRadius (hsp Y Z hlim φ R C hZ)) (hnb Y Z hlim φ R C hZ)

/-! ## The slab radius -/

variable (E) in
/-- **Child: the smoothness claim on windows, slab radius**: `SelbrWindowSmooth` for
`selbrSlabRadius`.

*Why true.* The slab radius is at least the full radius `r_Rm` of the original row, and at a time
`t < 0` a slab radius `> c` gives a full radius `≥ min(c, √(-t)/2)` once `shiftStart < t - c²`
(the slab starts tend to `-∞`), so a positive `liminf` of slab radii gives a positive `liminf`
of full radii, and `selbrWindowSmooth_rowRadius` applies. -/
def Thm1560WindowSmoothStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrWindowSmooth Z φ R C (selbrSlabRadius Z R)

variable (E) in
/-- **Child: the radius modulus on windows, slab radius**: `SelbrWindowModulus` for
`selbrSlabRadius`.

*Why true.* As `selbrWindowModulus_rowRadius` from the spatial modulus: the slab radius is `r_Rm`
of the translated row solution on the order-connected slab `[shiftStart, 0]`, whose metric at `s`
is `g_{Tᵢ + s}`, so `curvatureRadius_le_add_riemannianEDistOf` and
`curvatureRadius_le_add_sqrt_time` apply to it. -/
def Thm1560WindowModulusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrWindowModulus Z φ R C (selbrSlabRadius Z R)

variable (E) in
/-- **Child: the neighbourhood claim on windows, slab radius**: `SelbrWindowNeighbourhood` for
`selbrSlabRadius`.

*Why true.* The argument of `Thm1528WindowNeighbourhoodStatement`: a slab radius `> ε` at a time
`t` of a window `(a, 0)` gives a full radius `≥ min(ε, √(-t)/2)` on far tails (slab starts tend to
`-∞`), and the full-radius argument applies with that scale. -/
def Thm1560WindowNeighbourhoodStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → SelbrWindowNeighbourhood Z φ R C (selbrSlabRadius Z R)

/-- **`Thm1560WindowFamilyExtensionStatement` over the three slab-radius window children.** -/
theorem thm1560WindowFamilyExtension_of_children
    (hsm : Thm1560WindowSmoothStatement.{u} E) (hmod : Thm1560WindowModulusStatement.{u} E)
    (hnb : Thm1560WindowNeighbourhoodStatement.{u} E) :
    Thm1560WindowFamilyExtensionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ
  exact selbrFamilyExtension_of_children hlim hZ _ (hsm Y Z hlim φ R C hZ)
    (hmod Y Z hlim φ R C hZ) (hnb Y Z hlim φ R C hZ)

end RicciFlow.Bamler.Structure
