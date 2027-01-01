/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleGeneral
import RicciFlow.Bamler.Structure.LimitRowAlongCaptureScalarWindow
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # Limits of regular-scale row points lie in `ℛ_{-a}`, through `ℛ*`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 9.30 and `Thm_smooth_convergence`
(Theorem 9.31(a), l.5430–5431; journal 9.20, 9.21), Lemma 9.23 (`Lem_smooth_conv_local`).

`limitRowRegularScaleLimitSlice` proves `LimitRowRegularScaleLimitSliceStatement E`
(`LimitRowRegularScaleGeneral.lean`) from proved results only:

1. the row points, converging within `C` along `κ` to `p`, are along a far tail `M` a window
   family of `(φ ∘ κ, M)` on `(t(p) - 1, 0)` with its `Setting` (`limitRowAlongWindowFamily`);
2. the radius floor `r_Rm ≥ ρ` gives the bounds of Definition 9.30 along the window family
   (`limitRowWindowChartRealization`), so the window point of `p` lies in `ℛ*` of the window of
   `φ ∘ κ` (`isSmoothAt_of_eventually_chart_bounds`);
3. `ℛ* ⊂ ℛ` (Theorem 9.31(a) through Lemma 9.23, `lemma923_chart_uniform_bounded`), and the
   window flow is a time restriction of `R` (`isRegularPoint_restrict_iff`), so `p ∈ ℛ`;
4. every regular chart of `R` through a point of `ℛ*` has dimension `dim E` (`limitRowStarDim`),
   so `p` lies in `SliceManifold R.flow (-a) (dim E)`.

No use of `ℛ ⊆ ℛ*`, `ℛ = ℛ*` or `Cor_RRstar_RR`. The potential floor is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Within-`C` limits of row points have the time of the points.** -/
theorem LimitRowPointsConvergeWithin.time_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {s : ℝ} {x : ∀ n, (Z (φ (κ n))).M} {p : R.flow.SpaceTime}
    (hp : LimitRowPointsConvergeWithin C κ (fun _ => s) x p) : (p.time : ℝ) = s := by
  obtain ⟨xs, hxs, hc⟩ := hp
  have h := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (hxs n).1.symm)

/-- **Within-`C` limits of row points with a radius floor lie in `ℛ_{-a}`, in a chart of
dimension `dim E`** (Definition 9.30, Theorem 9.31(a)). -/
theorem limitRowRegularScaleLimitSlice : LimitRowRegularScaleLimitSliceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ κ hκ x hx p hp
  have hR : R.times = Iic 0 := hZ.2.1
  have hpt : (p.time : ℝ) = -a := hp.time_eq
  have hp0 : (p.time : ℝ) < 0 := by rw [hpt]; linarith
  obtain ⟨M', hlt', hS', X, hX0, hXc, hXk⟩ :=
    limitRowAlongWindowFamily Y Z hlim φ R C hZ κ hκ (fun _ => -a) x p hp0 hp
  have hZ' := isLimitRowSlabLimit_subseq hZ hκ
  -- the radius floor along the window family
  have hfloor : ∀ k, ENNReal.ofReal ρ ≤ curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time) := fun k => by
    have h := (hx (k + M')).1
    rw [sub_eq_add_neg, ← (hXk k).1, ← (hXk k).2] at h
    exact h
  have hpos : 0 < liminf (fun k => curvatureRadius (Z ((φ ∘ κ) (k + M'))).S
      (limitRowWindowRowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) k (X (some k)))
      ((Z ((φ ∘ κ) (k + M'))).T + (X (some k)).time)) atTop :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 hρ)
      (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealization Y Z hlim (φ ∘ κ) R
    (thm1528SubseqCorrespondence Z φ R C κ) hZ' ((p.time : ℝ) - 1) M' hS' X hXc hpos
  have hIn : ∀ o, (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) o).times.Nontrivial :=
    fun o => hS'.nontrivial_times o ⟨(X o).time, (X o).time.2⟩
  -- Definition 9.30: the window point of `p` lies in `ℛ*`
  have hsm : X none ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ κ) R
      (thm1528SubseqCorrespondence Z φ R C κ) M' ((p.time : ℝ) - 1))
      (∅ ∩ Ioo ((p.time : ℝ) - 1) 0) hS'.ordConnected_times hIn
      hS'.regularPartsCompatible' :=
    isSmoothAt_of_eventually_chart_bounds X hXc (limitRowWindow_htop (X none)) hr hα hc
  -- Theorem 9.31(a), `ℛ* ⊂ ℛ`, in the window flow
  have hregW : X none ∈ (limitRowWindow Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS' _ _ _ (X none) hsm (limitRowWindow_htop (X none))).1
  -- back to `R`
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) : Set R.times) =
        {t : R.times | ((p.time : ℝ) - 1) < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo ((p.time : ℝ) - 1) 0) ∩ R.times) t := by
    intro t
    have h1 : ((p.time : ℝ) - 1) < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(((p.time : ℝ) - 1) + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (((p.time : ℝ) - 1) + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (((p.time : ℝ) - 1) + t) / 2 < (t : ℝ) by linarith
  have hpreg : p ∈ R.flow.regularPart := by
    have h := (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
      (X none)).mp hregW
    rw [← hX0]
    exact h
  -- the window point of `p` is `X none`
  have hsw : (p.time : ℝ) ∈ Ioo ((p.time : ℝ) - 1) 0 := ⟨by linarith, hp0⟩
  have hXw :
      limitRowWindowPoint Z (φ ∘ κ) R M' ((p.time : ℝ) - 1) p.time.2 hsw p.point = X none := by
    apply (R.flow.restrictSpaceTimeEquiv inter_subset_right).injective
    apply Subtype.ext
    rw [hX0]
    rfl
  -- a chart through `p`, of dimension `dim E`
  obtain ⟨c, hc', q, hq⟩ := hpreg
  have hcq : c.toSpaceTime q ∈ limitRowStar Z (φ ∘ κ) R (thm1528SubseqCorrespondence Z φ R C κ)
      M' ((p.time : ℝ) - 1) hS'.ordConnected_times hIn hS'.regularPartsCompatible' := by
    rw [hq]
    refine ⟨hsw, ?_⟩
    rw [hXw]
    exact hsm
  have hdimc : c.dim = Module.finrank ℝ E :=
    limitRowStarDim Y Z hlim (φ ∘ κ) R _ hZ' ((p.time : ℝ) - 1) M' hlt' hS' _ hIn _ c q hcq
  obtain ⟨y, s⟩ := q
  have hs : (s : ℝ) = -a := by
    rw [← hpt, ← hq]
    rfl
  have hmemo : -a ∈ c.openTimes := ⟨hs ▸ s.2, by rw [← hpt]; exact hc'⟩
  refine MetricFlow.SliceManifold.mem_range_coe_iff.2 ⟨c, ⟨hmemo, hdimc⟩, y, ?_⟩
  refine Eq.trans ?_ hq
  exact congrArg (fun s' => c.toSpaceTime (y, s')) (Subtype.ext hs.symm)

end RicciFlow.Bamler.Structure
