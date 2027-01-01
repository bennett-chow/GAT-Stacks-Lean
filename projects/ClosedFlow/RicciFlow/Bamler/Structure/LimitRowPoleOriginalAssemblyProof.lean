/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnPoleOriginalDataSplit

/-! # (D3) proved: the distance and radius clauses of (W3a-D)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the setting of Subsection
`subsec_setup_limit` (l.4471–4480) with `I_∞ = (-S, 0]`, and Lemma 15.16(a) (l.4741–4748).

`limitRowPoleOriginalAssembly` proves the child (D3) `LimitRowPoleOriginalAssemblyStatement` of
`LimitRowSlabLimitOnPoleOriginalDataSplit.lean`: the port of the `hdist` / `hR` steps of
`thm1528FullSublevelCoverPole`, with the eventual containments
`[a, b] ⊆ (-S, 0] ⊆ [shiftStart, 0] ⊆ D_i` in place of equal time sets.

* Distances: (D2)(i) with `μ` the limit-row family's conjugate flows, `ν` the source pole
  kernels (compatible by hypothesis), `R.conjugate = ν_{p∞}` (`thm1528_conjugate_eq_poleKernel`,
  singleton pole slice), and the `C`-distances tend to `0` by `IsLimitRowSlabLimitOn`.
* Radii: for `z` at time `t(z) ∈ (-S, 0)` take the window `a = (t(z) - S) / 2 ∈ (-S, t(z))`;
  the source times lie in `(a, 0) ⊆ (shiftStart_i, 0) = (e i).times` from some `M` on; (D2)(ii)
  gives point convergence in `C` of the images (identity on points), hence within the window
  `(a, 0)` of the tail from `M` (`restrictCorrespondence_pointConvergesWithin_of_mem`), whose
  `Setting` is the proved (W1) `limitRowSlabLimitOnSetting`; `IsThm1528RadiusOn` gives the
  limit of the row radii, which are the source radii.

`limitRowSlabLimitOnPoleOriginalData_of_rightNullTransport` is (W3a-D) over (D2) alone.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'` or its
consumers, `NashRowOriginalRadius*` or `Lem_tdrrm`(g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(D3) proved: assembly of the distance and radius clauses of (W3a-D).** -/
theorem limitRowPoleOriginalAssembly : LimitRowPoleOriginalAssemblyStatement E := by
  intro _ Y Z hTZ S hS φ R C hZ rad hrad hTinf pinf D Sol hi hf K hK hT hslab hradeq e he
    hslice hcomp C' hd hp
  classical
  obtain ⟨-, hRt, -, -, hsing, -, -, hconv⟩ := id hZ
  obtain ⟨_, hsub⟩ := hsing
  have hνR : R.conjugate = R.flow.conjugateHeatKernelOfGreatest hTinf pinf :=
    thm1528_conjugate_eq_poleKernel R hTinf hsub pinf
  have hRS (i : ℕ) : R.times ⊆ Icc (Z (φ i)).shiftStart 0 := by
    rw [hRt]
    exact limitRowPole_Ioc_subset_slab (Z (φ i)) (hS (φ i))
  refine ⟨fun a b hab => ⟨Eventually.of_forall fun i => hab.trans ((hRS i).trans (hslab i)),
    ?_⟩, ?_⟩
  · have hab' : Icc a b ⊆ Ioc (-S) 0 := hRt ▸ hab
    have h := hd (fun o => (limitRowFamilyOn Z φ R o).conjugate)
      (fun i => (metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest
        (hT i) ((Z (φ i)).p : ModelChanged E (Z (φ i)).M)) hcomp a b
      (by simpa only [empty_inter] using (hconv a b hab').2.2)
    rw [← hνR]
    exact h
  · intro z hz t x hpt
    have htt : Tendsto (fun i => ((t i : ℝ))) atTop (𝓝 (z.time : ℝ)) := hpt.1
    have hzS : -S < (z.time : ℝ) := ((Set.ext_iff.mp hRt _).mp z.time.2).1
    set a : ℝ := ((z.time : ℝ) - S) / 2 with ha
    have hSa : -S < a := by rw [ha]; linarith
    have hza : (z.time : ℝ) ∈ Ioo a 0 := ⟨by rw [ha]; linarith, hz⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htt.eventually (isOpen_Ioo.mem_nhds hza))
    have hSet := (limitRowSlabLimitOnSetting (E := E) Z S hS φ R C hZ a hSa.le M).2
    have htE (i : ℕ) (hi : M ≤ i) : (t i : ℝ) ∈ (e i).times := by
      rw [he i, LimitRow.shiftStart_eq_neg_inv]
      have h1 := hS (φ i)
      have h2 := hM i hi
      exact ⟨by linarith [h2.1], h2.2⟩
    let y : ∀ o, (limitRowFamilyOn Z φ R o).flow.SpaceTime := fun o => match o with
      | none => z
      | some i => if h : (t i : ℝ) ∈ (e i).times then (e i).image ⟨t i, x i⟩ h
        else Classical.choice (Z (φ i)).slabPair_spaceTime_nonempty
    have hy (i : ℕ) (hi : M ≤ i) : y (some i) = (e i).image ⟨t i, x i⟩ (htE i hi) :=
      dite_eq_left (htE i hi)
    have hC : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ :=
      hp _ _ ∅ hpt y rfl (eventually_atTop.mpr ⟨M, fun i hi => ⟨htE i hi, hy i hi⟩⟩)
    have hCM := (Correspondence.pointConvergesWithin_reindex_add_iff C (fun o => (y o).time)
      (fun o => (y o).point) M).mpr hC
    have hmem : ∀ o : Option ℕ, ((y (o.map (fun k => k + M))).time : ℝ) ∈ Ioo a 0 := by
      intro o
      cases o with
      | none => exact hza
      | some k =>
        change ((y (some (k + M))).time : ℝ) ∈ Ioo a 0
        rw [hy _ (Nat.le_add_left M k)]
        exact hM _ (Nat.le_add_left M k)
    have hWin := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTailOn Z φ R M)
      (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)
      (fun o => (y (o.map (fun k => k + M))).time) hmem
      (fun o => (y (o.map (fun k => k + M))).point) ∅ hCM
    let W : ∀ o, (limitRowWindowOn Z φ R M a o).flow.SpaceTime := fun o =>
      ⟨⟨((y (o.map (fun k => k + M))).time : ℝ),
        ⟨⟨(limitRowTailOn Z φ R M o).subset (y (o.map (fun k => k + M))).time.2, hmem o⟩,
          (y (o.map (fun k => k + M))).time.2⟩⟩, (y (o.map (fun k => k + M))).point⟩
    have hR1 := hrad a M hSa hSet z hza W rfl hWin
    have hf : Tendsto (fun k => curvatureRadius (Sol (k + M)) (x (k + M)) (t (k + M))) atTop
        (𝓝 (rad z)) := by
      refine hR1.congr fun k => ?_
      change curvatureRadius (Z (φ (k + M))).S
        ((y (some (k + M))).point.val : (Z (φ (k + M))).M)
        ((Z (φ (k + M))).T + ((y (some (k + M))).time : ℝ)) = _
      rw [hy _ (Nat.le_add_left M k), hradeq]
      exact congrArg (fun p => curvatureRadius (Z (φ (k + M))).S p
        ((Z (φ (k + M))).T + (t (k + M) : ℝ)))
        (hslice (k + M) ⟨t (k + M), htE _ (Nat.le_add_left M k)⟩ (x (k + M)))
    exact (tendsto_add_atTop_iff_nat M).mp hf

/-- **(W3a-D) over (D2) alone**: (D1) `limitRowFullRowSource` and (D3)
`limitRowPoleOriginalAssembly` are proved. -/
theorem limitRowSlabLimitOnPoleOriginalData_of_rightNullTransport
    (h2 : RightNullTransportStatement) : LimitRowSlabLimitOnPoleOriginalDataStatement E :=
  limitRowSlabLimitOnPoleOriginalData_of_children limitRowFullRowSource h2
    limitRowPoleOriginalAssembly

end RicciFlow.Bamler.Structure
