/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevCaptureStaticPersistenceSubseq

/-! # Along: the selected radius along a family indexed by the selection sequence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (a) (l.4743).

`thm1560SlabRadiusAlongSelection` proves `Thm1560SlabRadiusAlongSelectionStatement`
(`WeakBckwdsDevSubseqBandFloor.lean`): a far tail of the family is a window family of a far tail
of `φ ∘ ψ` on the window `(t(z) - 1, 0)` (`restrictCorrespondence_pointConvergesWithin_of_mem`,
`selbr_window_transport_symm`), so its slab radii tend to `r̃(z)` by the window clause of `r̃`.

`weakBckwdsDevCaptureStaticPersistence'_of_rowFloor'_drift''` is then the unchanged 3b′-S′ over
the kernel identity, b1-i′ and Drift′ only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Along** (Bamler III, `Lem_tdrrm` (a), l.4743). On the window `(t(z) - 1, 0)` and a tail
`N` of `φ ∘ ψ` with its `Setting`, beyond which the family times lie in the window, the tail
`k ↦ (p (k + N), s (k + N))` is a window family converging to `z`; the window clause of `r̃`
gives the limit `r̃(z)` of its slab radii. -/
theorem thm1560SlabRadiusAlongSelection : Thm1560SlabRadiusAlongSelectionStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad s p z hz0 hconv
  have hψ : StrictMono ψ := hRad.1
  set a : ℝ := (z.time : ℝ) - 1 with ha
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hs.eventually (Ioo_mem_nhds (by linarith : a < (z.time : ℝ)) hz0))
  obtain ⟨N₀, hN₀⟩ :=
    IsLimitRowSlabLimit.exists_setting_restrict hlim (isLimitRowSlabLimit_subseq hZ hψ) a
  set N := max N₀ K with hNdef
  obtain ⟨hlt', hS'⟩ := hN₀ N (le_max_left _ _)
  obtain ⟨xs, hxs, hc⟩ := hconv
  have hNm : StrictMono (fun k : ℕ => k + N) := fun _ _ h => Nat.add_lt_add_right h N
  have hc' := pointConvergesWithin_reindex_comp hNm hc
  set g : ℕ → ℕ := ψ ∘ fun k => k + N with hg
  have ht : ∀ o : Option ℕ,
      ((extend (P := fun o => limitRowFamily Z φ R (o.map g)) z (fun k => xs (k + N)) o).time :
        ℝ) ∈ Ioo a 0 := by
    intro o
    cases o with
    | none =>
      change (z.time : ℝ) ∈ Ioo a 0
      exact ⟨by linarith, hz0⟩
    | some k =>
      change ((xs (k + N)).time : ℝ) ∈ Ioo a 0
      rw [(hxs (k + N)).1]
      exact hK (k + N) (le_trans (le_max_right N₀ K) (Nat.le_add_left N k))
  have hres := restrictCorrespondence_pointConvergesWithin_of_mem
    (fun o => limitRowFamily Z φ R (o.map g)) (C.reindex (Option.map g)) (Ioo a 0)
    (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map g)) z
      (fun k => xs (k + N)) o).time) ht
    (fun o => (extend (P := fun o => limitRowFamily Z φ R (o.map g)) z
      (fun k => xs (k + N)) o).point) ∅ hc'
  let Wd : ∀ o : Option ℕ, ((limitRowFamily Z φ R (o.map g)).restrict
      (inter_subset_left : _ ∩ Ioo a 0 ⊆ _)).flow.SpaceTime := fun (o : Option ℕ) =>
    ⟨⟨(extend (P := fun o => limitRowFamily Z φ R (o.map g)) z (fun k => xs (k + N)) o).time,
      ⟨⟨(limitRowFamily Z φ R (o.map g)).subset
          (extend (P := fun o => limitRowFamily Z φ R (o.map g)) z
            (fun k => xs (k + N)) o).time.2, ht o⟩,
        (extend (P := fun o => limitRowFamily Z φ R (o.map g)) z
          (fun k => xs (k + N)) o).time.2⟩⟩,
      (extend (P := fun o => limitRowFamily Z φ R (o.map g)) z (fun k => xs (k + N)) o).point⟩
  have hWd : (restrictIndexedCorrespondence (fun o => limitRowFamily Z φ R (o.map g))
      (C.reindex (Option.map g)) (Ioo a 0)).PointConvergesWithin
      (fun o => (Wd o).time) (fun o => (Wd o).point) (∅ ∩ Ioo a 0) := hres
  let X₁ : ∀ o, (limitRowWindow Z (φ ∘ ψ) R N a o).flow.SpaceTime := fun o =>
    match o with
    | none => Wd none
    | some k => Wd (some k)
  have hX : HEq X₁ Wd := by
    refine Function.hfunext rfl fun o o' ho => ?_
    obtain rfl := eq_of_heq ho
    cases o <;> rfl
  have hgg : (fun o => Option.map ψ (Option.map (fun k => k + N) o)) = Option.map g := by
    funext o
    cases o <;> rfl
  have hconv₁ := selbr_window_transport_symm (W := Ioo a 0) (J := ∅ ∩ Ioo a 0) C
    (Option.map ψ) (Option.map (fun k => k + N)) (Option.map g) hgg
    (thm1528_subseq_domains_eq Z φ ψ) (thm1528_subseq_family_heq Z φ ψ R)
    (thm1528SubseqCorrespondence_heq Z φ R C ψ) hX hWd
  have hT := hRad.2 z a N hlt' hS' X₁ rfl hconv₁
  refine (tendsto_add_atTop_iff_nat N).mp (hT.congr fun k => ?_)
  change selbrSlabRadius Z R (φ (ψ (k + N))) (xs (k + N)).point.val ((xs (k + N)).time : ℝ) = _
  rw [(hxs (k + N)).1, (hxs (k + N)).2]

/-- **3b′-S′ over the kernel identity, b1-i′ and Drift′.** Along is
`thm1560SlabRadiusAlongSelection`. -/
theorem weakBckwdsDevCaptureStaticPersistence'_of_rowFloor'_drift''
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E)
    (hdrift : WeakBckwdsDevRowRadialDriftStatement'.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E :=
  weakBckwdsDevCaptureStaticPersistence'_of_rowFloor'_drift' hK hrow
    thm1560SlabRadiusAlongSelection hdrift

end RicciFlow.Bamler.Structure
