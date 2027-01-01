/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityChart
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityOriginal
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityContinuity

/-! # The scalar selfsimilar identity for the actual regular tangent charts

This is the scalar equation of Bamler III, arXiv v2,
Thm_limit_from_selfsimilar, eq_soliton_eq_limit_2, with the constant selected
from the source unit Nash anchors. Identifying that constant with the limit's
Nash entropy, the tensor equation and global soliton geometry are separate.
-/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual selected unit tests and source Nash limit imply the scalar
selfsimilar identity at every point of the prescribed original regular
chart. No scalar-bracket convergence or comparison premise is assumed. -/
theorem tangent_regular_chart_scalar_selfsimilarity {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : V) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let g := (K.lim.metric t).restrictOpen V
    let f (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    perelmanDifferentialBracket g (0-t) f x = W := by
  intro R hI v g f
  let : Nonempty V := ⟨x⟩
  obtain ⟨l₀, r₀, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_interior.mem_nhds ht)
  obtain ⟨l, hl₀, hlt⟩ := exists_between hl
  obtain ⟨r, htr, hrr₀⟩ := exists_between hr
  have hlr := hlt.trans htr
  have hband : Icc l r ⊆ interior K.lim.times := fun _ hz =>
    hsub ⟨hl₀.trans_le hz.1, hz.2.trans_lt hrr₀⟩
  have hrneg := ((htimes none).le
    (K.lim.times_subset (interior_subset (hband (right_mem_Icc.mpr hlr.le))))).2.trans_le hb
  let G (s : ℝ) := (K.lim.metric s).restrictOpen V
  let pot (s : ℝ) (y : V) := -Real.log (v (s,y.val)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-s))
  let bracket (s : ℝ) (y : V) := perelmanDifferentialBracket (G s) (0-s) (pot s) y
  have positive := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have hc : ContinuousOn (uncurry bracket) (Ioo l r ×ˢ univ) :=
    closedRegular_chart_scalar_bracket_continuous K.lim V hlr hrneg hband
      (Module.finrank ℝ E) v positive.1 positive.2
  exact P.original_tangent_chart_scalar_bracket_eq hε hgood hW hb htimes σ hσ K V
    id strictMono_id hlr hrneg isOpen_Ioo Ioo_subset_Icc_self
    ((Ioo_subset_Icc_self.trans hband).trans interior_subset) bracket hc
    (fun s hs y => P.original_window_scalar_bracket_tendsto hb htimes σ hσ K V
      (hband (Ioo_subset_Icc_self hs)) y) t ⟨hlt,htr⟩ x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
