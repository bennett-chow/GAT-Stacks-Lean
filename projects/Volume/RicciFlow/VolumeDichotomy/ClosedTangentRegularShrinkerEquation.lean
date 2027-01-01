/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartSolitonTensor
import RicciFlow.VolumeDichotomy.ClosedTangentOriginalChartDefect
import RicciFlow.VolumeDichotomy.ClosedRegularChartSolitonContinuity

/-! # The shrinking soliton equation on a regular chart of the selected closed rows -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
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

set_option maxHeartbeats 800000 in
-- Both tensor limits use the same dependent chart, density and time-window proofs.
/-- The literal unit-scale almost-selfsimilar rows yield the shrinking soliton
tensor equation at every point of the specified chart before the pole.
The potential uses the distinguished density of the same limiting flow. -/
theorem tangent_regular_chart_shrinker_equation {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : W) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let g := (K.lim.metric t).restrictOpen W
    let f (y : W) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    metricRicciAt g x + hessTensorAt g f x = (1/(2*(0-t))) • metricTensor0S g x := by
  intro R hI v g f
  let : Nonempty W := ⟨x⟩
  obtain ⟨l₀, r₀, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  obtain ⟨l, hl₀, hlt⟩ := exists_between hl
  obtain ⟨r, htr, hrr₀⟩ := exists_between hr
  have hlr := hlt.trans htr
  have hband : Icc l r ⊆ interior K.lim.times := fun _ hz =>
    hsub ⟨hl₀.trans_le hz.1, hz.2.trans_lt hrr₀⟩
  have hrneg := ((htimes none).le
    (K.lim.times_subset (interior_subset (hband (right_mem_Icc.mpr hlr.le))))).2.trans_le hb
  let G (s : ℝ) := (K.lim.metric s).restrictOpen W
  let pot (s : ℝ) (y : W) := -Real.log (v (s,y.val)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-s))
  let err (s : ℝ) (y : W) := normSq0S (G s) y 2 (metricRicciAt (G s) y +
    hessTensorAt (G s) (pot s) y - (1/(2*(0-s))) • metricTensor0S (G s) y)
  have pos := (P.original_window_actual_density_positive_smooth hb htimes σ hσ K).1
  have hc : ContinuousOn (uncurry err) (Ioo l r ×ˢ univ) :=
    (closedRegular_chart_soliton_defect_continuous K.lim W hlr hrneg hband
      (Module.finrank ℝ E) v pos.1 pos.2).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hz := P.original_tangent_chart_soliton_defect_zero hε hgood hb htimes σ hσ K
    W id strictMono_id hlr hrneg isOpen_Ioo Ioo_subset_Icc_self
    ((Ioo_subset_Icc_self.trans hband).trans interior_subset) err hc
    (fun s hs y => P.original_window_soliton_tensor_tendsto hb htimes σ hσ K W
      (hband (Ioo_subset_Icc_self hs)) y) t ⟨hlt,htr⟩ x
  exact sub_eq_zero.mp ((normSq0S_eq_zero_iff g x 2 _).mp hz)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
