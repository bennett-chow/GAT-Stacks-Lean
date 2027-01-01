/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSmoothDensity
import RicciFlow.VolumeDichotomy.ClosedRegularSliceDensitySmoothness
import RicciFlow.VolumeDichotomy.ClosedRegularChartPositiveDensity

/-! # Positive smooth representatives for the physical densities on a common chart -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

private theorem regularChart_density_pos_on_interior {I : Set ℝ} (Q : MetricFlowPair.{u} I)
    (hI : Q.times.OrdConnected) (φ : Q.flow.RegularChart) (z : ℝ × φ.Carrier)
    (hz : z.1 ∈ interior φ.times) : 0 < pullFun φ id (nonterminalDensity hI Q.conjugate) z := by
  have H := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp H
  obtain ⟨s, hls, hst⟩ := exists_between hl
  obtain ⟨q, htq, hqr⟩ := exists_between hr
  simp only [SmoothConvergence.pullFun, dite_eq_left (interior_subset hz), id_eq]
  exact nonterminalDensity_pos_of_mem_regularPart Q hI
    ⟨φ, mem_nhdsWithin_of_mem_nhds H, (z.2, ⟨z.1, interior_subset hz⟩), rfl⟩
    ⟨s, φ.times_subset (hsub ⟨hls, hst.trans hr⟩), hst⟩
    ⟨q, φ.times_subset (hsub ⟨hl.trans htq, hqr⟩), htq⟩

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

open Classical in
/-- The same row threshold gives smooth positive physical kernels throughout the
strict interior, together with a smooth positive limit there. -/
theorem original_window_actual_density_positive_smooth {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let hI (o : Option ℕ) : (R o).times.OrdConnected := (htimes _).symm ▸ ordConnected_Ioo
    let S := {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}
    let k (i : ℕ) (z : ℝ × K.lim.Carrier) :=
      if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
        (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0
    let v := pullFun K.lim id (nonterminalDensity (hI none) (R none).conjugate)
    (ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ v S ∧ ∀ z ∈ S, 0 < v z) ∧
      ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod (𝓡 K.lim.dim)) 𝓘(ℝ) ∞ (k i) S ∧
        ∀ z ∈ S, 0 < k i z := by
  classical
  intro R hI S k v
  refine ⟨⟨closedRegularChart_density_smooth_on_interior _ _ _,
    fun z hz => regularChart_density_pos_on_interior (R none) (hI none) K.lim z hz⟩, ?_⟩
  filter_upwards [K.eventually_embedding, P.original_window_actual_density_eventually_eq
    hbh htimes σ hσ K] with i he hsame
  let e (z : ℝ × K.lim.Carrier) : ℝ × (K.chart i).Carrier := (z.1, K.toCarrier i z.2)
  have hmap : MapsTo e S {z | z.1 ∈ interior (K.chart i).times} :=
    fun _ hz => interior_mono he.1 hz
  have h := closedRegularChart_density_smooth_on_interior (hI (some i))
    (R (some i)).conjugate (K.chart i)
  refine ⟨(h.comp (contMDiff_fst.prodMk (he.2.2.contMDiff.comp contMDiff_snd)).contMDiffOn
    hmap).congr hsame, ?_⟩
  intro z hz
  exact lt_of_lt_of_eq (regularChart_density_pos_on_interior (R (some i)) (hI (some i))
    (K.chart i) (e z) (hmap hz)) (hsame hz).symm

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
