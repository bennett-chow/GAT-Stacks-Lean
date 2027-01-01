/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPrescribedWindowForwardKernelTest
import RicciFlow.VolumeDichotomy.ClosedCompactLaterPoleTests
import RicciFlow.VolumeDichotomy.ClosedRegularCaloricCompactConvergence

/-! # The original two-point kernel solves the forward equation in the later regular pole -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

open Classical in
/-- At each fixed earlier regular point the original ordinary kernel is smooth and caloric
in the later regular pole. A sequence of compact unit-mass tests on the prescribed earlier
chart recovers its spacetime derivatives on a common subsequence. -/
theorem original_window_ordinary_kernel_forward_caloric {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ s (hs : s ∈ interior K.lim.times) (w : K.lim.Carrier),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∀ c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s)
          (P.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.seq = σ ∘ θ →
        (∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val) →
        ∀ (B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
          ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
            (Option.map σ)) ∅) (W' : Opens B.lim.Carrier) [Nonempty W'] [SigmaCompactSpace W']
          {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < h →
          Ioo l₀ r₀ ⊆ B.lim.times → ∀ p : c.domain,
          let Z (y : c.domain) := K.lim.toSpaceTime (y.val,⟨s,interior_subset hs⟩)
          let V := regularChartOpenVolume K.lim s c.domain
          let k (z : (R none).flow.SpaceTime) (y : c.domain) :=
            (R none).flow.regularPartHeatKernel z (Z y)
          let v := pullFun B.lim id (fun z => k z p)
          let D := Ioo l r ×ˢ (W' : Set B.lim.Carrier)
          ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim)) 𝓘(ℝ) ∞ v D ∧
            (∀ t ∈ Ioo l r, ∀ x : W', let g := (B.lim.metric t).restrictOpen W'
              HasDerivAt (fun t' => v (t',x.val))
                (laplacian (LeviCivita g) g (fun y : W' => v (t,y.val)) x) t) ∧
            ∃ (C : Set c.domain) (φ : ℕ → c.domain → ℝ) (α : ℕ → ℕ), IsCompact C ∧
              (∀ j, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (φ j) ∧ 0 ≤ φ j ∧ tsupport (φ j) ⊆ C ∧
                (∫ y, φ j y ∂V) = 1) ∧
              (∀ U ∈ 𝓝 p, ∀ᶠ j in atTop, tsupport (φ j) ⊆ U) ∧ StrictMono α ∧
              let F j := pullFun B.lim id (fun z => ∫ y in tsupport (φ j), k z y * φ j y ∂V)
              ∀ e : OpenPartialHomeomorph (ℝ × B.lim.Carrier)
                (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin B.lim.dim))))),
                ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ
                  (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin B.lim.dim)))))
                  (𝓘(ℝ).prod (𝓡 B.lim.dim)) ∞ e.symm e.target →
                  MapCInfConvergenceOnCompacts (e.target ∩ e.symm ⁻¹' D)
                    (fun j z => F (α j) (e.symm z)) (fun z => v (e.symm z)) := by
  classical
  intro R θ hθ s hs w τ μ c hseq he B W hne hsig l₀ r₀ l r hl hr hlr hsl hrh hwide
    p Z V k v D
  let hI : (R none).times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
  have past (q : ℝ) (hq : q ∈ (R none).times) : ∃ z ∈ (R none).times, z < q := by
    have win := (htimes none).le hq
    obtain ⟨z,haz,hzq⟩ := exists_between win.1
    exact ⟨z,(htimes none).ge ⟨haz,hzq.trans win.2⟩,hzq⟩
  obtain ⟨C,φ,compact,tests,shrinks,conv⟩ :=
    closedRegularChart_ordinary_kernel_limit_of_compact_tests (R none).flow hI past K.lim
      ⟨s,interior_subset hs⟩ hs c.domain p
  let q j (z : (R none).flow.SpaceTime) := ∫ y in tsupport (φ j), k z y * φ j y ∂V
  let F j := pullFun B.lim id (q j)
  have each (j : ℕ) := P.original_window_forward_equation_for_compact_kernel_tests hbh htimes
    σ hσ K θ hθ s hs w c hseq he B W hl hr hlr hsl hrh hwide
    (fun _ => φ j) (φ j) (tsupport (φ j)) (compact.of_isClosed_subset (isClosed_tsupport _)
      (tests j).2.2.1) (.of_forall fun _ => (tests j).1)
    (.of_forall fun _ _ h => image_eq_zero_of_notMem_tsupport h)
    (fun _ hu _ => ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hu⟩)
  have loc (A : Set (ℝ × B.lim.Carrier)) (sub : A ⊆ D) (cp : IsCompact A) :
      TendstoUniformlyOn F v atTop A := by
    apply closedRegularChart_compact_future_pole_pullback B.lim s q _ conv cp
    intro z hz
    have t := (sub hz).1
    exact ⟨hwide ⟨hl.1.trans t.1,t.2.trans hr.2⟩,hsl.trans_lt (hl.1.trans t.1)⟩
  let : SecondCountableTopology B.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin B.lim.dim)) B.lim.Carrier
  obtain ⟨_,_,geo⟩ := closedChart_exists_ricci_slab_tail B hlr (fun t ht =>
    hwide ⟨hl.1.trans_le ht.1, ht.2.trans_lt hr.2⟩)
  obtain ⟨sm,heat,α,hα,jets⟩ := closedRegularChart_caloric_limit_of_compact_convergence W hlr
    (fun t => (B.lim.metric t).restrictOpen W) (geo W).2.1 F v
    (fun j => (each j).1) (fun j => (each j).2) loc
  exact ⟨sm,heat,C,φ,α,compact,tests,shrinks,hα,jets⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
