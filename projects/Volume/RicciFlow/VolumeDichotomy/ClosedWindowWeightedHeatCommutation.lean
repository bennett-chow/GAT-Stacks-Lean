/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalChartPointwiseCommutation
import RicciFlow.VolumeDichotomy.ClosedPrescribedPropagatedBracket
import RicciFlow.VolumeDichotomy.ClosedPrescribedWindowPotentialJets
import RicciFlow.VolumeDichotomy.ClosedTerminalWeightedLaplacian
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSliceHeatAction

/-! # The ordinary kernel intertwines the two age-weighted drift Laplacians on chart tests -/
noncomputable section
open Function Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Geometry RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

open Classical in
/-- The two age-weighted drift Laplacians intertwine through the ordinary kernel
on every compact initial chart test on the prescribed comparison maps. -/
def OriginalWindowWeightedLaplacianCommutation {a b : ℝ}
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) : Prop :=
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let hI : (restrictFamily P.poleRows (Ioo a b) none).times.OrdConnected :=
      (htimes none).symm ▸ ordConnected_Ioo
    let dens := nonterminalDensity hI (restrictFamily P.poleRows (Ioo a b) none).conjugate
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
            (Option.map σ)) ∅) (w' : B.lim.Carrier) (d : ℝ) (hd : d ∈ interior B.lim.times),
          let η : (R none).times := ⟨d, B.lim.times_subset (interior_subset hd)⟩
          let ν := ((R none).conjugate.probability η : Measure ((R none).flow.Slice η))
          ∀ c' : RegularSliceComparison (B.lim.metric d) w' (fun i => P.metric i d)
              (P.sliceKernel d) (fun A => ν.real (B.lim.slice ⟨d,interior_subset hd⟩ '' A)),
            c'.seq = c.seq →
            (∀ i, ∃ hi : d ∈ (B.chart (θ i)).times, ∀ y : c'.domain,
              c'.embed i y = ((B.chart (θ i)).slice ⟨d,hi⟩ (B.toCarrier (θ i) y.val)).val) →
            ∀ {l₀ r₀ l r : ℝ}, l ∈ Ioo l₀ r₀ → r ∈ Ioo l₀ r₀ → l < r → s ≤ l₀ → r₀ < 0 →
          d ∈ Ioo l r →
          Ioo l₀ r₀ ⊆ B.lim.times →
          ∀ (φ : c.domain → ℝ), ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
          let g₀ := (K.lim.metric s).restrictOpen c.domain
          let g₁ := (B.lim.metric d).restrictOpen c'.domain
          let f₀ (y : c.domain) := -Real.log (pullFun K.lim id dens (s,y.val)) -
            (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-s))
          let f₁ (x : c'.domain) := -Real.log (pullFun B.lim id dens (d,x.val)) -
            (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-d))
          let H (ξ : c.domain → ℝ) (x : c'.domain) := ∫ y in tsupport φ,
            (R none).flow.regularPartHeatKernel (B.lim.toSpaceTime (x.val,⟨d,interior_subset hd⟩))
              (K.lim.toSpaceTime (y.val,⟨s,interior_subset hs⟩)) * ξ y
                ∂regularChartOpenVolume K.lim s c.domain
          let ξ (y : c.domain) := (0-s) * (laplacian (LeviCivita g₀) g₀ φ y -
            g₀.inner y (gradientFun g₀ f₀ y) (gradientFun g₀ φ y))
          (fun x : c'.domain => (0-d) * (laplacian (LeviCivita g₁) g₁ (H φ) x -
            g₁.inner x (gradientFun g₁ f₁ x) (gradientFun g₁ (H φ) x))) = H ξ


open Classical in
/-- On two prescribed regular comparison charts of an almost-selfsimilar
closed presentation, the ordinary two-point heat integral intertwines the
age-weighted drift Laplacians. Both potentials are the normalized logarithms
of the distinguished density, and the comparison holds at every later chart point. -/
theorem original_window_weighted_laplacian_heat_commutation {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    P.OriginalWindowWeightedLaplacianCommutation htimes σ K := by
  unfold OriginalWindowWeightedLaplacianCommutation
  intro R hI dens θ hθ s hs w τ μ c hseq he B w' d hd η ν c' hseq' he'
    l₀ r₀ l r hl hr hlr hsl hrh hmid hwide φ smooth compact g₀ g₁ f₀ f₁ H ξ
  let : Nonempty c.domain := ⟨⟨w,c.contains⟩⟩
  let : Nonempty c'.domain := ⟨⟨w',c'.contains⟩⟩
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  let : SigmaCompactSpace c'.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 B.lim.dim) c'.domain.isOpen)
  let : ν.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr
    ((R none).fullSupport η)
  have dw := (htimes none).le (B.lim.times_subset (interior_subset hd))
  have sd : s < d := hsl.trans_lt (hl.1.trans hmid.1)
  have neg : d < 0 := dw.2.trans_le hb
  have acc : IsLeftAccumulationTime (R none).times d :=
    isLeftAccumulationTime_of_Ioo_subset dw.1 (fun q hq => (htimes none).ge ⟨hq.1,hq.2.trans dw.2⟩)
  have hmetric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (c'.seq i) s) (c.embed i) (c.localDiffeo i)) g₀ g₀ := by
    rw [hseq']
    exact c.metric
  apply P.original_compact_chart_pointwise_heat_commutation hε good sd neg
    (B.lim.slice ⟨d,interior_subset hd⟩) (B.lim.isOpenEmbedding_slice (interior_subset hd) acc)
    ν (B.lim.metric d) w' c' g₀ c.embed c.localDiffeo c.injective hmetric φ smooth compact
  · let U i := kernelEvolution (P.metric (c'.seq i)) (P.originalKernel (c'.seq i)) s
      ((c.embed i).extend φ 0) d
    let Y i := kernelPotential (P.metric (c'.seq i)) (P.originalKernel (c'.seq i)) d 0
      (P.pole (c'.seq i))
    have fixed : TendstoLocallyUniformly (fun _ : ℕ => φ) φ atTop :=
      fun _ hu _ => ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
    obtain ⟨hU,sU,jU⟩ := P.original_window_heat_slice_jets_on_prescribed_embeddings hb htimes σ hσ K
      θ hθ s hs w c hseq he B w' d hd c' hseq' he' hl hr hlr hsl hrh hmid hwide
      (fun _ => φ) φ (tsupport φ) compact (.of_forall fun _ => smooth)
      (.of_forall fun _ _ h => image_eq_zero_of_notMem_tsupport h) fixed
    obtain ⟨hY,sY,jY⟩ := P.original_window_potential_jets_on_prescribed_embeddings hb htimes σ hσ B
      θ hθ c'.domain hd c'.embed he'
    apply closedTangent_actual_terminal_weighted_laplacian (0-d) (fun i => P.metric (c'.seq i) d)
      g₁ c'.embed c'.localDiffeo c'.metric ![Y,U] ![f₁,H φ]
    · filter_upwards [sU,sY] with i ui yi j
      fin_cases j
      · simpa only [Matrix.cons_val_zero,Y,hseq',hseq,comp_apply] using! yi
      · exact ui
    · intro j
      fin_cases j
      · exact hY
      · exact hU
    · intro j x
      fin_cases j
      · simpa only [Matrix.cons_val_zero,Y,hseq',hseq,comp_apply] using! jY x
      · exact jU x
  · have left := P.original_window_potential_jets_on_prescribed_embeddings hb htimes σ hσ K
      θ hθ c.domain hs c.embed he
    have sξ : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ ξ := contMDiff_const.mul
      ((contMDiff_laplacian_leviCivita g₀ smooth).sub (contMDiff_g_inner_of_smooth_sections g₀
        ⟨_,gradientFun_smooth g₀ left.1⟩ ⟨_,gradientFun_smooth g₀ smooth⟩))
    have supportξ (x : c.domain) (hx : x ∉ tsupport φ) : ξ x = 0 := by
      obtain ⟨lap,grad⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g₀) g₀
        (notMem_tsupport_iff_eventuallyEq.mp hx)
      simp only [ξ,lap,grad,map_zero,sub_zero,mul_zero]
    have fixed : TendstoLocallyUniformly (fun _ : ℕ => ξ) ξ atTop :=
      fun _ hu _ => ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
    have reference := P.original_window_slice_heat_on_prescribed_embeddings hb htimes σ hσ K
      θ hθ s hs w c hseq he B w' d hd c' hseq' he' hl hr hlr hsl hrh hmid hwide
      (fun _ => ξ) ξ (tsupport φ) compact (.of_forall fun _ => sξ)
      (.of_forall fun _ => supportξ) fixed
    have err := P.original_window_propagated_bracket_on_prescribed_maps hb htimes σ hσ K θ hθ
      c.domain hs c.embed he φ smooth compact
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro δ pos x
    obtain ⟨O,nb,close⟩ := Metric.tendstoLocallyUniformly_iff.mp reference.2 (δ/2) (half_pos pos) x
    refine ⟨O,nb,?_⟩
    filter_upwards [close,err (δ/2) (half_pos pos)] with i ci ei y hy
    have bound := ei d ⟨sd.le,neg.le⟩ (c'.embed i y)
    apply (dist_triangle _ (kernelEvolution (P.metric (c'.seq i)) (P.originalKernel (c'.seq i))
      s ((c.embed i).extend ξ 0) d (c'.embed i y)) _).trans_lt
    apply (add_lt_add (ci y hy) _).trans_eq (add_halves δ)
    rw [Real.dist_eq, abs_sub_comm]
    let ev (n : ℕ) (u : N → ℝ) := kernelEvolution (P.metric n) (P.originalKernel n) s u d
      (c'.embed i y)
    let initial := (c.embed i).extend φ 0
    let bracket (n : ℕ) (x : N) := (0-s) * (sliceLaplacian (P.metric n) s initial x -
      (P.metric n s).inner x
        (gradientFun (P.metric n s) (kernelPotential (P.metric n) (P.originalKernel n) s 0
          (P.pole n)) x) (gradientFun (P.metric n s) initial x))
    change |ev (c'.seq i) (bracket (c'.seq i)) - ev (c'.seq i) ((c.embed i).extend ξ 0)| < δ/2
    rw [show c'.seq i = σ (θ i) from congrFun (hseq'.trans hseq) i]
    exact bound

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
