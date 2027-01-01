/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedWindowWeightedHeatCommutation
import RicciFlow.VolumeDichotomy.ClosedOriginalForwardRegularKernel
import RicciFlow.VolumeDichotomy.ClosedTangentEarlierKernelAdjointDensity
import RicciFlow.VolumeDichotomy.ClosedFixedSliceDriftOperatorLimit

/-! # The infinitesimal dilation law at the two actual ordinary heat-kernel poles -/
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
/-- The differential equation for the regular two-point kernel, in both physical pole
times and both soliton drift directions, on the prescribed comparison charts. -/
def OriginalWindowTwoPointKernelDilationLaw {a b : ℝ}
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
          ∀ (y : c.domain) (x : c'.domain),
          let g₀ := (K.lim.metric s).restrictOpen c.domain
          let g₁ := (B.lim.metric d).restrictOpen c'.domain
          let f₀ (y : c.domain) := -Real.log (pullFun K.lim id dens (s,y.val)) -
            (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-s))
          let f₁ (x : c'.domain) := -Real.log (pullFun B.lim id dens (d,x.val)) -
            (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-d))
          let Z (p : c.domain) := K.lim.toSpaceTime (p.val,⟨s,interior_subset hs⟩)
          let X := B.lim.toSpaceTime (x.val,⟨d,interior_subset hd⟩)
          let k := (R none).flow.regularPartHeatKernel
          let v := pullFun B.lim id (fun z => k z (Z y))
          let u := K.lim.chartValue (k X)
          (0-d) * (deriv (fun t => v (t,x.val)) d -
            g₁.inner x (gradientFun g₁ f₁ x)
              (gradientFun g₁ (fun z : c'.domain => v (d,z.val)) x)) +
            (0-s) * (deriv (fun t => u t y.val) s - g₀.inner y
              (gradientFun g₀ (fun z : c.domain => u s z.val) y) (gradientFun g₀ f₀ y)) =
              (Module.finrank ℝ E : ℝ)/2 * k X (Z y)

set_option maxHeartbeats 1500000 in
-- The commutation and adjoint identities use two dependent comparison charts.
open Classical in
/-- The actual ordinary kernel satisfies its pointwise infinitesimal scaling equation at
every prescribed earlier and later regular chart point of an almost-selfsimilar closed limit. -/
theorem original_window_two_point_kernel_dilation_law {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    P.OriginalWindowTwoPointKernelDilationLaw htimes σ K := by
  unfold OriginalWindowTwoPointKernelDilationLaw
  classical
  intro R hI dens θ hθ s hs w τ μ c hseq he B w' d hd η ν c' hseq' he'
    l₀ r₀ l r hl hr hlr hsl hrh hmid hwide y x g₀ g₁ f₀ f₁ Z X k v u
  let : Nonempty c.domain := ⟨⟨w,c.contains⟩⟩
  let : Nonempty c'.domain := ⟨⟨w',c'.contains⟩⟩
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  let : SigmaCompactSpace c'.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 B.lim.dim) c'.domain.isOpen)
  let : MeasurableSpace c.domain := borel c.domain
  let : BorelSpace c.domain := ⟨rfl⟩
  let V := regularChartOpenVolume K.lim s c.domain
  let : IsFiniteMeasureOnCompacts V := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g₀
  have prior : s < d := hsl.trans_lt (hl.1.trans hmid.1)
  let A (z : c.domain) := (Module.finrank ℝ E : ℝ)/2 * u s z.val -
    (0-s) * (deriv (fun t => u t z.val) s - g₀.inner z
      (gradientFun g₀ (fun p : c.domain => u s p.val) z) (gradientFun g₀ f₀ z))
  obtain ⟨contA,adj⟩ := P.tangent_ordinary_kernel_initial_adjoint_density hε good hb htimes σ hσ K
    c.domain hs X prior
  obtain ⟨smoothV,timeV,C,φ,α,hC,test,shrink,hα,jets⟩ :=
    P.original_window_ordinary_kernel_forward_caloric hb htimes σ hσ K θ hθ s hs w c hseq he
      B c'.domain hl hr hlr hsl hrh hwide y
  have comp (j : ℕ) : HasCompactSupport (φ j) := hC.of_isClosed_subset (isClosed_tsupport _)
    (test j).2.2.1
  let F j := pullFun B.lim id (fun z => ∫ p in tsupport (φ j), k z (Z p) * φ j p ∂V)
  let T (j : ℕ) (z : c'.domain) := F j (d,z.val)
  let Kd (z : c'.domain) := v (d,z.val)
  let L (q : c'.domain → ℝ) (z : c'.domain) := (0-d) * (laplacian (LeviCivita g₁) g₁ q z -
    g₁.inner z (gradientFun g₁ f₁ z) (gradientFun g₁ q z))
  have sF (j : ℕ) : ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim)) 𝓘(ℝ) ∞ (F j)
      (Ioo l r ×ˢ (c'.domain : Set B.lim.Carrier)) :=
    (P.original_window_forward_equation_for_compact_kernel_tests hb htimes σ hσ K θ hθ s hs w c
      hseq he B c'.domain hl hr hlr hsl hrh hwide (fun _ => φ j) (φ j) (tsupport (φ j)) (comp j)
      (.of_forall fun _ => (test j).1) (.of_forall fun _ _ h => image_eq_zero_of_notMem_tsupport h)
      (fun _ hu _ => ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hu⟩)).1
  have slice {q : ℝ × B.lim.Carrier → ℝ} (hq : ContMDiffOn (𝓘(ℝ).prod (𝓡 B.lim.dim))
      𝓘(ℝ) ∞ q (Ioo l r ×ˢ (c'.domain : Set B.lim.Carrier))) :
      ContMDiff (𝓡 B.lim.dim) 𝓘(ℝ) ∞ (fun z : c'.domain => q (d,z.val)) :=
    contMDiffOn_univ.mp (hq.comp (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn
      (fun z _ => ⟨hmid,z.property⟩))
  have sf := (P.tangent_regular_chart_gradient_soliton hε good hb htimes σ hσ B c'.domain hd).1
  have along : Tendsto (fun j => L (T (α j)) x) atTop (𝓝 (L Kd x)) :=
    (closedRegularChart_weighted_laplacian_limit_of_slice_jets g₁ f₁ sf (fun j => T (α j)) Kd
      (fun j => slice (sF (α j))) (slice smoothV) (0-d) (fun p =>
        closedLine_spatial_chart_of_joint_heat_limit c'.domain isOpen_Ioo (fun j => F (α j)) v
          (fun j => sF (α j)) smoothV jets hmid p)).tendstoLocallyUniformlyOn.tendsto_at
        (mem_univ x)
  have initial : Tendsto (fun j => ∫ z, φ j z * A z ∂V) atTop (𝓝 (A y)) := by
    have uniform := closedRegularChart_uniform_approximation_by_compact_tests V y φ
      (fun j => (test j).1.continuous) comp (fun j => (test j).2.1) (fun j => (test j).2.2.2)
      shrink (fun z : Unit × c.domain => A z.2) (contA.comp continuous_snd) (isCompact_singleton
        (x := ()))
    exact uniform.tendsto_at (mem_singleton ())
  have eq (j : ℕ) : L (T j) x = ∫ z, φ j z * A z ∂V := by
    have comm := congrFun (P.original_window_weighted_laplacian_heat_commutation hε good hb htimes
      σ hσ K θ hθ s hs w c hseq he B w' d hd c' hseq' he' hl hr hlr hsl hrh hmid hwide
        (φ j) (test j).1 (comp j)) x
    let L₀ (z : c.domain) := laplacian (LeviCivita g₀) g₀ (φ j) z - g₀.inner z
      (gradientFun g₀ f₀ z) (gradientFun g₀ (φ j) z)
    have zero (z : c.domain) (hz : z ∉ tsupport (φ j)) : k X (Z z) * ((0-s)*L₀ z) = 0 := by
      obtain ⟨lap,grad⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g₀) g₀
        (notMem_tsupport_iff_eventuallyEq.mp hz)
      simp only [L₀,lap,grad,map_zero,sub_zero,mul_zero]
    have timeid (z : c'.domain) : T j z =
        ∫ p in tsupport (φ j), k (B.lim.toSpaceTime (z.val,⟨d,interior_subset hd⟩)) (Z p) *
          φ j p ∂V := dite_eq_left (interior_subset hd)
    simp_rw [show T j = _ from funext timeid]
    calc
      _ = ∫ z in tsupport (φ j), k X (Z z) * ((0-s)*L₀ z) ∂V := comm
      _ = ∫ z, k X (Z z) * ((0-s)*L₀ z) ∂V := setIntegral_eq_integral_of_forall_compl_eq_zero zero
      _ = (0-s) * ∫ z, u s z.val * (laplacian (LeviCivita g₀) g₀ (φ j) z -
          g₀.inner z (gradientFun g₀ (φ j) z) (gradientFun g₀ f₀ z)) ∂V := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with z
        have ku : u s z.val = k X (Z z) := K.lim.chartValue_of_mem _ (interior_subset hs) _
        dsimp only [L₀]
        rw [ku, g₀.symm z (gradientFun g₀ (φ j) z) (gradientFun g₀ f₀ z)]
        exact mul_left_comm _ _ _
      _ = _ := (adj (φ j) (test j).1 (comp j)).symm
  have point : L Kd x = A y := tendsto_nhds_unique along
    ((initial.comp hα.tendsto_atTop).congr fun j => (eq (α j)).symm)
  have time := (timeV d hmid x).deriv
  have ku : u s y.val = k X (Z y) := K.lim.chartValue_of_mem _ (interior_subset hs) _
  rw [time]
  change L Kd x + _ = _
  rw [point]
  dsimp only [A]
  rw [ku,sub_add_cancel]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
