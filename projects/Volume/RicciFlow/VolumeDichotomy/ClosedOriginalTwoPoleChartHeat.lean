/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingPoleHeatSeed
import RicciFlow.VolumeDichotomy.ClosedChartGradientExcessIntegral
import RicciFlow.VolumeDichotomy.ClosedOriginalTwoPoleHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence

/-! # The two-pole heat comparison on a prescribed original slice chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry Bamler.SmoothFlow
open scoped NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On a common selected physical time slice, the difference of the two
limiting heat integrals of a compact smooth seed is controlled by its actual
ordinary gradient excess on the earlier chart. The constant is chosen before
the poles, the charts, the seed and the inner distance bound. -/
theorem original_two_pole_heat_of_prescribed_compact_seed
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (A B : ℝ≥0) (hA : 1 ≤ A) {α : ℝ} (hα : 0 < α) :
    ∃ D : ℝ, 0 < D ∧ ∀ (σ : ℕ → ℕ) (_ : StrictMono σ)
      (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ s (hs : s ∈ interior K.lim.times) (w : K.lim.Carrier),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∀ c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s)
          (P.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.seq = σ ∘ θ →
        (∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val) →
        ∀ (x y : (R none).flow.SpaceTime) (xs ys : ∀ i, (R (some i)).flow.SpaceTime),
          let conv (z : (R none).flow.SpaceTime) (zs : ∀ i, (R (some i)).flow.SpaceTime) :=
            C.PointConvergesWithin (fun o => (extend z zs o).time)
              (fun o => (extend z zs o).point) ∅
          conv x xs → conv y ys → ∀ (bt : s < (x.time : ℝ)) (bu : s < (y.time : ℝ))
            (ρ : ℝ) (r : ℝ≥0), ρ ∈ Icc α ((B+A : ℝ≥0) / (2 : ℝ)) → r < B →
            (∀ᶠ i in atTop,
              let k := σ (θ i)
              let a := P.originalOpenPoint (some k) (xs (θ i))
              (a.time : ℝ) < h ∧ (a.time : ℝ) - ρ^2 = s ∧
              ((ys (θ i)).time : ℝ) = a.time ∧
              (∃ hp : h - (A^2 : ℝ≥0) ∈ (P.poleRows (some k)).times,
                a ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) A hp) ∧
              riemannianEDistOf (P.metric k a.time) a.point.val (ys (θ i)).point.val ≤ r) →
            ∀ f : c.domain → ℝ, ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f → HasCompactSupport f →
              let seed := (K.lim.slice ⟨s,interior_subset hs⟩ ∘ Subtype.val).extend f 0
              let g := (K.lim.metric s).restrictOpen c.domain
              letI : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
                (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen
                  (𝓡 K.lim.dim) c.domain.isOpen)
              let err : ℝ := ∫ z, max (Real.sqrt (normGradSqFun g f z)-1) 0
                ∂riemannianVolumeMeasure (𝓡 K.lim.dim) c.domain g
              |(∫ z, seed z ∂(R none).flow.kernel τ x.time bt.le x.point) -
                ∫ z, seed z ∂(R none).flow.kernel τ y.time bu.le y.point| ≤ (1+D*err)*r := by
  obtain ⟨D,hD,rows⟩ := P.eventually_original_two_pole_heat_difference dim A B hA hα
  refine ⟨D,hD,?_⟩
  intro σ hσ K R C θ hθ s hs w τ μ c hseq maps x y xs ys conv hx hy bt bu ρ r lag small phys
    f sf compact seed g err
  let φ (i : ℕ) := (c.embed i).extend f 0
  have smooth (i : ℕ) := closedLine_compact_chart_seed_smooth (c.embed i) (c.localDiffeo i)
    (c.injective i) sf compact
  have heat := P.original_strict_past_heat_of_compact_seed_on_prescribed_comparison full conc
    σ hσ K θ hθ s hs w c hseq maps
  have ax := heat x xs ∅ hx bt f sf.continuous compact
  have ay := heat y ys ∅ hy bu f sf.continuous compact
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen
                  (𝓡 K.lim.dim) c.domain.isOpen)
  have grad := closedChart_gradient_excess_integral_tendsto (fun i => P.metric (c.seq i) s)
    g c.embed c.localDiffeo c.injective c.metric f sf compact 1 zero_le_one
  apply le_of_tendsto_of_tendsto (ax.sub ay).abs
    (((tendsto_const_nhds (x := (1 : ℝ))).add (grad.const_mul D)).mul_const (r : ℝ))
  filter_upwards [(hσ.comp hθ).tendsto_atTop.eventually rows,phys] with i row physical
  obtain ⟨past,age,equal,⟨hp,inside⟩,dist⟩ := physical
  let a := P.originalOpenPoint (some (σ (θ i))) (xs (θ i))
  have est := row a past hp inside r small (ys (θ i)).point.val dist ρ lag (φ i) (smooth i)
  change ((xs (θ i)).time : ℝ) - ρ^2 = s at age
  change ((ys (θ i)).time : ℝ) = (xs (θ i)).time at equal
  let heatAt (k : ℕ) (t : ℝ) (p : N) (s' : ℝ) :=
    ∫ z, φ i z ∂conjugateKernelMeasure (P.metric k) (P.originalKernel k) t p s'
  let excess (k : ℕ) (s' : ℝ) := ∫ z, max (Real.sqrt (normGradSqFun (P.metric k s') (φ i) z)-1) 0
    ∂sliceVolume (P.metric k) s'
  change |heatAt _ _ (xs (θ i)).point.val _ - heatAt _ _ (ys (θ i)).point.val _| ≤
    (1 + D * excess _ _) * (r : ℝ) at est
  have aget : (a.time : ℝ) - ρ^2 = s := age
  rw [aget] at est
  change |heatAt _ _ (xs (θ i)).point.val s - heatAt _ _ (ys (θ i)).point.val s| ≤
    (1 + D * excess _ s) * (r : ℝ)
  have transport (k m : ℕ) (t u : ℝ) (p q : N) (k_eq : k = m) (t_eq : u = t)
      (bound : |heatAt m t p s - heatAt m t q s| ≤ (1 + D * excess m s) * (r : ℝ)) :
      |heatAt k t p s - heatAt k u q s| ≤ (1 + D * excess k s) * (r : ℝ) := by
    simpa only [k_eq,t_eq] using bound
  exact transport _ _ _ _ _ _ (congrFun hseq i) equal est

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
