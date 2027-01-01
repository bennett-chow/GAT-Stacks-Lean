/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPhysicalHeatPolePairs
import RicciFlow.VolumeDichotomy.ClosedOriginalVanishingExcessHeat
import RicciFlow.VolumeDichotomy.ClosedOriginalCompactTestHeatAndExcess

/-! # Quantitative two-pole heat comparison on the native limit slice -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- At a sequence of times descending to the given earlier slice, every two
regular poles satisfy the actual heat comparison at each radius larger than
their ambient distance. The error coefficient is chosen before the test, its
slope, and its compact support. The error uses the ordinary native metric
volume, so a limiting zero-excess approximation gives the sharp bound. -/
theorem exists_good_times_for_native_compact_heat_excess (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (terminal : Q.HasSingletonSlice h) (dim : Module.finrank ℝ E = 4)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let F := (P.originalOpenPairs none).flow
    ∀ (s : (P.originalOpenPairs none).times) (T : ℝ), s.val < T → T < h → ∃ t : ℕ → ℝ,
      (∀ n, t n ∈ Ioo s.val T) ∧ Tendsto t atTop (𝓝 s.val) ∧
      ∀ n (a b : ι) (ha : t n ∈ (K a).lim.times) (hb : t n ∈ (K b).lim.times)
        (p : (K a).lim.Carrier) (q : (K b).lim.Carrier),
        let x := (K a).lim.toSpaceTime (p, ⟨t n, ha⟩)
        let y := (K b).lim.toSpaceTime (q, ⟨t n, hb⟩)
        ∀ m : ℕ, Module.finrank ℝ E = m →
        let V := P.originalAtlasSliceDomain σ K s m
        let G := (SliceManifold.metric F s m).restrictOpen V
        let e (z : V) := SliceManifold.toSlice (F := F) s.2 z.val
        ∀ [SigmaCompactSpace V] (r : ℝ≥0), dist x.point y.point < r →
          ∃ C : ℝ, 0 < C ∧ ∀ (f : V → ℝ), ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f → HasCompactSupport f →
            ∀ l : ℝ, 0 < l → ∀ ht : s.val < t n,
              let E₀ := ∫ z, max (Real.sqrt (normGradSqFun G f z) - l) 0
                ∂riemannianVolumeMeasure (𝓡 m) V G
              |(∫ z, e.extend f 0 z ∂F.kernel s x.time ht.le x.point) -
                ∫ z, e.extend f 0 z ∂F.kernel s y.time ht.le y.point| ≤ (l + C * E₀) * r := by
  classical
  intro F
  obtain ⟨κ,hκ,good⟩ := P.exists_original_rows_for_actual_heat_pole_pairs full conc terminal σ hσ
  intro s T hs hT
  obtain ⟨t,between,cv,pairs⟩ := good s T hs hT
  refine ⟨t,between,cv,?_⟩
  intro n a b ha hb p q x y m hm
  subst m
  intro V G e _ r hr
  obtain ⟨xs,ys,D,hD,hx,hy,geo⟩ := pairs n (K a) (K b) ha hb p q
  let ρ := Real.sqrt (t n - s.val)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr (between n).1)
  have square : ρ ^ 2 = t n - s.val := Real.sq_sqrt (sub_nonneg.mpr (between n).1.le)
  let S := r + 2 * Real.toNNReal ρ + 1
  have sr : (S : ℝ) = r + 2 * ρ + 1 := by simp [S,Real.coe_toNNReal ρ hρ.le]
  have buf : r < S := by exact_mod_cast (show (r : ℝ) < S by rw [sr]; linarith)
  have age : ρ ∈ Icc ρ (((S + D : ℝ≥0) : ℝ) / 2) := by
    refine ⟨le_rfl,?_⟩
    push_cast
    rw [sr]
    linarith [r.coe_nonneg,D.coe_nonneg]
  obtain ⟨C,hC,late⟩ := P.eventually_original_two_pole_heat_at_positive_threshold dim D S hD hρ
  refine ⟨C,hC,?_⟩
  intro f sf cf l hl ht E₀
  obtain ⟨off,lift⟩ := P.original_compact_test_heat_and_excess full conc σ hσ K s f sf cf
  obtain ⟨ψ,sm,ordinary,heat⟩ := lift κ hκ
  let row i := κ (i + off)
  let k i := σ (row i)
  have strict : StrictMono k := hσ.comp (hκ.comp (strictMono_id.add_const off))
  let X (i : ℕ) := P.originalOpenPoint (some (k i)) (xs (row i))
  let Y (i : ℕ) := P.originalOpenPoint (some (k i)) (ys (row i))
  have left := heat x xs ∅ hx ht
  have right := heat y ys ∅ hy ht
  have err := ordinary l hl.le
  have constant : Tendsto (fun _ : ℕ => l) atTop (𝓝 l) := tendsto_const_nhds
  have bound := (constant.add (err.const_mul C)).mul
    (show Tendsto (fun _ : ℕ => (r : ℝ)) atTop (𝓝 r.val) from tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto (left.sub right).abs bound
  have phys := (tendsto_add_atTop_nat off).eventually (geo r hr)
  filter_upwards [phys,strict.tendsto_atTop.eventually late] with i geom est
  obtain ⟨tx,ty,⟨hp,win⟩,near⟩ := geom
  have z := est (X i) (tx.trans_lt ((between n).2.trans hT)) hp win r buf (Y i).point.val near
    ρ age l hl (ψ i) (sm i)
  have earlier : ((X i).time : ℝ) - ρ ^ 2 = s.val := by rw [tx,square]; ring
  change |(∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (k i)) (P.originalKernel (k i))
      (X i).time (X i).point.val s) - ∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (k i))
        (P.originalKernel (k i)) (Y i).time (Y i).point.val s| ≤
      (l + C * ∫ z, max (Real.sqrt (normGradSqFun (P.metric (k i) s) (ψ i) z) - l) 0
        ∂sliceVolume (P.metric (k i)) s) * r
  change |(∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (k i)) (P.originalKernel (k i))
      (X i).time (X i).point.val _) - ∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (k i))
        (P.originalKernel (k i)) (X i).time (Y i).point.val _| ≤ _ at z
  rw [earlier] at z
  have clocks : ((Y i).time : ℝ) = (X i).time := ty.trans tx.symm
  rw [clocks]
  exact z

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
