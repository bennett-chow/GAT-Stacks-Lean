/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPhysicalHeatPolePairs
import RicciFlow.VolumeDichotomy.ClosedOriginalVanishingExcessHeat

/-! # Two-pole heat comparison at the actual limiting distance -/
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

/-- On one extraction, the two limiting heat values satisfy the sharp spatial
Lipschitz bound at good times decreasing to the earlier slice. The same chart
representatives work for every smooth test sequence on any tail of this extraction. -/
theorem exists_original_good_times_with_two_pole_heat_bound (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (terminal : Q.HasSingletonSlice h) (dim : Module.finrank ℝ E = 4)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ (s T : ℝ), s < T → T < h → ∃ t : ℕ → ℝ,
      (∀ n, t n ∈ Ioo s T) ∧ Tendsto t atTop (𝓝 s) ∧
      ∀ n (A B : ConvergenceChart R C ∅) (ha : t n ∈ A.lim.times) (hb : t n ∈ B.lim.times)
        (p : A.lim.Carrier) (q : B.lim.Carrier),
        let x := A.lim.toSpaceTime (p, ⟨t n, ha⟩)
        let y := B.lim.toSpaceTime (q, ⟨t n, hb⟩)
        ∃ xs ys : ∀ i, (R (some i)).flow.SpaceTime,
          C.PointConvergesWithin (fun o => (extend x xs o).time)
            (fun o => (extend x xs o).point) ∅ ∧
          C.PointConvergesWithin (fun o => (extend y ys o).time)
            (fun o => (extend y ys o).point) ∅ ∧
          ∀ (off : ℕ) (φ : ℕ → N → ℝ), (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ i)) →
            let row i := κ (i + off)
            let k i := σ (row i)
            let heat (i : ℕ) (z : (R (some (row i))).flow.SpaceTime) := ∫ w, φ i w
              ∂conjugateKernelMeasure (P.metric (k i)) (P.originalKernel (k i)) z.time z.point.val s
            ∀ L₀ a b : ℝ, 0 < L₀ →
              Tendsto (fun i => heat i (xs (row i))) atTop (𝓝 a) →
              Tendsto (fun i => heat i (ys (row i))) atTop (𝓝 b) →
              Tendsto (fun i => ∫ w, max (Real.sqrt (normGradSqFun (P.metric (k i) s) (φ i) w) -
                L₀) 0 ∂sliceVolume (P.metric (k i)) s) atTop (𝓝 0) →
              |a - b| ≤ L₀ * dist x.point y.point := by
  intro R C
  obtain ⟨κ,hκ,good⟩ := P.exists_original_rows_for_actual_heat_pole_pairs full conc terminal σ hσ
  refine ⟨κ,hκ,?_⟩
  intro s T hs hT
  obtain ⟨t,between,cv,pairs⟩ := good s T hs hT
  refine ⟨t,between,cv,?_⟩
  intro n A B ha hb p q x y
  obtain ⟨xs,ys,D,hD,hx,hy,geometry⟩ := pairs n A B ha hb p q
  refine ⟨xs,ys,hx,hy,?_⟩
  intro off φ smooth row k heat L₀ a b positive left right small
  let d := dist x.point y.point
  let ρ := Real.sqrt (t n - s)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr (between n).1)
  have square : ρ ^ 2 = t n - s := Real.sq_sqrt (sub_nonneg.mpr (between n).1.le)
  let X (i : ℕ) := P.originalOpenPoint (some (k i)) (xs (row i))
  let Y (i : ℕ) := P.originalOpenPoint (some (k i)) (ys (row i))
  have strict : StrictMono k := hσ.comp (hκ.comp (strictMono_id.add_const off))
  have result (r : ℝ≥0) (hr : d < r) : |a - b| ≤ L₀ * r := by
    let S := r + 2 * Real.toNNReal ρ + 1
    have sr : (S : ℝ) = r + 2 * ρ + 1 := by simp [S,Real.coe_toNNReal ρ hρ.le]
    have buf : r < S := by exact_mod_cast (show (r : ℝ) < S by rw [sr]; linarith)
    have age : ρ ∈ Icc ρ (((S + D : ℝ≥0) : ℝ) / 2) := by
      refine ⟨le_rfl,?_⟩
      push_cast
      rw [sr]
      linarith [r.coe_nonneg,D.coe_nonneg]
    have phys := (tendsto_add_atTop_nat off).eventually (geometry r hr)
    have clock : ∀ᶠ i in atTop, ((X i).time : ℝ) = t n ∧ ((Y i).time : ℝ) = t n :=
      phys.mono fun _ hi => ⟨hi.1,hi.2.1⟩
    let source i := ((X i).time : ℝ) - ρ ^ 2
    have earlier : ∀ᶠ i in atTop, source i = s := clock.mono fun i hi => by
      change ((X i).time : ℝ) - ρ ^ 2 = s
      rw [hi.1,square]
      ring
    have geom : ∀ᶠ i in atTop, ((X i).time : ℝ) < h ∧
        (∃ hp : h - (D ^ 2 : ℝ≥0) ∈ (P.poleRows (some (k i))).times,
          X i ∈ (P.poleRows (some (k i))).flow.parabolicBall (P.terminalRow (k i)) D hp) ∧
        r < S ∧ riemannianEDistOf (P.metric (k i) (X i).time) (X i).point.val
          (Y i).point.val ≤ r ∧ ρ ∈ Icc ρ (((S + D : ℝ≥0) : ℝ) / 2) ∧
          0 < L₀ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ i) := by
      filter_upwards [phys] with i hi
      exact ⟨hi.1.trans_lt ((between n).2.trans hT),hi.2.2.1,buf,hi.2.2.2,age,positive,smooth i⟩
    apply P.original_two_pole_heat_bound_of_vanishing_excess dim D S hD hρ k strict X
      (fun i => (Y i).point.val) (fun _ => ρ) (fun _ => L₀) (fun _ => r) φ geom
      tendsto_const_nhds tendsto_const_nhds
    · apply left.congr'
      filter_upwards [earlier] with i he
      change heat i (xs (row i)) = ∫ w, φ i w ∂conjugateKernelMeasure (P.metric (k i))
        (P.originalKernel (k i)) (X i).time (X i).point.val (source i)
      rw [he]
      rfl
    · apply right.congr'
      filter_upwards [earlier,clock] with i he times
      change (∫ w, φ i w ∂conjugateKernelMeasure (P.metric (k i)) (P.originalKernel (k i))
        (Y i).time (Y i).point.val s) = ∫ w, φ i w ∂conjugateKernelMeasure (P.metric (k i))
        (P.originalKernel (k i)) (X i).time (Y i).point.val (source i)
      rw [he,times.1,times.2]
    · apply small.congr'
      filter_upwards [earlier] with i he
      change _ = ∫ w, max (Real.sqrt (normGradSqFun (P.metric (k i) (source i)) (φ i) w) -
        L₀) 0 ∂sliceVolume (P.metric (k i)) (source i)
      rw [he]
  have lim : Tendsto (fun r : ℝ => L₀ * r) (𝓝[>] d) (𝓝 (L₀ * d)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi d) (a := d)] with r hr
  exact result ⟨r,dist_nonneg.trans hr.le⟩ hr

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
