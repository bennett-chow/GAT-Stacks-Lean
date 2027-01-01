/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.HeatTopology
import RicciFlow.Bamler.MetricFlow.RegularChart
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! # Heat and conjugate heat tests at all compact subintervals of one chart

The starting slice for a forward test and the later probability used to obtain
a conjugate density may depend on the compact subinterval. The conjugate test
requires a single representative for the whole interval.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u v

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The regular-chart forward test follows from kernel evolutions of bounded
continuous data at a strict earlier time. This also covers a closed right endpoint. -/
theorem bounded_forward_chart_test_from_initial_kernel_evolutions
    {J : Set ℝ} (F : MetricFlow.{u} J) (interval : J.OrdConnected)
    (past : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (j : ∀ t : J, M → F.Slice t)
    (initial : ∀ (s c d : J) (sc : s < c) (cd : c ≤ d) (f : F.Slice s → ℝ),
      Continuous f → (∃ C : ℝ, ∀ y, |f y| ≤ C) → ∃ w : ℝ → M → ℝ,
        IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily g) w ∧
          ∀ (t : J) (ht : (t : ℝ) ∈ Icc (c : ℝ) d) (y : M),
            w t y = ∫ z, f z ∂F.kernel s t (sc.le.trans ht.1) (j t y))
    (u : F.HeatFlow) (bounded : ∃ C : ℝ, ∀ t y, |u.value t y| ≤ C)
    (v : ℝ → M → ℝ) (agree : ∀ (t : J) y, v t y = u.value t (j t y))
    (c d : J) (cd : c ≤ d) :
    IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily g) v := by
  obtain ⟨B,bound⟩ := bounded
  obtain ⟨s,hs,sc⟩ := past c c.2
  obtain ⟨r,hr,rs⟩ := past s hs
  let q : J := ⟨s,hs⟩
  have cont := u.continuous_value_of_bounded_past F ⟨r,hr⟩ q rs B
    (fun z => by simpa only [Real.norm_eq_abs] using bound ⟨r,hr⟩ z)
  obtain ⟨w,pde,row⟩ := initial q c d sc cd (u.value q) cont ⟨B,bound q⟩
  refine isHeatOn_congr_closed pde ?_
  intro t ht
  let p : J := ⟨t,interval.out c.2 d.2 ht⟩
  funext y
  change w p y = v p y
  rw [agree p y,u.reproduction q p (sc.le.trans ht.1)]
  exact row p ht y

/-- Smooth densities of one actual law on closed time subintervals agree everywhere
on each shared slice. The resulting single nonnegative density is classical on
every compact subinterval, as required by the conjugate field of a regular chart. -/
theorem conjugate_chart_test_from_closed_interval_densities
    [MeasurableSpace M] [BorelSpace M] {J : Set ℝ} (interval : J.OrdConnected)
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (ν law : J → Measure M)
    [∀ t, SigmaFinite (ν t)] [∀ t, (ν t).IsOpenPosMeasure]
    (onSlab : ∀ (c d : J), c ≤ d → ∃ w : ℝ → M → ℝ, IsConjugateHeatOn g c d w ∧
      ∀ (t : J), (t : ℝ) ∈ Icc (c : ℝ) d →
        (∀ y, 0 ≤ w t y) ∧ law t = (ν t).withDensity (fun y => ENNReal.ofReal (w t y))) :
    ∃ v : ℝ → M → ℝ, (∀ (t : J) y, 0 ≤ v t y) ∧
      (∀ t : J, law t = (ν t).withDensity (fun y => ENNReal.ofReal (v t y))) ∧
      ∀ (c d : J), c ≤ d → IsConjugateHeatOn g c d v := by
  classical
  have onSlice (t : J) : ∃ f : M → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧
      law t = (ν t).withDensity (fun y => ENNReal.ofReal (f y)) := by
    obtain ⟨w,pde,rows⟩ := onSlab t t le_rfl
    exact ⟨w t,(pde.sliceSmooth t ⟨le_rfl,le_rfl⟩).continuous,rows t ⟨le_rfl,le_rfl⟩⟩
  choose f continuousF nonneg density using onSlice
  let v (t : ℝ) : M → ℝ := if ht : t ∈ J then f ⟨t,ht⟩ else 0
  have atTime (t : J) : v t = f t := dite_eq_left t.2
  refine ⟨v,fun t y => by rw [atTime]; exact nonneg t y,
    fun t => by rw [atTime]; exact density t,?_⟩
  intro c d cd
  obtain ⟨w,pde,rows⟩ := onSlab c d cd
  apply pde.congr
  intro t ht
  let r : J := ⟨t,interval.out c.2 d.2 ht⟩
  change w r = v r
  rw [atTime]
  obtain ⟨pos,rep⟩ := rows r ht
  have cw := ENNReal.continuous_ofReal.comp (pde.sliceSmooth t ht).continuous
  have cf := ENNReal.continuous_ofReal.comp (continuousF r)
  have same := (withDensity_eq_iff_of_sigmaFinite cw.measurable.aemeasurable
    cf.measurable.aemeasurable).mp (rep.symm.trans (density r))
  have eqn := Measure.eq_of_ae_eq same cw cf
  funext y
  have point := congrArg ENNReal.toReal (congrFun eqn y)
  change (ENNReal.ofReal (w r y)).toReal = (ENNReal.ofReal (f r y)).toReal at point
  rwa [ENNReal.toReal_ofReal (pos y),ENNReal.toReal_ofReal (nonneg r y)] at point

end RicciFlow.VolumeDichotomy
