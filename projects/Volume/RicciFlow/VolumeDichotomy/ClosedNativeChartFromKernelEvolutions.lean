/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularChartHeatTestsFromClosedSlabs
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! # A native regular chart from the two kernel tests on the same physical maps -/

noncomputable section
open Set Filter Topology MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf
variable {I : Set ℝ} (F : MetricFlow.{u} I) {n : ℕ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Testing the original kernel on bounded continuous initial data in the forward
direction and on arbitrary later probabilities in the backward direction gives a
native chart through every point in the image. Only one initial or terminal time
is needed for each closed test interval. -/
theorem hasLocalDimension_of_chart_kernel_evolutions {K : Set ℝ} (openK : IsOpen K)
    (interval : K.OrdConnected) (inc : K ⊆ I) (g : ℝ → SmoothRiemannianMetric (𝓡 n) M)
    (flow : IsRicciFlowOn g K) (j : ∀ t : K, M → F.Slice ⟨t,inc t.2⟩)
    (embed : IsOpenEmbedding (fun p : M × K => (⟨⟨p.2,inc p.2.2⟩,j p.2 p.1⟩ : F.SpaceTime)))
    (distances : ∀ (t : K) (p : M), ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      edist (j t a) (j t b) = riemannianEDistOf (g t) a b)
    (initial : ∀ (s c d : K) (sc : s < c) (cd : c ≤ d) (f : F.Slice ⟨s,inc s.2⟩ → ℝ),
      Continuous f → (∃ B : ℝ, ∀ y, |f y| ≤ B) → ∃ w : ℝ → M → ℝ,
        IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily g) w ∧
          ∀ (t : K) (ht : (t : ℝ) ∈ Icc (c : ℝ) d) (y : M),
            w t y = ∫ z, f z ∂F.kernel ⟨s,inc s.2⟩ ⟨t,inc t.2⟩ (sc.le.trans ht.1) (j t y))
    (terminal : ∀ (c d e : K), c ≤ d → ∀ de : d < e,
      ∀ m : ProbabilityMeasure (F.Slice ⟨e,inc e.2⟩), ∃ w : ℝ → M → ℝ,
        IsConjugateHeatOn g c d w ∧ ∀ (t : K) (ht : (t : ℝ) ∈ Icc (c : ℝ) d),
          (∀ y, 0 ≤ w t y) ∧
          (m.toMeasure.bind (F.kernel ⟨t,inc t.2⟩ ⟨e,inc e.2⟩ (ht.2.trans de.le))).comap (j t) =
            (riemannianVolumeMeasure (𝓡 n) M (g t)).withDensity (fun y => ENNReal.ofReal (w t y)))
    (t : K) (x : M) : F.HasLocalDimension ⟨⟨t,inc t.2⟩,j t x⟩ n := by
  let φ : F.RegularChart := {
    dim := n
    Carrier := M
    times := K
    ordConnected_times := interval
    times_subset := inc
    metric := g
    isRicciFlowOn := flow
    slice := j
    isOpenEmbedding := embed
    localIsometry := distances
    heat J sub ord past u bound v agree c hc d hd cd := by
      let toK (s : J) : K := ⟨s,sub s.2⟩
      apply bounded_forward_chart_test_from_initial_kernel_evolutions (F.restrict (sub.trans inc))
        ord past g (fun t => j (toK t)) _ u bound v (fun t => agree t t.2) ⟨c,hc⟩ ⟨d,hd⟩ cd
      intro s c d sc cd f cf bf
      obtain ⟨w,pde,row⟩ := initial (toK s) (toK c) (toK d) sc cd f cf bf
      exact ⟨w,pde,fun t ht y => row (toK t) ht y⟩
    conjugate J sub ord future μ := by
      let toK (s : J) : K := ⟨s,sub s.2⟩
      let : BorelSpace M := borelSpace_borelOf M
      let ν (s : J) := riemannianVolumeMeasure (𝓡 n) M (g s)
      let law (s : J) := (μ.probability s).toMeasure.comap (j (toK s))
      let (s : J) : SigmaFinite (ν s) := riemannianVolumeMeasure_sigmaFinite (g s)
      let (s : J) : (ν s).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
      have slab (c d : J) (cd : c ≤ d) : ∃ w : ℝ → M → ℝ, IsConjugateHeatOn g c d w ∧
          ∀ t : J, (t : ℝ) ∈ Icc (c : ℝ) d → (∀ y, 0 ≤ w t y) ∧
            law t = (ν t).withDensity (fun y => ENNReal.ofReal (w t y)) := by
        obtain ⟨e,he,de⟩ := future d d.2
        let q : J := ⟨e,he⟩
        obtain ⟨w,pde,row⟩ := terminal (toK c) (toK d) (toK q) cd de (μ.probability q)
        refine ⟨w,pde,?_⟩
        intro t ht
        obtain ⟨pos,density⟩ := row (toK t) ht
        refine ⟨pos,?_⟩
        dsimp only [law]
        rw [μ.reproduction t q (ht.2.trans de.le)]
        exact density
      obtain ⟨v,pos,rows,pde⟩ :=
        conjugate_chart_test_from_closed_interval_densities ord g ν law slab
      exact ⟨v,fun t ht => pos ⟨t,ht⟩,fun t ht => rows ⟨t,ht⟩,
        fun c hc d hd cd => pde ⟨c,hc⟩ ⟨d,hd⟩ cd⟩ }
  exact ⟨φ,rfl,mem_nhdsWithin_of_mem_nhds (openK.mem_nhds t.2),⟨(x,t),rfl⟩⟩

end RicciFlow.VolumeDichotomy
