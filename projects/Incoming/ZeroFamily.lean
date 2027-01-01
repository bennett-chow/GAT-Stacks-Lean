/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted assembly of the incoming comparison for a point.
-/
import ZeroApplication
import IncomingFamily
import OneSideEstimates

/-! # Heat extrema and signed incoming markings in dimension zero

Use the rows, the terminal completion and the homeomorphism supplied by
the point case. The completions at different proper times may have
different metric instances. Each actual graph has zero distortion.
-/

open Set Filter Metric GromovHausdorff MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

universe u v

private lemma same_row_peak {C : Type*} [MetricSpace C] [MeasurableSpace C]
    (ρ : Measure C) :
    IsGreatest {a : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
      |(∫ x, f x ∂ρ) - ∫ x, f x ∂ρ| = a} 0 := by
  refine ⟨⟨fun _ => 0, LipschitzWith.const' 0, ?_⟩, ?_⟩
  · rw [sub_self, abs_zero]
  rintro a ⟨f, _, rfl⟩
  exact le_of_eq (by rw [sub_self, abs_zero])

/-- Apply this to the last witness of `zero_application`. The time supremum
is over proper source times. The maximum at each source time uses the rows
pushed to that metric's completion. -/
theorem zero_marked_family {Y : Type u} [TopologicalSpace Y]
    {N : Type*} [TopologicalSpace N] (q : Y → N) (point : ZeroConclusion.{v} q) :
    ∃ _ : ConnectedSpace Y, ∃ _ : T2Space Y, ∃ _ : CompactSpace Y,
    ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y] {I : RealTimeInterval}
      (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) I)
      (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ), 0 < T →
    let P := fun (_ _ : ℝ) (f : Y →ᵇ ℝ) => f
    nativeDiscPointHeat S T P ∧ nativeDiscPointSource S.family.metric T id q ∧
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let g := S.family.metric
    let μ := fun s => riemannianVolumeMeasure 𝓘(ℝ, F) Y (g s)
    ∃ k : ∀ s, N → Lp ℝ 2 (μ s), nativeDiscPointRows μ q T P k ∧
      (∀ s ∈ Ioo 0 T, ∀ y x, nativeRowMeasure (μ s) (k s y) = Measure.dirac x) ∧
      let ν := fun s y => nativeRowMeasure (μ s) (k s y)
      let G := fun s y z =>
        let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
        nativeDiscCompletedGap (ν s y) (ν s z)
      (∀ s y z, G s y z = 0) ∧
      let : PseudoMetricSpace Y := h.toPseudoMetricSpace
      let Z := UniformSpace.Completion Y
      letI : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
      nativeDiscMarkedLimit (fun y : Y => (y : Z)) q T G ∧
      ∃ hc : CompactSpace Z, let : CompactSpace Z := hc
      ∃ e : Z ≃ₜ N, (∀ x : Y, e x = q x) ∧
        (∀ y z, dist (e.symm y) (e.symm z) = 0) ∧ nativeDiscPointJoint g T q e G ∧
        (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (dist (e.symm y) (e.symm z))) ∧
        (∀ s ∈ Ioo 0 T,
          let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
          let C := UniformSpace.Completion Y
          letI : MeasurableSpace C := borel C
          let ρ := fun y => (ν s y).map (fun x : Y => (x : C))
          ∀ y z, IsGreatest {a : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
            |(∫ x, f x ∂ρ y) - ∫ x, f x ∂ρ z| = a} (G s y z)) ∧
        ∃ L : ℝ → Slice.{u} Z, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) id q e (L t)) ∧
          let π := fun t => (L t).map
          let E := graphError π
          let H := fun t => ghDist (L t).space Z
          let R := fun t => ⨆ y, diam ((π t) ⁻¹' {y})
          markedAt π (𝓝[<] 0) ∧ (∀ t ∈ Ioo (-T) 0, E t = 0) ∧
            (∀ t, H t ≤ E t / 2 ∧ R t ≤ E t) ∧
            Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H (𝓝[<] 0) (𝓝 0) ∧
            Tendsto R (𝓝[<] 0) (𝓝 0) := by
  obtain ⟨⟨iso, _⟩, hc, ht, hk, data⟩ := point
  refine ⟨hc, ht, hk, ?_⟩
  intro F _ _ _ _ _ I S h T hT P
  obtain ⟨heat, source, rows⟩ := data S h T
  refine ⟨heat, source, ?_⟩
  intro g μ
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨k, order, dirac, gap, limit, compact, e, he, hd, joint⟩ := rows
  refine ⟨k, order, dirac, ?_⟩
  intro ν G
  have hG : ∀ s y z, G s y z = 0 := gap
  refine ⟨hG, ?_⟩
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let Z := UniformSpace.Completion Y
  let : Nonempty Z := Nonempty.map (fun x : Y => (x : Z)) inferInstance
  let : CompactSpace Z := compact
  have same (y z : N) : y = z := e.symm.injective (dist_eq_zero.mp (hd y z))
  refine ⟨limit, compact, e, he, hd, joint, ?_, ?_, ?_⟩
  · intro y z
    rw [hd]
    constructor
    · rintro a ⟨s, _, rfl⟩
      exact (hG s y z).le
    · intro a ha
      exact ha ⟨T / 2, ⟨half_pos hT, half_lt_self hT⟩, hG _ y z⟩
  · intro s _
    let : PseudoMetricSpace Y := (g s).toPseudoMetricSpace
    let : MeasurableSpace (UniformSpace.Completion Y) := borel _
    exact fun y z => by
      rw [hG, same y z]
      exact same_row_peak _
  obtain ⟨L, rep, marked⟩ := (incoming_family g T hT id q e G source joint).2
  refine ⟨L, rep, marked, ?_, one_side_estimates (fun t => (L t).map)
    (fun t => (L t).onto) (𝓝[<] 0) marked⟩
  intro t hproper
  have one : Subsingleton (L t).space := by
    let : PseudoMetricSpace Y := (g (T + t)).toPseudoMetricSpace
    obtain ⟨i, a, _, _⟩ := rep t hproper
    exact ⟨fun _ _ => i.symm.injective (a.injective (iso.injective (same _ _)))⟩
  have vanish (x y : (L t).space) :
      |dist x y - dist ((L t).map x) ((L t).map y)| = 0 := by
    have hxy : x = y := one.elim x y
    rw [hxy, dist_self, dist_self, sub_zero, abs_zero]
  simp only [graphError, vanish, ciSup_const]

end MMPCheck
