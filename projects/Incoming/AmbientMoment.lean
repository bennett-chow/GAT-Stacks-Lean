/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import AmbientGram
import CompactMoment
import MinorMoment
import GramComparison
import MetricCoercivity

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open Matrix
open scoped Matrix ComplexOrder
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A chart formula for the ambient volume and positivity on the
common dense open suffice. The metric is allowed to be nonanalytic. -/
theorem ambient_moment [CompactSpace N] (h : SmoothRiemannianMetric II N)
    {J : N → ℝ} (data : AmbientGram E J) {S : Set N} (hd : Dense S)
    (hp : ∀ x ∈ S, 0 < J x) :
    ∃ b : ℝ, 0 < b ∧ Integrable (fun x => J x ^ (-b)) (riemannianVolumeMeasure II N h) := by
  have hn : ∀ y, 0 ≤ J y := fun y => closure_minimal
    (show S ⊆ {z | 0 ≤ J z} from fun z hz => (hp z hz).le)
    (isClosed_le continuous_const data.1) (hd y)
  let : IsFiniteMeasure (riemannianVolumeMeasure II N h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  refine compact_moment data.1.measurable hn fun x => ?_
  let e := chartAt E x
  let a := e x
  let v := Module.finBasis ℂ E
  obtain ⟨m, u, H, w, ch, cw, pw, he⟩ := data.2 x
  let A := ambientColumns u v
  have hproj := dense_projection hd hp x u H w (he.mono fun _ hz => hz.2.2)
  obtain ⟨L, hol, nz⟩ := projected_minor v (he.mono fun _ hz => hz.1) hproj
  obtain ⟨c, pc, hc⟩ := metric_coercivity ch (he.mono fun _ hz => hz.2.1) L
  let C := w a / 2 * c ^ Module.finrank ℂ E
  have pC : 0 < C := mul_pos (half_pos pw) (pow_pos pc _)
  have low : ∀ᶠ z in 𝓝 a, C * ‖(L * A z).det‖ ^ 2 ≤ J (e.symm z) := by
    filter_upwards [he, hc, cw.eventually (lt_mem_nhds (half_lt_self pw))] with z hz hb hlow
    have hl : w a / 2 ≤ w z := le_of_lt hlow
    change _ ≤ J ((chartAt E x).symm z)
    rw [hz.2.2]
    dsimp only [C]
    rw [mul_assoc]
    exact mul_le_mul hl (gram_comparison (A z) L hz.2.1 pc hb)
      (mul_nonneg (pow_nonneg pc.le _) (sq_nonneg _)) ((half_pos pw).le.trans hl)
  have ha : e.target ∈ 𝓝 a := e.open_target.mem_nhds (e.map_source (mem_chart_source E x))
  obtain ⟨b, pb, ib⟩ := minor_moment modelHaar ha
    (data.1.comp_continuousOn e.continuousOn_symm) hol nz pC low
  exact ⟨b, pb, chart_moment h x ib⟩

end MMPCheck
end
