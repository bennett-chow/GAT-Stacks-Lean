/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupLimitAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupEveryPoint

/-! # The closed-flow blowups converge smoothly near every interior physical steady point -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))

include H hB he in
/-- On every bounded negative-time slab strictly inside a finite-time measured blowup,
one original subsequence has a smooth-convergence atlas covering the entire interior
band. The unit margin below the band can be obtained by starting the slab earlier.
Each chart carries native metric convergence to every order on its compact subdomains. -/
theorem exists_firstBlowup_smooth_atlas_on_band
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (s : P.times) (q : P.flow.Slice s) {a : ℝ} (ha : a < s) :
    ∃ B : FirstBlowupSlab S t p l a s,
      let hW : Ioc a (s : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset s.2))
      let ν := P.closedPointedPastMeasure s q hW B.greatest
      let Q := MetricFlowPair.ofConjugateHeatFlowSupport ν
      ∃ (y : Q.flow.Slice ⟨s, B.greatest.1⟩) (D : B.RadiusAtlas ν y),
        ∀ z : Q.flow.SpaceTime, a + 1 < (z.time : ℝ) → (z.time : ℝ) < s →
          0 < D.2.2.radius z ∧ ∃ i, z ∈ range (D.2.2.chart i).lim.toSpaceTime := by
  obtain ⟨B,_,y,⟨D⟩⟩ := H.exists_firstBlowup_radius_atlas hB hdom e he t p l hc s q ha
  refine ⟨B,?_⟩
  intro hW ν Q
  exact ⟨y,D,H.firstBlowup_mem_chart_of_steady hB hdom e he s.2 q hW B.greatest D⟩

end BryantBlueprint.SmoothCylindricalModel
