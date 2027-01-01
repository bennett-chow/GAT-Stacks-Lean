/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SolitonShi
import CheegerColdingNaber.Geometry.Curvature.BlowupSelection

/-!
# Controlled shrinking blowups from the original curvature sequence

Point selection, exact normalization, ratio preservation, canonical flow drift,
local curvature control and Shi estimates are assembled using the actual metric.
This constructs controlled sequences; it does not extract a smooth limit.
Source: CFSZ arXiv v2, Section 2.5, Proposition 8.
-/

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open Bundle Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry Curvature Operator
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A superquadratic curvature sequence in a normalized shrinker supplies actual
separated normalized blowups with all-order local backward curvature control. -/
theorem normalizedShrinker_exists_controlled_blowups
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (hdim : 2 ≤ Module.finrank ℝ E)
    (o : M) (y : ℕ → M)
    (hy : ∀ n, 0 < Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n))))
    (hbase : Tendsto (fun n => ((riemannianEDistOf g o (y n)).toReal + 1) ^ 2 /
      Real.sqrt (normSq0S g (y n) 4 (metricRm04 g (y n)))) atTop (𝓝 0)) :
    let Q : M → ℝ := fun x => Real.sqrt (normSq0S g x 4 (metricRm04 g x))
    ∃ (φ : ℕ → ℕ) (x : ℕ → M) (hx : ∀ n, 0 < Q (x n)), StrictMono φ ∧
      Pairwise (fun i j => 3 < (riemannianEDistOf g (x i) (x j)).toReal) ∧
      Tendsto (fun n => Q (x n)) atTop atTop ∧
      Tendsto (fun n => ((riemannianEDistOf g o (x n)).toReal + 1) ^ 2 / Q (x n))
        atTop (𝓝 0) ∧
      (∀ n, (riemannianEDistOf g (x n) (y (φ n))).toReal < 2 / 3 ∧
        Real.sqrt (normSq0S (scaleMetric (Q (x n)) (hx n) g) (x n) 4
          (metricRm04 (scaleMetric (Q (x n)) (hx n) g) (x n))) = 1) ∧
      ∀ m : ℕ, ∀ R ≥ 0, ∀ T ≥ 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        ∀ z ∈ riemannianClosedBallOf (scaleMetric (Q (x i)) (hx i) g) (x i) R,
        ∀ s ∈ Set.Icc (-T) 0,
          curvDerivNorm m (scaleMetric (Q (x i)) (hx i)
            (canonicalMetricFamily g f 1 h.1 h.2.1 (s / Q (x i)))) z ≤ C := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨φ, x, hx, hφ, hsep, hdiv, hratio, hA, hsel⟩ :=
    exists_normalized_curvature_blowups_of_small_ratio g h.1 o y hy hbase
  refine ⟨φ, x, hx, hφ, hsep, hdiv, hratio,
    fun n => ⟨(hsel n).1, (hsel n).2.1⟩, ?_⟩
  intro m R hR T hT
  exact normalizedShrinker_eventually_bounded_curvature_derivatives h hdim o x
    (fun n => Real.sqrt (normSq0S g (x n) 4 (metricRm04 g (x n)))) hx hratio
    (fun n => Real.sqrt (Real.sqrt (normSq0S g (y (φ n)) 4 (metricRm04 g (y (φ n))))) / 3)
    hA (by norm_num : (0 : ℝ) < 4) (fun n => (hsel n).2.2) m hR hT
end DifferentialGeometry.PDE.RicciFlow.Soliton
