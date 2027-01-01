/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedMetric
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.BackwardModelGeometry

/-! # Backward model geometry of the same original pointed metric sequence -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Geometry.Flow.Compactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

namespace ClosedPointedFlowLimit

/-- The actual original pointed metric sequence supplies smoothness and compact
smooth convergence of its actual inverse metric, Christoffel and scalar
coordinates along the same further subsequence. -/
theorem backward_model_geometry_convergence
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (k : ℕ) (p : L.domain k) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {σ : ℝ} (hσ : 0 < σ) (hσT : σ < T) :
    let U := Ioo 0 σ ×ˢ (extChartAt I p).target
    let gn := fun n t => L.localMetric k (φ n) (-t)
    let g₀ := fun t => (L.flow (-t)).restrictOpen (L.domain k)
    (∀ n, (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (gn n z.1) p i j z.2) U) ∧
      (∀ i j q, ContDiffOn ℝ ∞
        (fun z : ℝ × E => chartChristoffel (gn n z.1) p i j q z.2) U) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × E => metricScalarAt (gn n z.1) ((extChartAt I p).symm z.2)) U) ∧
    ((∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × E => chartInvGramOnE (g₀ z.1) p i j z.2) U) ∧
      (∀ i j q, ContDiffOn ℝ ∞
        (fun z : ℝ × E => chartChristoffel (g₀ z.1) p i j q z.2) U) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × E => metricScalarAt (g₀ z.1) ((extChartAt I p).symm z.2)) U) ∧
    (∀ i j, MapCInfConvergenceOnCompacts U
      (fun n z => chartInvGramOnE (gn n z.1) p i j z.2)
      (fun z => chartInvGramOnE (g₀ z.1) p i j z.2)) ∧
    (∀ i j q, MapCInfConvergenceOnCompacts U
      (fun n z => chartChristoffel (gn n z.1) p i j q z.2)
      (fun z => chartChristoffel (g₀ z.1) p i j q z.2)) ∧
    MapCInfConvergenceOnCompacts U
      (fun n z => metricScalarAt (gn n z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (g₀ z.1) ((extChartAt I p).symm z.2)) := by
  let D := RealTimeInterval.closed (-T) 0 (by linarith)
  let Sn := fun n => ({ base.metric := L.localMetric k n } :
    SolutionOn (I := I) (M := L.domain k) D)
  let S₀ := ({ base.metric := fun t => (L.flow t).restrictOpen (L.domain k) } :
    SolutionOn (I := I) (M := L.domain k) D)
  have hSn (n : ℕ) : IsSolutionOn (Sn n) := L.localMetric_isSolutionOn hg k n
  have hS₀ : IsSolutionOn S₀ := L.restricted_isSolutionOn k
  have hreg (t : ℝ) (ht : t ∈ Ioo 0 σ) : 0 - t ∈ D.regular := by
    change 0 - t ∈ Ioo (-T) 0
    constructor <;> linarith [ht.1, ht.2]
  have hcn := fun n => contDiffOn_backward_model_geometry (Sn n) (hSn n) 0 p
    isOpen_Ioo.uniqueDiffOn hreg
  have hc₀ := contDiffOn_backward_model_geometry S₀ hS₀ 0 p isOpen_Ioo.uniqueDiffOn hreg
  have hmetric : ∀ Q : Set (L.domain k), IsCompact Q → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-σ) 0,
        metricDerivNormSupOn Q r ((Sn n).base.metric t) (S₀.base.metric t)
          (L.space.metric.restrictOpen (L.domain k)) < ε := by
    intro Q hQ r ε hε
    obtain ⟨N, hN⟩ := L.localMetric_converges k Q hQ r hε
    exact ⟨N, fun n hn t ht => hN n hn t ⟨by linarith [ht.1], ht.2⟩⟩
  have hconv := mapCInfConvergence_backward_model_geometry Sn hSn S₀ hS₀
    (by linarith : -T < -σ) (by linarith : -σ < 0) rfl Subset.rfl
    (L.space.metric.restrictOpen (L.domain k)) hmetric 0 p
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [zero_sub, Sn] using hcn (φ n)
  · simpa only [zero_sub, S₀] using hc₀
  · intro i j
    simpa only [sub_zero, zero_sub, neg_neg, Sn, S₀] using (hconv.1 i j).comp_subseq hφ
  · intro i j q
    simpa only [sub_zero, zero_sub, neg_neg, Sn, S₀] using (hconv.2.1 i j q).comp_subseq hφ
  · simpa only [sub_zero, zero_sub, neg_neg, Sn, S₀] using hconv.2.2.comp_subseq hφ

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
