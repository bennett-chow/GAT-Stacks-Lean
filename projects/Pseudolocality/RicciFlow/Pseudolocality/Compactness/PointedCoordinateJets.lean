/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedMetric
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.BackwardEuclideanCoefficients

/-! # Backward coordinate jets on the original pointed exhaustion domains -/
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

/-- All actual backward Euclidean coefficients of the same totalized pointed
metric sequence are smooth on every closed working time set; the limit uses
the actual restricted limit metric. -/
theorem backward_coordinate_coefficients_contDiffOn
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (k : ℕ) (p : L.domain k) {σ : ℝ} (hσ : 0 < σ) (hσT : σ < T)
    {J : Set ℝ} (hJ : J ⊆ Icc 0 σ) :
    (∀ n, (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => parabolicChartPrincipalCoefficient
        (fun t => L.localMetric k n (-t)) p i j (parabolicPoint z.1 z.2))
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × Ec (E := E) => ∑ i, parabolicChartDriftCoefficient
          (fun t => L.localMetric k n (-t)) p i (parabolicPoint z.1 z.2) •
            EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
        (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × Ec (E := E) => parabolicChartPotentialCoefficient (I := I)
          (fun t x => -metricScalarAt (L.localMetric k n (-t)) x) p (parabolicPoint z.1 z.2))
        (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    (∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => parabolicChartPrincipalCoefficient
        (fun t => (L.flow (-t)).restrictOpen (L.domain k)) p i j (parabolicPoint z.1 z.2))
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => ∑ i, parabolicChartDriftCoefficient
        (fun t => (L.flow (-t)).restrictOpen (L.domain k)) p i (parabolicPoint z.1 z.2) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ∧
    ContDiffOn ℝ ∞
      (fun z : ℝ × Ec (E := E) => parabolicChartPotentialCoefficient (I := I)
        (fun t x => -metricScalarAt ((L.flow (-t)).restrictOpen (L.domain k)) x)
          p (parabolicPoint z.1 z.2))
      (J ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  have hm (t : ℝ) (ht : t ∈ J) : 0 - t ∈ Icc (-σ) 0 := by
    obtain ⟨ht0, htσ⟩ := hJ ht
    constructor <;> linarith
  constructor
  · intro n
    simpa only [zero_sub] using contDiffOn_backward_euclidean_coefficients
      ({ base.metric := L.localMetric k n } : SolutionOn (I := I) (M := L.domain k)
        (RealTimeInterval.closed (-T) 0 (by linarith)))
      (L.localMetric_isSolutionOn hg k n) (by linarith : -T < -σ) (by linarith : -σ < 0)
      rfl Subset.rfl 0 p hm
  · simpa only [zero_sub] using contDiffOn_backward_euclidean_coefficients
      ({ base.metric := fun t => (L.flow t).restrictOpen (L.domain k) } :
        SolutionOn (I := I) (M := L.domain k) (RealTimeInterval.closed (-T) 0 (by linarith)))
      (L.restricted_isSolutionOn k) (by linarith : -T < -σ) (by linarith : -σ < 0)
      rfl Subset.rfl 0 p hm

/-- Every mixed jet of the actual backward Euclidean principal, vector drift
and negative scalar potential converges along the same original pointed metric
sequence on compact working cylinders. -/
theorem backward_coordinate_coefficients_mixed_jets
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (k : ℕ) (p : L.domain k) {σ : ℝ} (hσ : 0 < σ) (hσT : σ < T)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J) (hJt : J ⊆ Ioo 0 σ)
    {K : Set (Ec (E := E))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (q r : ℕ) :
    (∀ i j, TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient (fun t => L.localMetric k n (-t)) p i j
          (parabolicPoint t y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPrincipalCoefficient (fun t => (L.flow (-t)).restrictOpen
          (L.domain k)) p i j (parabolicPoint t y)) J z.1) z.2) atTop (J ×ˢ K)) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => (∑ i, parabolicChartDriftCoefficient (fun t => L.localMetric k n (-t)) p i
          (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)) J z.1)
          z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => (∑ i, parabolicChartDriftCoefficient (fun t => (L.flow (-t)).restrictOpen
          (L.domain k)) p i (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ
          E)) ℝ i)) J z.1) z.2) atTop (J ×ˢ K) ∧
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPotentialCoefficient (I := I) (fun t x => -metricScalarAt
          (L.localMetric k n (-t)) x) p (parabolicPoint t y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun t => parabolicChartPotentialCoefficient (I := I) (fun t x => -metricScalarAt ((L.flow
          (-t)).restrictOpen (L.domain k)) x) p (parabolicPoint t y)) J z.1) z.2) atTop (J ×ˢ K)
          := by
  let S (n : ℕ) : SolutionOn (I := I) (M := L.domain k)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.localMetric k n }
  let S₀ : SolutionOn (I := I) (M := L.domain k)
      (RealTimeInterval.closed (-T) 0 (by linarith)) :=
    { base.metric := fun t => (L.flow t).restrictOpen (L.domain k) }
  have hconv : ∀ Q : Set (L.domain k), IsCompact Q → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-σ) 0,
        metricDerivNormSupOn Q m ((S n).base.metric t) (S₀.base.metric t)
          (L.space.metric.restrictOpen (L.domain k)) < ε := by
    intro Q hQ m ε hε
    obtain ⟨N, hN⟩ := L.localMetric_converges k Q hQ m hε
    exact ⟨N, fun n hn t ht => hN n hn t ⟨by linarith [ht.1], ht.2⟩⟩
  simpa only [zero_sub, sub_zero, neg_neg, S, S₀] using
    tendstoUniformlyOn_mixed_backward_euclidean_coefficient_jets
      S (fun n => L.localMetric_isSolutionOn hg k n) S₀ (L.restricted_isSolutionOn k)
      (by linarith : -T < -σ) (by linarith : -σ < 0) rfl Subset.rfl
      (L.space.metric.restrictOpen (L.domain k)) hconv 0 p hJ hJc
      (by simpa only [sub_zero, zero_sub, neg_neg] using hJt) hK hKt q r

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
