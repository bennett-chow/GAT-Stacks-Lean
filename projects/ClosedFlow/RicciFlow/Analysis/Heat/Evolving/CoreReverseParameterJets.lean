/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreJointChart
import RicciFlow.Geometry.Metric.Family.ForwardChartCoefficients
import RicciFlow.Geometry.Metric.Family.EndpointRestriction
import RicciFlow.Analysis.Parabolic.LocalCylinder.ClosedParameterJets

/-! # Forward equations in the reversed earlier parameter convention -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- Every actual earlier time-space parameter within-jet of the supplied core kernel
satisfies the original forward chart equation in the later variables. The later
closed slab includes the final time; the earlier closed slab includes the original earliest time.
The earlier parameter is reversed time, exactly as in the uniform full-jet bound.
The same kernel and core map are used in both variables. -/
theorem earlier_core_reverse_parameter_within_jets_forward_equation
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b c d σ τ : ℝ} (hab : a < b) (hστ : σ < τ)
    (haτ : a ≤ -τ) (hσc : -σ < c) (hcd : c < d) (hdb : d ≤ b)
    (hg : LocallySmoothOn g (Icc a b)) (hK : IsEvolvingHeatKernel G a b K)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ t ∈ Icc a b,
      Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ = (g t).restrictOpen U)
    (p q : U) (k : ℕ)
    (v : Fin k → ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    let A := fun t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
      (fun r => (g r).restrictOpen U) p i j (parabolicPoint t x))
    let drift := fun t x => ∑ i, parabolicChartDriftCoefficient
      (fun r => (g r).restrictOpen U) p i (parabolicPoint t x) •
        EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
    let D := Icc σ τ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)
    let u := fun t (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (y : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      K (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm x))).val t
        (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm y.2))).val (-y.1)
    ContDiffOn ℝ ∞
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =>
        iteratedFDerivWithin ℝ k (u z.1 z.2.1) D z.2.2 v)
      (Icc c d ×ˢ (((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) ×ˢ
        (Icc σ τ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)))) ∧
    ∀ t ∈ Icc c d,
      ∀ x ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target,
      ∀ y ∈ Icc σ τ ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target),
        cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
          A drift (fun s z => iteratedFDerivWithin ℝ k (u s z) D y v) t x = 0 := by
  intro A drift D u
  have hp := (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  have hq := (isOpen_extChartAt_target (I := I) q).preimage (toEuclidean (E := E)).symm.continuous
  have hs := forward_chart_coefficients_contDiffOn
    (fun r => (g r).restrictOpen U) hab (hg.restrictOpen hab U) p
  have htime : Icc c d ⊆ Icc a b := Icc_subset_Icc (show a ≤ c by linarith) hdb
  have hacc : D ⊆ closure (interior D) := by
    dsimp only [D]
    rw [interior_prod_eq, interior_Icc, hq.interior_eq, closure_prod_eq, closure_Ioo hστ.ne]
    exact prod_mono Subset.rfl subset_closure
  apply parameter_within_jet_smooth_and_equation hcd hp
    ((uniqueDiffOn_Icc hστ).prod hq.uniqueDiffOn) hacc
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) A drift
    (fun t z => u t z.1 z.2)
  · have hj := core_kernel_joint_chart_contDiffOn (a := a) (e := -σ)
      hK.smooth hσc hdb U V Φ p q
    have hmap : ContDiff ℝ ∞
        (fun z : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =>
            (z.1, (z.2.1, (-z.2.2.1, z.2.2.2)))) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).neg).prodMk
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    apply hj.comp hmap.contDiffOn
    intro z hz
    exact ⟨hz.1, hz.2.1, ⟨by linarith [hz.2.2.1.2], by linarith [hz.2.2.1.1]⟩, hz.2.2.2⟩
  · intro i j
    exact (hs.1 i j).mono (prod_mono htime Subset.rfl)
  · exact hs.2.mono (prod_mono htime Subset.rfl)
  · intro t ht x hx y hy
    exact later_core_cylinder_equation g G hcd hK
      (show a ≤ -y.1 by linarith [hy.1.2])
      (show -y.1 < c by linarith [hy.1.1]) hdb
      U V Φ (fun t ht => hmetric t (htime ht))
      (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm y.2))).val p
      (parabolicPoint t x) ht hx
end RicciFlow.Analysis.Heat.Evolving
