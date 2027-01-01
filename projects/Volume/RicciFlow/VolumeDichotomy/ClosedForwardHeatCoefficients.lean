/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicCore

/-! # Forward zero-potential coefficients from the established backward jets -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Reversing the engine clock transfers the metric coefficient jet contract.
The forward heat equation has zero potential, independently of the potential
in the original backward coefficient contract. -/
theorem closedForward_coefficient_time_reversal
    (U : Opens M) {T : ℝ}
    {m : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    {m₀ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    {P : ℕ → ℝ → U → ℝ} {P₀ : ℝ → U → ℝ}
    (hback : ParabolicCoefficientConvergence U T m m₀ P P₀) :
    ParabolicCoefficientConvergence U T (fun n t => m n (T-t))
      (fun t => m₀ (T-t)) (fun _ _ _ => 0) (fun _ _ => 0) where
  contDiffOn := by
    intro p a b ha hab hb
    have hj := hback.contDiffOn p (a := T-b) (b := T-a)
      (by linarith) (by linarith) (by linarith)
    have he : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (T-z.1,z.2)) := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hm : MapsTo
        (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => (T-z.1,z.2))
        (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target))
        (Icc (T-b) (T-a) ×ˢ
          ((toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target)) :=
      fun z hz => ⟨⟨by linarith [hz.1.2],by linarith [hz.1.1]⟩,hz.2⟩
    refine ⟨fun n => ⟨fun i j => (((hj.1 n).1 i j).comp he.contDiffOn hm).congr
          fun z _ => ?_, ((hj.1 n).2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
        (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ => rfl⟩,
      fun i j => ((hj.2.1 i j).comp he.contDiffOn hm).congr fun z _ => ?_,
      (hj.2.2.1.comp he.contDiffOn hm).congr fun z _ => ?_,
      (contDiffOn_const (c := (0 : ℝ))).congr fun _ _ => rfl⟩ <;>
    simp only [Function.comp_apply, parabolicChartPrincipalCoefficient,
      parabolicChartDriftCoefficient, parabolicChartChristoffelCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space]
  tendstoUniformlyOn := by
    intro p a b ha hab hb K hK hKt q d
    have hj := hback.tendstoUniformlyOn p (a := T-b) (b := T-a)
      (by linarith) (by linarith) (by linarith) hK hKt q d
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have hh := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub
        (fun n t w => parabolicChartPrincipalCoefficient (m n) p i j (parabolicPoint t w))
        (fun t w => parabolicChartPrincipalCoefficient m₀ p i j (parabolicPoint t w))
        T a b K q d (hj.1 i j)
      simp only [parabolicChartPrincipalCoefficient, euclideanChartPoint, parabolicPoint_time,
        parabolicPoint_space] at hh ⊢
      exact hh
    · have hh := tendstoUniformlyOn_iteratedFDeriv_iteratedDerivWithin_comp_const_sub
        (fun n t w => ∑ k, parabolicChartDriftCoefficient (m n) p k (parabolicPoint t w) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        (fun t w => ∑ k, parabolicChartDriftCoefficient m₀ p k (parabolicPoint t w) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        T a b K q d hj.2.1
      simp only [parabolicChartDriftCoefficient, parabolicChartChristoffelCoefficient,
        parabolicPoint_time, parabolicPoint_space] at hh ⊢
      exact hh
    · exact Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
        Eventually.of_forall fun n z _ => by simpa using hε
  elliptic := by
    intro p a b ha hab hb K hK hKt
    obtain ⟨ell,hell,he⟩ := hback.elliptic p (a := T-b) (b := T-a)
      (by linarith) (by linarith) (by linarith) hK hKt
    refine ⟨ell,hell,he.mono ?_⟩
    intro n hn t ht y hy
    have hh := hn (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ y hy
    simpa only [parabolicChartPrincipalCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space] using hh

end RicciFlow.VolumeDichotomy
