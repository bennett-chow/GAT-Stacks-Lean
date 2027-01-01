/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.RicciFlowTimeJets
import RicciFlow.Analysis.Integration.DensityEvolutionBounds

/-!
# Finite original-jet bounds for actual compact Ricci-flow integrals

The time scale is a positive number fixed at the evaluation time. Bounds on
finitely many original scalar-curvature and integrand jets imply a bound on
the actual integral derivative by the canonical majorant times actual volume.
No derivative of the scale or recursively generated integrand is an input.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff NNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {D : RealTimeInterval}

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Finite original time jets at one time, uniformly over the compact manifold,
control every actual Ricci-flow integral derivative. The right side is the
canonical numerical majorant multiplied by the actual current Riemannian volume. -/
theorem norm_iteratedDeriv_riemannianIntegral_le_of_isSolutionOn
    (S : SolutionOn (I := I) (M := X) D) (hS : IsSolutionOn S)
    {f : ℝ → X → V} {U : Set ℝ} (hU : IsOpen U) (hUD : U ⊆ D.regular)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun p : ℝ × X => f p.1 p.2) (U ×ˢ univ))
    (n : ℕ) (M C : ℕ → ℝ≥0) {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : t ∈ U)
    (hRb : ∀ x j, j < n →
      τ ^ (j + 1) * ‖iteratedDeriv j (fun s => S.scalar s x) t‖ ≤ M j)
    (hfb : ∀ x j, j ≤ n → τ ^ j * ‖iteratedDeriv j (fun s => f s x) t‖ ≤ C j) :
    τ ^ n * ‖iteratedDeriv n
        (fun s => ∫ x, f s x ∂riemannianVolumeMeasure I X (S.base.metric s)) t‖ ≤
      densityJetMajorant M C n 0 *
        (riemannianVolumeMeasure I X (S.base.metric t)).real univ := by
  let μ := riemannianVolumeMeasure I X (S.base.metric t)
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric t)
  rw [iteratedDeriv_riemannianIntegral_of_isSolutionOn S hS hU hUD hf n ht]
  have hb (x : X) : τ ^ n * ‖((densityTimeDerivative S.scalar)^[n] f) t x‖ ≤
      densityJetMajorant M C n 0 := by
    have hRs : ContDiffOn ℝ ∞ (fun s => S.scalar s x) U :=
      (((scalar_joint S hS).mono (prod_mono hUD Subset.rfl)).comp
        (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun _ hs => ⟨hs, mem_univ x⟩)).contDiffOn
    have hfs : ContDiffOn ℝ ∞ (fun s => f s x) U :=
      (hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun _ hs => ⟨hs, mem_univ x⟩)).contDiffOn
    simpa only [Nat.add_zero, iteratedDeriv_zero] using
      norm_iteratedDeriv_densityTimeIterate_le n 0 M C hτ
        ((hRs.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        ((hfs.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
        (by simpa only [Nat.add_zero] using hRb x)
        (by simpa only [Nat.add_zero] using hfb x)
  calc
    _ = ‖∫ x, τ ^ n • ((densityTimeDerivative S.scalar)^[n] f) t x ∂μ‖ := by
      rw [integral_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hτ.le n)]
    _ ≤ _ := norm_integral_le_of_norm_le_const (by
      filter_upwards [] with x
      simpa only [norm_smul, Real.norm_of_nonneg (pow_nonneg hτ.le n)] using hb x)

end DifferentialGeometry.PDE.RicciFlow
