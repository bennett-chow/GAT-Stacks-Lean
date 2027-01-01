/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Flow.RicciFlow.OneFormNormEvolution
import RicciFlow.Geometry.Metric.CovariantFamilyNorm

/-!
# Domination for the moving one-form heat equation

A smooth solution of the Levi-Civita rough-minus-Ricci equation on a compact
Ricci flow is dominated in norm by the scalar heat evolution of its initial
norm. The initial norm need only be continuous: regularization handles its
zeros. Construction of the one-form propagator is a separate result.
-/

noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Topology Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Norm domination for an actual smooth solution of the rough-minus-Ricci
one-form equation, using the scalar kernel of the same metric family. -/
theorem oneForm_heat_norm_le_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : ℝ × M => (⟨p.2, alpha p.1 p.2⟩ : TotalSpace (Tensor0SModel 1 ℝ E)
        (fun x => Tensor0SSpace 1 I x))) (Icc s t ×ˢ (univ : Set M)))
    (hflow : ∀ r ∈ Ioo s t, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun q => (g q).inner x v w) (-2 * ricciTensor (g r) x v w) r)
    (hheat : ∀ r ∈ Ioo s t, ∀ (x : M) (v : TangentSpace I x),
      HasDerivAt (fun q => alpha q x (fun _ : Fin 1 => v))
        ((roughLap0SField (g r) (alpha r) x -
          covariantEndomorphismAction0S (alpha r x) (ricciSharp (g r) x))
            (fun _ : Fin 1 => v)) r)
    (x : M) :
    Real.sqrt (normSq0S (g t) x 1 (alpha t x)) ≤
      kernelEvolution g K s (fun y => Real.sqrt (normSq0S (g s) y 1 (alpha s y))) t x := by
  let N := fun r y => normSq0S (g r) y 1 (alpha r y)
  have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => N p.1 p.2) (Icc s t ×ˢ univ) :=
    normSq_covariant_family_contMDiffOn g (fun r y => alpha r y)
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
      hsmooth
  have hn (r : ℝ) (y : M) : 0 ≤ N r y := normSq0S_nonneg (g r) y 1 (alpha r y)
  let μ := conjugateKernelMeasure g K t x s
  have : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hi : Integrable (fun y => Real.sqrt (N s y)) μ :=
    ((normSq0S_smooth (g s) (alpha s)).continuous.sqrt).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let u := fun r y => Real.sqrt (ε ^ 2 + N r y)
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc s t ×ˢ univ) := by
    intro p hp
    have hpos : 0 < ε ^ 2 + N p.1 p.2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (hn p.1 p.2)
    exact (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp_contMDiffWithinAt p
      (contMDiffWithinAt_const.add (hN p hp))
  have hsub : ∀ r ∈ Ioo s t, ∀ y : M,
      deriv (fun q => u q y) r - laplacian (LeviCivita (g r)) (g r) (u r) y ≤ 0 := by
    intro r hr y
    refine (oneForm_heat_regularized_norm_bound g alpha (hflow r hr y)
      (hheat r hr y) hε).trans ?_
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg ε)
        (normSq0S_nonneg (g r) y 2 (metricNabla0S (g r) (alpha r) y))))
      (pow_nonneg (Real.sqrt_nonneg _) 3)
  have hcomp := subsolution_le_kernelEvolution hK hg has hst htb u
    (hu.mono (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩)) hu.continuousOn hsub x
  have hiu : Integrable (u s) μ :=
    (((continuous_const.add (normSq0S_smooth (g s) (alpha s)).continuous).sqrt) :
      Continuous (u s)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (y : M) : u s y ≤ Real.sqrt (N s y) + ε := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · exact add_nonneg (Real.sqrt_nonneg _) hε.le
    · have he := Real.sq_sqrt (hn s y)
      nlinarith [mul_nonneg (Real.sqrt_nonneg (N s y)) hε.le]
  have hlim : kernelEvolution g K s (u s) t x ≤
      kernelEvolution g K s (fun y => Real.sqrt (N s y)) t x + ε := by
    rw [hK.kernelEvolution_eq_integral has hst.le htb,
      hK.kernelEvolution_eq_integral has hst.le htb]
    calc
      (∫ y, u s y ∂μ) ≤ ∫ y, Real.sqrt (N s y) + ε ∂μ :=
        integral_mono hiu (hi.add (integrable_const ε)) hpoint
      _ = (∫ y, Real.sqrt (N s y) ∂μ) + ε := by
        rw [integral_add hi (integrable_const ε), integral_const]
        simp
  exact (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ε))).trans (hcomp.trans hlim)

end RicciFlow.Analysis.Heat.Evolving
