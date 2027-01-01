/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSquareComparison

/-! Norm domination using only smoothness on the original closed slab.
Regularized norms and the compact comparison theorem handle their zeros. -/

noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The norm of an actual one-form heat solution is bounded by scalar
heat evolution of its initial norm. Smooth metric extension beyond the
closed interval is unnecessary. -/
theorem IsOneFormHeatSolution.norm_le_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {s t : ℝ}
    (hK : IsEvolvingHeatKernel g s t K) (hst : s < t)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ univ))
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha)
    (hflow : ∀ r ∈ Ioo s t, ∀ x (v w : TangentSpace I x),
      HasDerivAt (fun q => (g q).inner x v w) (-2 * ricciTensor (g r) x v w) r) :
    ∀ x, Real.sqrt (normSq0S (g t) x 1 (alpha t x)) ≤
      kernelEvolution g K s (fun y => Real.sqrt (normSq0S (g s) y 1 (alpha s y))) t x := by
  intro x
  let N := fun r y => normSq0S (g r) y 1 (alpha r y)
  have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => N p.1 p.2) (Icc s t ×ˢ univ) :=
    normSq_covariant_family_contMDiffOn g (fun r y => alpha r y)
      hg ha.smooth
  have hn (r : ℝ) (y : M) : 0 ≤ N r y := normSq0S_nonneg (g r) y 1 (alpha r y)
  let μ := conjugateKernelMeasure g K t x s
  have : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate le_rfl hst.le le_rfl x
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
      (ha.equation r hr y) hε).trans ?_
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg ε)
        (normSq0S_nonneg (g r) y 2 (metricNabla0S (g r) (alpha r) y))))
      (pow_nonneg (Real.sqrt_nonneg _) 3)
  have hus (r : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    intro y
    exact (Real.contDiffAt_sqrt
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (hn r y)).ne').contMDiffAt.comp y
        (contMDiffAt_const.add (normSq0S_smooth (g r) (alpha r)).contMDiffAt)
  have hud (r : ℝ) (hr : r ∈ Ioo s t) (y : M) :
      DifferentiableAt ℝ (fun q => u q y) r := by
    have hd := oneForm_heat_norm_evolution g alpha (hflow r hr y) (ha.equation r hr y)
    exact ((hd.const_add (ε ^ 2)).sqrt
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (hn r y)).ne').differentiableAt
  have hcomp := subsolution_le_kernelEvolution_of_C2 hK le_rfl hst le_rfl u
    hu.continuousOn (fun r _ => (hus r).of_le (by simp)) hud
    (fun r hr y => by simpa only [sliceLaplacian] using sub_nonpos.mp (hsub r hr y))
    (u s) (hus s).continuous (fun _ => le_rfl) t ⟨hst.le, le_rfl⟩ x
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
    rw [hK.kernelEvolution_eq_integral le_rfl hst.le le_rfl,
      hK.kernelEvolution_eq_integral le_rfl hst.le le_rfl]
    calc
      (∫ y, u s y ∂μ) ≤ ∫ y, Real.sqrt (N s y) + ε ∂μ :=
        integral_mono hiu (hi.add (integrable_const ε)) hpoint
      _ = (∫ y, Real.sqrt (N s y) ∂μ) + ε := by
        rw [integral_add hi (integrable_const ε), integral_const]
        simp
  exact (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ε))).trans (hcomp.trans hlim)


end RicciFlow.Analysis.Heat.Evolving
