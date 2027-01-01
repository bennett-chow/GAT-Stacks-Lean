/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelComposition

/-!
# Contraction against the same kernel's conjugate measure

Continuous initial data and the actual closed-slab solution give integrable
spatial slices, including the terminal endpoint. Expectation bounds absolute
values, and composition transports that bound to the original earlier measure.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Evolution by one supplied kernel contracts L¹ against its own conjugate measures. -/
theorem IsEvolvingHeatKernel.integral_abs_kernelEvolution_le_initial
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hTb : T ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (p : M) :
    (∫ x, |kernelEvolution g K s φ t x|
      ∂conjugateKernelMeasure g K T p t) ≤
      ∫ x, |φ x| ∂conjugateKernelMeasure g K T p s := by
  rcases hst.eq_or_lt with heq | hst
  · subst t
    simp only [kernelEvolution_self, le_refl]
  · have htb := htT.trans hTb
    have hsb : s < b := hst.trans_le htb
    have hc (ψ : M → ℝ) (hψ : Continuous ψ) :
        Continuous (kernelEvolution g K s ψ t) :=
      (hK.solvesContinuousData s ⟨has, hsb⟩ ψ hψ).continuous.comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨hst.le, htb⟩, Set.mem_univ _⟩)
    let := hK.isProbabilityMeasure_conjugate (has.trans hst.le) htT hTb p
    have hleft : Integrable (fun x => |kernelEvolution g K s φ t x|)
        (conjugateKernelMeasure g K T p t) :=
      (hc φ hφ).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hright : Integrable (kernelEvolution g K s (fun x => |φ x|) t)
        (conjugateKernelMeasure g K T p t) :=
      (hc _ hφ.abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpoint (x : M) :
        |kernelEvolution g K s φ t x| ≤ kernelEvolution g K s (fun y => |φ y|) t x := by
      let := hK.isProbabilityMeasure_conjugate has hst.le htb x
      have hi : Integrable φ (conjugateKernelMeasure g K t x s) :=
        hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hK.kernelEvolution_eq_integral has hst.le htb x,
        hK.kernelEvolution_eq_integral has hst.le htb x]
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_of_norm_le (f := φ) hi.norm (ae_of_all _ fun _ => le_rfl)
    calc
      (∫ x, |kernelEvolution g K s φ t x| ∂conjugateKernelMeasure g K T p t) ≤
          ∫ x, kernelEvolution g K s (fun y => |φ y|) t x
            ∂conjugateKernelMeasure g K T p t := integral_mono hleft hright hpoint
      _ = kernelEvolution g K s (fun y => |φ y|) T p :=
        hK.integral_kernelEvolution has hst htT hTb _ hφ.abs p
      _ = ∫ x, |φ x| ∂conjugateKernelMeasure g K T p s :=
        hK.kernelEvolution_eq_integral has (hst.le.trans htT) hTb p _

end RicciFlow.Analysis.Heat.Evolving
