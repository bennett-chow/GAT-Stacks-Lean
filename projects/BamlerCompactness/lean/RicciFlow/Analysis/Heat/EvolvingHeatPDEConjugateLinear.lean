/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-!
# Linearity of the classical conjugate heat equation

The classical solutions `IsConjugateHeatOn g c d v` of the conjugate heat equation
`-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v` on `[c, d]` (journal (3.10) of Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023) form a linear space:
the zero function is a solution, and sums, constant multiples and finite sums of solutions are
solutions. The Laplacian is additive and homogeneous on smooth slices (DifferentialGeometry's
`laplacian_add_at`, `laplacian_smul_at`, with `gradientFun_contMDiffAt` for the regularity of
the gradients). Also: a function that is a classical solution on every compact subinterval of
an open interval is jointly smooth on that open interval.

Lane L6c, step S4a (scout S-L6C, P-S3K's plan §5): finite mixtures of conjugate heat kernels have
the mixtures of the kernel densities as densities.

## Main results

* `IsConjugateHeatOn.zero`, `IsConjugateHeatOn.add`, `IsConjugateHeatOn.const_mul`,
  `IsConjugateHeatOn.finsetSum`: linearity.
* `contMDiffOn_Ioo_of_forall_isConjugateHeatOn`: joint smoothness on the open interval.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure (traceTimeDerivMetric)
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ}

/-- **The zero function solves the conjugate heat equation** on every `[c, d]`: its slices are
constant, so their Laplacians vanish (`laplacian_const`). -/
theorem IsConjugateHeatOn.zero (g : ℝ → SmoothRiemannianMetric I M) (c d : ℝ) :
    IsConjugateHeatOn g c d fun _ _ => 0 where
  jointSmooth := contMDiffOn_const
  jointCont := continuousOn_const
  sliceSmooth _ _ := contMDiff_const
  equation t _ x := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    change (0 : ℝ) = -laplacian (LeviCivita (g t)) (g t) (fun _ : M => (0 : ℝ)) x - _ * 0
    rw [laplacian_const]
    ring

/-- **Sums of classical conjugate heat solutions** are classical conjugate heat solutions: the
Laplacian of the sum of two smooth slices is the sum of their Laplacians (`laplacian_add_at`). -/
theorem IsConjugateHeatOn.add {v w : ℝ → M → ℝ} (hv : IsConjugateHeatOn g c d v)
    (hw : IsConjugateHeatOn g c d w) : IsConjugateHeatOn g c d fun t x => v t x + w t x where
  jointSmooth := hv.jointSmooth.add hw.jointSmooth
  jointCont := hv.jointCont.add hw.jointCont
  sliceSmooth t ht := (hv.sliceSmooth t ht).add (hw.sliceSmooth t ht)
  equation t ht x := by
    have hvt := hv.sliceSmooth t (Ioo_subset_Icc_self ht)
    have hwt := hw.sliceSmooth t (Ioo_subset_Icc_self ht)
    have hlap : sliceLaplacian g t (fun y => v t y + w t y) x =
        sliceLaplacian g t (v t) x + sliceLaplacian g t (w t) x :=
      laplacian_add_at _ _ (Eventually.of_forall fun y => (hvt y).mdifferentiableAt (by simp))
        (Eventually.of_forall fun y => (hwt y).mdifferentiableAt (by simp))
        ((gradientFun_contMDiffAt _ (hvt x)).mdifferentiableAt (by simp))
        ((gradientFun_contMDiffAt _ (hwt x)).mdifferentiableAt (by simp))
    refine ((hv.equation t ht x).add (hw.equation t ht x)).congr_deriv ?_
    change _ = -sliceLaplacian g t (fun y => v t y + w t y) x -
      (1 / 2) * traceTimeDerivMetric I g t x * (v t x + w t x)
    rw [hlap]
    ring

/-- **Constant multiples of classical conjugate heat solutions** are classical conjugate heat
solutions: the Laplacian is homogeneous on smooth slices (`laplacian_smul_at`). -/
theorem IsConjugateHeatOn.const_mul {v : ℝ → M → ℝ} (hv : IsConjugateHeatOn g c d v) (a : ℝ) :
    IsConjugateHeatOn g c d fun t x => a * v t x where
  jointSmooth := contMDiffOn_const.mul hv.jointSmooth
  jointCont := continuousOn_const.mul hv.jointCont
  sliceSmooth t ht := contMDiff_const.mul (hv.sliceSmooth t ht)
  equation t ht x := by
    have hvt := hv.sliceSmooth t (Ioo_subset_Icc_self ht)
    have hlap : sliceLaplacian g t (fun y => a * v t y) x = a * sliceLaplacian g t (v t) x :=
      laplacian_smul_at _ _ a (Eventually.of_forall fun y => (hvt y).mdifferentiableAt (by simp))
        ((gradientFun_contMDiffAt _ (hvt x)).mdifferentiableAt (by simp))
    refine ((hv.equation t ht x).const_mul a).congr_deriv ?_
    change _ = -sliceLaplacian g t (fun y => a * v t y) x -
      (1 / 2) * traceTimeDerivMetric I g t x * (a * v t x)
    rw [hlap]
    ring

/-- **Finite sums of classical conjugate heat solutions** are classical conjugate heat
solutions (`IsConjugateHeatOn.zero` and `IsConjugateHeatOn.add`). -/
theorem IsConjugateHeatOn.finsetSum {ι : Type*} (s : Finset ι) {v : ι → ℝ → M → ℝ}
    (hv : ∀ i ∈ s, IsConjugateHeatOn g c d (v i)) :
    IsConjugateHeatOn g c d fun t x => ∑ i ∈ s, v i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsConjugateHeatOn.zero g c d
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hv a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

/-- **Joint smoothness on an open interval**: a classical conjugate heat solution on every
`[c, d]` with `a < c ≤ d < b` is jointly smooth on `(a, b) × M` (each point is interior to a slab
`(c, d) × M`). -/
theorem contMDiffOn_Ioo_of_forall_isConjugateHeatOn {a b : ℝ} {v : ℝ → M → ℝ}
    (hv : ∀ c d, a < c → c ≤ d → d < b → IsConjugateHeatOn g c d v) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => v q.1 q.2)
      (Ioo a b ×ˢ univ) := by
  rintro ⟨σ, x⟩ ⟨hσ, -⟩
  have h := (hv ((a + σ) / 2) ((σ + b) / 2) (by linarith [hσ.1]) (by linarith [hσ.1, hσ.2])
    (by linarith [hσ.2])).jointSmooth
  have hmem : Ioo ((a + σ) / 2) ((σ + b) / 2) ×ˢ (univ : Set M) ∈ 𝓝 (σ, x) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, mem_univ _⟩
  exact (h.contMDiffAt hmem).contMDiffWithinAt

end RicciFlow.Analysis.Heat.SmoothKernel

end
