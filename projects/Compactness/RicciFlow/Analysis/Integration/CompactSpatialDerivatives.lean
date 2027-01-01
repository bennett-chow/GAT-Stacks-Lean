/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Spatial derivatives of integrals over a compact parameter space

The integration parameter needs only joint continuity of the actual spatial
jets. No differentiability in that parameter is assumed. In particular, a compact
time interval may index a continuous family of spatially smooth functions.

The conclusions concern the actual pointwise integral and its actual iterated
Fréchet derivatives. A private Taylor-series argument proves their compatibility;
no derivatives of the output integral are supplied as hypotheses.
-/

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {X E F : Type*}
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} [IsFiniteMeasure μ] {U : Set E} {n : ℕ} {f : E → X → F}

private theorem hasFTaylorSeriesUpToOn_integral_compact
    (hU : IsOpen U) (hf : ∀ y, ContDiffOn ℝ n (fun x => f x y) U)
    (hjets : ∀ k ≤ n, ContinuousOn
      (fun p : E × X => iteratedFDeriv ℝ k (fun x => f x p.2) p.1) (U ×ˢ univ)) :
    HasFTaylorSeriesUpToOn n (fun x => ∫ y, f x y ∂μ)
      (fun x k => ∫ y, iteratedFDeriv ℝ k (fun z => f z y) x ∂μ) U := by
  have hint (k : ℕ) (hk : k ≤ n) (x : E) (hx : x ∈ U) :
      Integrable (fun y => iteratedFDeriv ℝ k (fun z => f z y) x) μ := by
    have hc : Continuous (fun y => iteratedFDeriv ℝ k (fun z => f z y) x) := by
      rw [← continuousOn_univ]
      exact (hjets k hk).comp (continuousOn_const.prodMk continuousOn_id)
        (fun y _ => ⟨hx, mem_univ y⟩)
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  constructor
  · intro x hx
    rw [ContinuousMultilinearMap.curry0_apply,
      ContinuousMultilinearMap.integral_apply (hint 0 (Nat.zero_le n) x hx)]
    simp only [iteratedFDeriv_zero_apply]
  · intro k hk x hx
    have hkn : k < n := by exact_mod_cast hk
    have hsucc : k + 1 ≤ n := Nat.succ_le_iff.mpr hkn
    let : NormedAddCommGroup (E [×k]→L[ℝ] F) :=
      ContinuousMultilinearMap.normedAddCommGroup'
    let : CompleteSpace (E [×k]→L[ℝ] F) :=
      ContinuousMultilinearMap.instCompleteSpace
    let : NormedAddCommGroup (E →L[ℝ] E [×k]→L[ℝ] F) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let L : (E [×(k + 1)]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×k]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => E) F).toContinuousLinearEquiv
    have hd := hasFDerivAt_integral_compactOn μ hU
      (fun x y => iteratedFDeriv ℝ k (fun z => f z y) x)
      (fun x y => L (iteratedFDeriv ℝ (k + 1) (fun z => f z y) x))
      (hjets k hkn.le) (L.continuous.comp_continuousOn (hjets (k + 1) hsucc))
      (fun z hz y => by
        have hd := (((hf y).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast hkn)).hasFDerivAt
        convert hd using 1
        rfl)
      x hx
    have hcomm : (∫ y, L (iteratedFDeriv ℝ (k + 1) (fun z => f z y) x) ∂μ) =
        L (∫ y, iteratedFDeriv ℝ (k + 1) (fun z => f z y) x ∂μ) := by
      convert ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
        (E := E [×(k + 1)]→L[ℝ] F) (F := E →L[ℝ] E [×k]→L[ℝ] F)
        (by exact L) (fun y => iteratedFDeriv ℝ (k + 1) (fun z => f z y) x) using 1
    rw [hcomm] at hd
    exact hd.hasFDerivWithinAt
  · intro k hk
    have hkn : k ≤ n := by exact_mod_cast hk
    exact continuousOn_integral_of_compact_support isCompact_univ (hjets k hkn)
      (fun _ y _ hy => (hy (mem_univ y)).elim)

/-- Integrating a family with continuous spatial jets through a finite order preserves that
spatial regularity. The compact integration parameter need not be differentiable. -/
theorem contDiffOn_integral_of_continuous_iteratedFDeriv
    (hU : IsOpen U) (hf : ∀ y, ContDiffOn ℝ n (fun x => f x y) U)
    (hjets : ∀ k ≤ n, ContinuousOn
      (fun p : E × X => iteratedFDeriv ℝ k (fun x => f x p.2) p.1) (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun x => ∫ y, f x y ∂μ) U := by
  exact (hasFTaylorSeriesUpToOn_integral_compact hU hf hjets).contDiffOn

/-- Every iterated spatial derivative through the stated order is the integral of the actual
input derivative. The identity holds on the open spatial domain, including order zero. -/
theorem iteratedFDeriv_integral_of_continuous_iteratedFDeriv
    (hU : IsOpen U) (hf : ∀ y, ContDiffOn ℝ n (fun x => f x y) U)
    (hjets : ∀ k ≤ n, ContinuousOn
      (fun p : E × X => iteratedFDeriv ℝ k (fun x => f x p.2) p.1) (U ×ˢ univ))
    {k : ℕ} (hk : k ≤ n) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ k (fun z => ∫ y, f z y ∂μ) x =
      ∫ y, iteratedFDeriv ℝ k (fun z => f z y) x ∂μ := by
  rw [← iteratedFDerivWithin_of_isOpen k hU hx]
  have h := hasFTaylorSeriesUpToOn_integral_compact (μ := μ) hU hf hjets
  exact (h.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hU.uniqueDiffOn hx).symm

end DifferentialGeometry.Integral.Measure
