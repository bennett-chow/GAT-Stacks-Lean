/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakMaurerCartan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weak structure transport in the original coefficient norm

A specified continuous linear equivalence carrying the actual bilinear bracket
to the canonical tangent bracket transports the weak equation. No new norm or
inner-product core is installed on the original coefficient space.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]

/-- A genuine bracket-compatible coefficient equivalence transports the
actual test identity to the canonical weak Maurer--Cartan equation. The
original norms and topology of both coefficient spaces are retained. -/
theorem hasWeakMaurerCartanEquationOn_of_bilinear_transport
    (B : L →L[ℝ] L →L[ℝ] L) (e : L ≃L[ℝ] GroupLieAlgebra I G)
    (he : ∀ a b, tangentBracket (I := I) (G := G) (e a) (e b) = e (B a b))
    {omega : P → P →L[ℝ] L} {U : Set P} {μ : Measure P}
    (hweak : ∀ u v : P, ∀ f : P → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        (∫ y, (fderiv ℝ f y u) • omega y v - (fderiv ℝ f y v) • omega y u ∂μ) =
          ∫ y, f y • B (omega y u) (omega y v) ∂μ) :
    HasWeakMaurerCartanEquationOn (I := I) (G := G)
      (fun x => e.toContinuousLinearMap.comp (omega x)) U μ := by
  intro u v f hf hc hs
  change (∫ y, (fderiv ℝ f y u) • e (omega y v) -
    (fderiv ℝ f y v) • e (omega y u) ∂μ) =
      ∫ y, f y • tangentBracket (I := I) (G := G) (e (omega y u)) (e (omega y v)) ∂μ
  simp_rw [he, ← e.map_smul, ← e.map_sub]
  rw [e.integral_comp_comm, e.integral_comp_comm, hweak u v f hf hc hs]

end LieGroup
