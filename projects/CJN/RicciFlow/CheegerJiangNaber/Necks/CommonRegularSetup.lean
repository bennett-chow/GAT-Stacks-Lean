/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.RegularityContract
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Restrict the regularity of one actual entropy setup to the common neck
buffer. This does not construct a heat kernel in the absence of a neck. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- Restrict both positive-time and spatial regularity without changing the
actual kernel, cutoff or correction constant. -/
theorem LocalEntropySetup.RegularOnBuffer.mono
    {A : LocalEntropySetup g p δ Ccut} {n : ℕ} {Cerror R T R' T' : ℝ}
    (h : A.RegularOnBuffer n Cerror R T)
    (hR' : 0 < R') (hT' : 0 < T') (hR : R' ≤ R) (hT : T' ≤ T) :
    A.RegularOnBuffer n Cerror R' T' := by
  let : MeasurableSpace M := borel M
  refine ⟨hR', hT', ?_, ?_⟩
  · intro x hx t ht
    exact h.2.2.1 x (riemannianBallOf_mono g p hR hx) t ⟨ht.1, ht.2.trans hT⟩
  · have heq : (fun z : (Ioc (0 : ℝ) T' ×ˢ riemannianBallOf g p R') =>
        A.entropy n Cerror z.val.1 z.val.2) =
        Function.uncurry (A.bufferedEntropy n Cerror R T) ∘ Subtype.val := by
      funext z
      exact (A.bufferedEntropy_eq n Cerror R T
        ⟨z.property.1.1, z.property.1.2.trans hT⟩
        (riemannianBallOf_mono g p hR z.property.2)).symm
    rw [heq]
    exact h.measurable_bufferedEntropy.comp measurable_subtype_coe

/-- At the allowed neck tolerances, the larger analytic buffer supplies the
exact `B₂ × (0,2]` regularity required by the common good-set contract. -/
theorem LocalEntropySetup.RegularOnBuffer.neck_buffer
    {A : LocalEntropySetup g p δ Ccut} {n : ℕ} {Cerror : ℝ}
    (h : A.RegularOnBuffer n Cerror (δ⁻¹ / 2) ((δ⁻¹) ^ 2))
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) :
    A.RegularOnBuffer n Cerror 2 2 := by
  have hinv : 4 ≤ δ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hδ).mpr
    linarith
  exact h.mono (by norm_num) (by norm_num) (by linarith) (by nlinarith)

end CheegerJiangNaber
