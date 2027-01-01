/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.Neighborhoods
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall

/-! # Agreement of the slab and ambient P-star neighborhood APIs -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Transport

/-- Forget only the proof that a spacetime point belongs to the
certified closed time slab. -/
def slabPointEmbedding (M : Type*) (a b : ℝ) : SlabPoint M a b ↪ M × ℝ where
  toFun p := (p.1, p.2.1)
  inj' := by
    intro p q h
    exact Prod.ext (congrArg (fun z : M × ℝ => z.1) h)
      (Subtype.ext (congrArg (fun z : M × ℝ => z.2) h))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The ambient smooth-kernel neighborhood restricted to the physical
slab is exactly the paper-I transport neighborhood, with the same
actual probabilities and closed time bounds. No flow equation is used. -/
theorem preimage_kernelParabolicNeighborhood_slab
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (p : SlabPoint M a b) (A Tm Tp : ℝ≥0) :
    (slabPointEmbedding M a b) ⁻¹'
      kernelParabolicNeighborhood hK (slabPointEmbedding M a b p) A Tm Tp =
      transportNeighborhood g K hK p A Tm Tp := by
  ext q
  constructor
  · rintro ⟨has, _, hsq, _, hu, hw⟩
    exact ⟨has, sub_le_self _ Tm.coe_nonneg, hsq, hu, hw⟩
  · rintro ⟨has, _, hsq, hu, hw⟩
    exact ⟨has, p.2.2.2, hsq, q.2.2.2, hu, hw⟩

/-- In particular the two actual P-star ball APIs agree on the slab. -/
theorem preimage_kernelParabolicBall_slab
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (p : SlabPoint M a b) (r : ℝ≥0) :
    (slabPointEmbedding M a b) ⁻¹'
      kernelParabolicBall hK (slabPointEmbedding M a b p) r = transportBall g K hK p r := by
  exact preimage_kernelParabolicNeighborhood_slab hK p r (r ^ 2) (r ^ 2)

end RicciFlow.Bamler.Transport
