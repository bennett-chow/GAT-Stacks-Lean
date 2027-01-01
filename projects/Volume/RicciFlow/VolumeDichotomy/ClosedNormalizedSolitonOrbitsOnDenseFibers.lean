/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonModelFromCoherentRegularHeat

/-! # The regular characteristic fibers in the normalized soliton coordinates -/
noncomputable section
open Set Function MeasureTheory Bamler Bamler.MetricFlow
open scoped NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

variable {T : Set ℝ} {hT : IsSolitonTimes T} {F : MetricFlow.{u} T}
  {μ : F.ConjugateHeatFlow} {b : T}
  (A : SolitonModel hT F μ (NormalizedSlice hT F b))
  (D : (s t : T) → F.Slice s ≃ F.Slice t)
  (compose : ∀ r s t x, D s t (D r s x) = D r t x)
  (coordinates : ∀ t x, A.phi t x = NormalizedSlice.mk hT F b (D t b x))

include compose coordinates

/-- Relative to the specified normalization, following a fixed model point
to another physical age recovers the prescribed completed slice map. -/
theorem normalized_soliton_transfer_eq_coherent_slice_map (s t : T) (x : F.Slice s) :
    A.phiInv t (A.phi s x) = D s t x := by
  apply A.phi_injective t
  rw [A.phi_phiInv,coordinates s,coordinates t,compose]

/-- The regular points of a dense reference fiber give a dense set of model points.
At every physical time each such point is represented by the characteristic from
that same reference point. -/
theorem normalized_soliton_dense_regular_orbits {V : T → Type v}
    (e : (s : T) → V s → F.Slice s) (dense : DenseRange (e b))
    (move : (s t : T) → V s → V t)
    (agrees : ∀ s t y, D s t (e s y) = e t (move s t y)) :
    DenseRange (A.phi b ∘ e b) ∧
      ∀ (s t : T) (y : V s), A.phiInv t (A.phi s (e s y)) = e t (move s t y) := by
  have sur : Surjective (A.phi b) := fun x => ⟨A.phiInv b x,A.phi_phiInv b x⟩
  have pos : 0 < (solitonScale b : ℝ) := NNReal.coe_pos.mpr (solitonScale_pos (hT.neg b.2))
  have cont : LipschitzWith (solitonScale b)⁻¹ (A.phi b) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_inv,A.dist_eq b x y,inv_mul_cancel_left₀ pos.ne']
  refine ⟨sur.denseRange.comp dense cont.continuous,?_⟩
  intro s t y
  exact (normalized_soliton_transfer_eq_coherent_slice_map A D compose coordinates s t
    (e s y)).trans (agrees s t y)

end RicciFlow.VolumeDichotomy
