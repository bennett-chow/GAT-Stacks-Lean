/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted computation of the curvature of the adapted volume.
-/
import IncomingAffineGauge

/-! # The log density in a fixed holomorphic chart

The adapted chart supplies one local Cartier frame at its center.
Its holomorphic coefficient is nonzero there, so the logarithm of
the density is smooth. Only the squared frame norm contributes to
the curvature. The same frame works for every pair of tangent vectors.
-/

noncomputable section
open Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open ComplexManifold.PotentialCurrent
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "II" => 𝓘(ℝ, F)

variable {κ : Type*} {r : V → (Sℂ ⟶ X)} {U : κ → X.Opens} {d : κ → X.functionField}
    {S : κ → (Sℂ ⟶ X) → ℝ}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ} {C : ℝ} {D : V → F → ℝ}

/-- Compute the log density and its curvature in the frame witnessing the
adapted chart formula. No transition to a prescribed second frame is needed. -/
theorem class_density (hD : HasAdaptedChartDensity r Q E ℓ U d S C D) (hC : 0 < C)
    (hp : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < S j (r v))
    (hs : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      ContDiffAt ℝ ∞ ((fun y => S j (r y)) ∘ (chartAt F v).symm) (chartAt F v v))
    (hpos : ∀ v, 0 < D v (chartAt F v v)) (v : V) :
    ContDiffAt ℝ ∞ (Real.log ∘ D v) (chartAt F v v) ∧
    ∃ j, r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
      ∀ u w : TangentSpace II v,
        2 * modelDdc (Real.log ∘ D v) (chartAt F v v) u w =
          (-2 / (ℓ : ℝ)) * localDdc (fun y => Real.log (S j (r y))) v u w := by
  obtain ⟨c, j, hj, a, σ, ha, _, hz, hσ, he⟩ := hD v
  let b := chartAt F v
  let z := b v
  have hn : σ z ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (ha.map (nativeDiscPointEvaluation (r v))).ne_zero
      (pow_ne_zero ℓ c.nonsingular)
  have hS := hs j v hj
  have h₀ := hp j v hj
  refine ⟨?_, j, hj, klt_chart_curvature v (fun y => S j (r y)) (D v) σ hC ℓ hS h₀ hσ hn he⟩
  let W := (fun y => S j (r y)) ∘ b.symm
  have hw : 0 < W z := by
    unfold W
    rw [Function.comp_apply, show b.symm z = v from b.left_inv (mem_chart_source F v)]
    exact h₀
  have ht : ContDiffAt ℝ ∞ (fun y => ‖σ y‖ ^ 2 / W y) z :=
    ((hσ.restrict_scalars ℝ).norm_sq ℂ).div hS hw.ne'
  have hq : 0 < ‖σ z‖ ^ 2 / W z := div_pos (pow_pos (norm_pos_iff.mpr hn) _) hw
  have hd : ContDiffAt ℝ ∞ (fun y => C * (‖σ y‖ ^ 2 / W y) ^ (1 / (ℓ : ℝ))) z :=
    contDiffAt_const.mul (ht.rpow_const_of_ne hq.ne')
  have h : ContDiffAt ℝ ∞ (D v) z := hd.congr_of_eventuallyEq he
  exact h.log (hpos v).ne'

end MMPCheck
end
