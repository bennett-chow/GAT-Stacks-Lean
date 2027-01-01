/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming scalar equation.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature
import RicciFlow.Analysis.Complex.CanonicalPotentialReferenceVolumeRicci

/-! # Curvature in a holomorphic chart of the regular source -/

noncomputable section

open Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.PDE.RicciFlow FCapacityPotentialRicciFlowProof
open FCapacityReferenceVolumeRicciProof
open scoped ContDiff Manifold Topology
open private remove_log_unit from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurvature

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

/-- D is the adapted density in a fixed holomorphic chart, S the squared frame
norm and σ the coefficient of the section in these coordinates. The constant C
and the nowhere vanishing holomorphic factor drop out in both tangent slots. -/
theorem klt_chart_curvature (x : V) (S : V → ℝ) (D : F → ℝ) (σ : F → ℂ)
    {C : ℝ} (hC : 0 < C) (ℓ : ℕ) :
    let c := chartAt F x
    let z := c x
    ContDiffAt ℝ ∞ (S ∘ c.symm) z → 0 < S x →
    ContDiffAt ℂ ∞ σ z → σ z ≠ 0 →
    (∀ᶠ y in 𝓝 z, D y = C * (‖σ y‖ ^ 2 / S (c.symm y)) ^ (1 / (ℓ : ℝ))) →
    ∀ u w : TangentSpace 𝓘(ℝ, F) x,
      2 * modelDdc (Real.log ∘ D) z u w =
        (-2 / (ℓ : ℝ)) * localDdc (fun v => Real.log (S v)) x u w := by
  intro c z hs hp hσ hn hd u w
  let q := 1 / (ℓ : ℝ)
  let G := fun y => -q * Real.log (S (c.symm y))
  have hp' : 0 < (S ∘ c.symm) z := by
    rw [Function.comp_apply, show c.symm z = x from c.left_inv (mem_chart_source F x)]
    exact hp
  have hg : ContDiffAt ℝ 2 G z :=
    (contDiffAt_const.mul (hs.log hp'.ne')).of_le (by simp)
  have hl : ∀ᶠ y in 𝓝 z,
      (Real.log ∘ D) y = G y + q * Real.log (‖σ y‖ ^ 2) + Real.log C := by
    filter_upwards [hd, hs.continuousAt.eventually (lt_mem_nhds hp'),
      hσ.continuousAt.eventually_ne hn] with y hy hsy hny
    have ha : 0 < ‖σ y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hny) _
    have hb : 0 < S (c.symm y) := hsy
    have hc := div_pos ha hb
    rw [Function.comp_apply, hy, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hc q).ne',
      Real.log_rpow hc, Real.log_div ha.ne' hb.ne']
    unfold G q
    ring
  refine (remove_log_unit (Real.log ∘ D) G σ z q (Real.log C) hg hσ hn hl u w).trans ?_
  have he : localDdc (fun v => -q * Real.log (S v)) x u w = modelDdc G z u w :=
    localDdc_eq_modelDdc _ x u w
  refine (congrArg (fun t : ℝ => 2 * t) he.symm).trans ?_
  rw [localDdc_const_mul]
  unfold q
  ring

end MMPCheck
end
