/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ReferenceUpperInputs
import HorizontalTensor

/-! # One horizontal tensor estimate for the upper bound and finite centers -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (V S D : Type) [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [ConnectedSpace V]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S]
    [TopologicalSpace D] [ChartedSpace E D] [IsManifold 𝓘(ℂ, E) ∞ D] [T2Space D]

local notation "II" => 𝓘(ℝ, E)

open scoped NNReal

/-- Pull the ambient metric back to the smaller open using precisely
the maps of the comparison. Control distances on the full regular locus
before restricting to any labels. -/
theorem grid_reference : GridReference E V S D := by
  intro F _ _ _ K _ J B _ _ _ k hk hpr dense d g r tr h f hf inj n a C hn ha hC tests
  have hf₁ := hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨L, hL, bound⟩ := horizontal_tensor dense hf₁ hn ha hC tests
  have pos : 0 < (L : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.mpr hL) _
  constructor
  · let w := k ∘ (d : D → S)
    have hw : ContMDiff II II ∞ w :=
      SchwarzPotential.contMDiff_real_of_complex (precompose_lift d k hk hpr).1.1
    have der (x : D) : mfderiv II J (f ∘ w) x =
        (mfderiv II J f (w x)).comp (mfderiv II II w x) :=
      mfderiv_comp x (hf.mdifferentiableAt (by decide)) (hw.mdifferentiableAt (by decide))
    obtain ⟨τ, -⟩ := bound.exists
    have hi (x : D) : Function.Injective (mfderiv II J (f ∘ w) x) := by
      intro u v he
      rw [der] at he
      have hv : mfderiv II II w x u = mfderiv II II w x v := inj (d x) he
      by_contra hne
      have hp := (r τ).pos x (u - v) (sub_ne_zero.mpr hne)
      change mfderiv II II (k ∘ d) x u = mfderiv II II (k ∘ d) x v at hv
      rw [tr τ, map_sub, hv, sub_self, _root_.map_zero] at hp
      exact lt_irrefl _ hp
    refine ⟨h.pullbackOfImmersion (f ∘ w) (hf.comp hw) hi, _, inv_pos.mpr pos, ?_⟩
    filter_upwards [bound] with t ht
    intro x v
    rw [inv_mul_le_iff₀ pos, SmoothRiemannianMetric.pullbackOfImmersion_inner, der, tr t]
    exact ht (w x) (mfderiv II II w x v)
  · refine ⟨L, NNReal.coe_pos.mpr hL, ?_⟩
    filter_upwards [bound] with t ht
    intro x y
    have le := riemannianEDistOf_map_le_of_quad_bound (g t) h f L hL hf₁ ht x y
    have ne := ENNReal.mul_ne_top (a := (L : ENNReal)) ENNReal.coe_ne_top
      (riemannianEDistOf_ne_top (g t) x y)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using ENNReal.toReal_mono ne le

end MMPCheck.Projective
end
