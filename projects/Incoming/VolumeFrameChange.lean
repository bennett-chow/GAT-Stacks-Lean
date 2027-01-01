/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted local comparison of pluricanonical frames.
-/
import CanonicalMeasure

/-! # Changing the Cartier frame in a fixed chart

Evaluate only the transition unit. The local representative of the
rational coefficient and the squared length must be changed together.
-/

noncomputable section
open Manifold ComplexManifold CategoryTheory AlgebraicGeometry Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

variable {r : V → (Sℂ ⟶ X)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {ℓ : ℕ} {d a : X.functionField} {v : V} {c : KltChart r E v}
    {S H : (Sℂ ⟶ X) → ℝ}

/-- The same coordinates and measure normalization work for the new
generator. Each unit is chosen only in the stalk at the running point. -/
theorem volume_frame_change {f : V → ℂ} (hf : RepresentsNear r v (rationalCoefficient c Q ℓ d) f)
    (ht : ∀ᶠ w in 𝓝 v, ∃ b : X.presheaf.stalk (r w (IsLocalRing.closedPoint ℂ)),
      IsUnit b ∧ d = algebraMap _ X.functionField b * a ∧
      H (r w) = ‖nativeDiscPointEvaluation (r w) b‖ ^ 2 * S (r w)) (C : ℝ) :
    ∃ g, RepresentsNear r v (rationalCoefficient c Q ℓ a) g ∧
      canonicalDensity c ℓ S C f =ᶠ[𝓝 (chartAt F v v)] canonicalDensity c ℓ H C g := by
  classical
  let x := fun w => r w (IsLocalRing.closedPoint ℂ)
  let A := fun w => X.presheaf.stalk (x w)
  let b := fun w => if h : ∃ u : A w, IsUnit u ∧ d = algebraMap (A w) X.functionField u * a ∧
      H (r w) = ‖nativeDiscPointEvaluation (r w) u‖ ^ 2 * S (r w)
    then h.choose else 0
  have hb : ∀ᶠ w in 𝓝 v, IsUnit (b w) ∧ d = algebraMap (A w) X.functionField (b w) * a ∧
      H (r w) = ‖nativeDiscPointEvaluation (r w) (b w)‖ ^ 2 * S (r w) := by
    filter_upwards [ht] with w hw
    dsimp only [b]
    rw [dite_eq_left hw]
    exact hw.choose_spec
  let g := fun w => nativeDiscPointEvaluation (r w) (b w) * f w
  refine ⟨g, ?_, ?_⟩
  · filter_upwards [hf, hb] with w hw h
    obtain ⟨u, hu, he⟩ := hw
    refine ⟨b w * u, ?_, ?_⟩
    · have hm : algebraMap (A w) X.functionField (b w) ≠ 0 :=
        (h.1.map (algebraMap (A w) X.functionField)).ne_zero
      rw [map_mul, hu, h.2.1]
      unfold rationalCoefficient
      dsimp only
      rw [div_eq_mul_inv, mul_inv, mul_left_comm, mul_inv_cancel_left₀ hm]
      exact (div_eq_mul_inv _ _).symm
    · exact (congrArg (nativeDiscPointEvaluation (r w) (b w) * ·) he).trans (map_mul _ _ _).symm
  let q := chartAt F v
  have hv := mem_chart_source F v
  have hq : Tendsto q.symm (𝓝 (q v)) (𝓝 v) := by
    simpa only [q.left_inv hv] using (q.continuousAt_symm (q.map_source hv)).tendsto
  filter_upwards [hq.eventually hb] with z hz
  have hn := (hz.1.map (nativeDiscPointEvaluation (r (q.symm z)))).ne_zero
  dsimp only [canonicalDensity, g]
  conv_rhs =>
    rw [hz.2.2, mul_assoc, norm_mul, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))]

end MMPCheck
end
