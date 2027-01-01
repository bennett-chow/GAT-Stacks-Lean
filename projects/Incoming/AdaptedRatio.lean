/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import KltFrameDensity

/-! # A single measurement of the adapted volume at each point

The scalar equation in a prescribed volume does not quantify over metrics
or Cartier charts. Evaluate the volume in one valid frame at each point.
Then identify the ratio from the incoming construction for any reference
metric, and remove that metric from the scalar speed.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

variable {r : V → (Sℂ ⟶ X)}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ}
    {U : X → X.Opens} {d : X → X.functionField}
    {S : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric 𝓘(ℝ, F) V} {R : V → ℝ}

/-- The pointwise volume coefficient relative to the chosen real basis.
Only one chart, Cartier patch and local representative are used at v. -/
def HasAdaptedCoefficient (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField)
    (S : X → (Sℂ ⟶ X) → ℝ) (C : ℝ) (D : V → ℝ) : Prop :=
  ∀ v, ∃ (c : KltChart r E v) (j : X), r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
    let x := r v (IsLocalRing.closedPoint ℂ)
    let A := X.presheaf.stalk x
    let t := fun l => algebraMap A X.functionField
      (X.presheaf.germ c.patch x c.mem (c.sections l))
    let Δ := Q.det fun l => KaehlerDifferential.D ℂ X.functionField (t l)
    let Jd := ((Pi.basisFun ℂ Iₙ).det.compLinearMap
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
    ∃ u : A, algebraMap A X.functionField u = Δ⁻¹ ^ ℓ / d j ∧
      D v = C * (‖nativeDiscPointEvaluation (r v) u * Jd ^ ℓ‖ ^ 2 /
        S j (r v)) ^ (1 / (ℓ : ℝ))

/-- Any reference metric yields exactly the prescribed density. -/
theorem adapted_coefficient {D : V → ℝ} (hd : HasAdaptedCoefficient r Q E ℓ U d S C D)
    (hr : IsKltRatio (F := F) r Q E ℓ U d S C h R) (v : V) :
    D v = R v * kltCoefficient (F := F) E h v := by
  obtain ⟨c, j, hj, u, hu, hD⟩ := hd v
  exact hD.trans (((hr v).2.2 c j hj).2 u hu)

/-- There is at most one ratio for a covering family of Cartier patches. -/
theorem klt_ratio_unique {R' : V → ℝ} (hU : ∀ x, x ∈ U x)
    (hr : IsKltRatio (F := F) r Q E ℓ U d S C h R)
    (hr' : IsKltRatio (F := F) r Q E ℓ U d S C h R') :
    R = R' := by
  funext v
  obtain ⟨c⟩ := (hr v).2.1
  let x := r v (IsLocalRing.closedPoint ℂ)
  obtain ⟨⟨u, _, hu⟩, he⟩ := (hr v).2.2 c x (hU x)
  apply mul_right_cancel₀ (klt_coefficient_pos (F := F) E h v).ne'
  exact (he u hu).symm.trans (((hr' v).2.2 c x (hU x)).2 u hu)

variable [FiniteDimensional ℂ F] [T2Space V] [SigmaCompactSpace V]

/-- Transfer the speed computed with the prescribed adapted coefficient
to exactly the reference ratio in the incoming frame construction. -/
theorem adapted_speed {D : V → ℝ} (hd : HasAdaptedCoefficient r Q E ℓ U d S C D)
    (hr : IsKltRatio (F := F) r Q E ℓ U d S C h R)
    (g : SmoothRiemannianMetric II V)
    (x : V) {φ : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt φ (2 * Real.log (kltCoefficient (F := F) E g x / D x)) t) :
    HasDerivAt φ (2 * Real.log (riemannianVolumeDensity h g x / R x)) t := by
  have hp := (MixedTrace.metricGram_posDef h x (complexRealBasis (E := F) E)).det_pos
  have gp := (MixedTrace.metricGram_posDef g x (complexRealBasis (E := F) E)).det_pos
  have hvd := MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g x (complexRealBasis (E := F) E)
  rw [Real.sqrt_div gp.le] at hvd
  have he : kltCoefficient (F := F) E g x / D x = riemannianVolumeDensity h g x / R x := by
    rw [adapted_coefficient hd hr x, hvd]
    unfold kltCoefficient
    have hh := (Real.sqrt_pos.mpr hp).ne'
    have hf : ((Module.finrank ℂ F).factorial : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hR := (hr x).1.ne'
    field_simp
  rwa [he] at hv

end MMPCheck
end
