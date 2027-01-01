/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import PulledChart

/-! # An adapted measure in a chart chosen on the common target -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

variable {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    [Algebra ℂ Y.functionField] [Algebra ℂ X.functionField] [Algebra ℂ Z.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

variable {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    {e : Y.functionField ≃+* X.functionField}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) Y.functionField
      (KaehlerDifferential ℂ Y.functionField)}
    {a : V → OverPoint s} {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    {h : SmoothRiemannianMetric 𝓘(ℝ, F) V}
    {R : V → ℝ}
    (A : AdaptedModel (F := F) (V := V) (Y := Y) (s := s) e Q a E h R)

/-- Use the actual Cartier equation at the center. -/
theorem AdaptedModel.equation (y : X) :
    LocalEquation (fun x => (A.ℓ : ℤ) * frameOrder e Q x) y (A.d y) := by
  rw [← A.frame.order]
  exact A.eqn y

/-- Retain the original squared weight and volume multiplier. -/
def AdaptedModel.patch (x : OverPoint s) (k m : ℕ) (hk : A.ℓ * k = m) :
    CanonicalPatch x (frameOrder e Q) m where
  ℓ := A.ℓ
  k := k
  pos := A.pos
  degree := hk
  d := A.d (x.val pt)
  equation := A.equation _
  C := A.C
  H y := A.S (x.val pt) y.val
  scale := A.scale
  weight := A.weight x
  cont := A.cont x

/-- Pull the tuple and specialize the ratio on the given Cartier chart.
The unit proves nonvanishing of the rational Jacobian without any
evaluation of a possibly singular rational function. -/
theorem AdaptedModel.density (p : X ⟶ Y) (he : respects_stalks p e)
    (g : V → (Sℂ ⟶ Y)) (hg : ∀ i, (a i).val ≫ p = g i)
    (x : OverPoint s) (k m : ℕ) (hk : A.ℓ * k = m)
    (i : V) (hs : Function.Surjective (p.stalkMap ((a i).val pt)))
    (hi : (a i).val pt ∈ A.U (x.val pt)) (c : KltChart g E i) :
    chartMinor Q c ≠ 0 ∧ (A.patch x k m hk).density p e (a i) (chartMinor Q c)
      (chartJac c) (kltCoefficient E h i) (R i) := by
  obtain ⟨d, hd, hj⟩ := pulled_chart p e he Q A.B A.frame (fun i => (a i).val) g hg c
  obtain ⟨⟨b, hb, heq⟩, ht⟩ := (A.ratio i).2.2 d (x.val pt) hi
  have hR := (ht b heq).symm
  change algebraMap _ X.functionField b =
    (chartMinor A.B d)⁻¹ ^ A.ℓ / A.d (x.val pt) at heq
  change R i * kltCoefficient E h i = A.C *
    (‖nativeDiscPointEvaluation (a i).val b * chartJac d ^ A.ℓ‖ ^ 2 /
      A.S (x.val pt) (a i).val) ^ (1 / (A.ℓ : ℝ)) at hR
  rw [hd] at heq
  rw [hj] at hR
  refine ⟨?_, hs, b, hb, heq, hR⟩
  intro hz
  rw [hz, map_zero, inv_zero, zero_pow A.pos.ne', zero_div] at heq
  exact (hb.map (algebraMap _ X.functionField)).ne_zero heq

end MMPCheck.Projective
end
