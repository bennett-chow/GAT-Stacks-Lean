/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import MeasureToModel
import PresentedInputs

/-! # Keep positivity available on every incident chart

A frame square is constrained only on its own patch. Normalize unused
values to be positive, leaving every frame germ, norm and measure intact.
This makes positivity independent of the choice of centered cover.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open MeasureTheory DifferentialGeometry.Integral.Measure
attribute [local instance] MvPolynomial.gradedAlgebra
universe v

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [CompactSpace X]
    [Algebra ℂ Y.functionField] {s : X ⟶ Sℂ} [IsProper s] [TopologicalSpace (OverPoint s)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type v} [TopologicalSpace U] [ChartedSpace F U] [IsManifold 𝓘(ℂ, F) ∞ U]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
variable [T2Space U] [SigmaCompactSpace U] [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace U := borel U
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : BorelSpace V := ⟨rfl⟩

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)

set_option maxHeartbeats 1400000 in
-- The scalar action and the norm are indexed by the supplied structure map.
/-- The change of frame can retain everywhere positive representatives
of the frame squares without changing a single value on its frame patch. -/
theorem positive_model
    {n : ℕ} (i : X ⟶ Proj (grading n)) (e : Y.functionField ≃+* X.functionField)
    (Q : Module.Basis Iₙ Y.functionField (KaehlerDifferential ℂ Y.functionField))
    (a : U → OverPoint s) (E : Module.Basis Iₙ ℂ F) (μ : Measure U) {κ : Type*}
    (h : SmoothRiemannianMetric II U) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    letI : Algebra ℂ X.functionField := modelScalars s
    (∀ z : ℂ, e (algebraMap ℂ Y.functionField z) = algebraMap ℂ X.functionField z) →
    ∀ A : PresentedVolume i a E μ κ (fun _ => rfl),
    ∃ (R : U → ℝ) (M : AdaptedModel e Q a E h R),
      Continuous R ∧ μ = adaptedVolume h R ∧ (∀ x q, 0 < M.S x q) ∧
      ∀ x : X, Order.coheight x = 1 →
        frameOrder e Q x = Scheme.ord (A.B.det M.B) x + A.D x := by
  let : Algebra ℂ X.functionField := modelScalars s
  intro he A
  obtain ⟨ht, hp⟩ := weights_of_norms hn (fun y => (A.ℓ : ℤ) * A.D y)
    Subtype.val A.U A.d A.nz A.ord A.H A.norm A.squares
  let H := fun (j : κ) q => if 0 < A.H j q then A.H j q else 1
  have same (j : κ) (x : OverPoint s) (hx : x.val pt ∈ A.U j) :
      H j x.val = A.H j x.val := ite_eq_left (hp j x hx)
  have sq : FrameSquares (fun y => (A.ℓ : ℤ) * A.D y) Subtype.val A.U A.d H A.norm :=
    fun j x hx => (A.squares j x hx).trans (same j x hx).symm
  have con (j : κ) (x : OverPoint s) (hx : x.val pt ∈ A.U j) :
      ContinuousAt (fun y : OverPoint s => H j y.val) x := by
    refine (A.cont j x hx).congr ?_
    filter_upwards [(A.cont j x hx).eventually (Ioi_mem_nhds (hp j x hx))] with y hy
    exact (ite_eq_left hy).symm
  have vol : HermitianVolume (fun v => (a v).val) A.B E A.ℓ A.U A.d H A.C μ := by
    apply A.volume.transfer A.compat.1.1.1 (fun v => A.cover _)
    intro j k w x hj hk
    obtain ⟨b, hb, hd, hv⟩ := ht j k (a w) hj hk
    exact ⟨b, hb, hd, (same k (a w) hk).trans hv⟩
  obtain ⟨R, M, cr, m, _, _, eq, _, shift⟩ := measure_to_model s e Q A.B A.D A.ℓ A.U A.d
    A.cover H A.norm a E A.C μ h i hn he A.canonical A.pos A.nz A.ord sq con
    A.labels A.reg A.dim A.compat A.jets A.scale vol
  refine ⟨R, M, cr, m, ?_, shift⟩
  intro x q
  rw [eq]
  dsimp only [Function.comp_apply, H]
  split
  · assumption
  · exact zero_lt_one

end MMPCheck.Projective
end
