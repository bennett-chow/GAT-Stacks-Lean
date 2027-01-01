/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the incoming and outgoing point labels.
-/
import OutgoingMorph
import OpenPointUnique
import ProperSection
import SourceEmbedding
import OutgoingFamily

/-! # Marking a proper slice by the original outgoing morphism -/

noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints Set Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace MMPCheck
open Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ, F) ∞ Z]
    [T2Space Z] [ConnectedSpace Z] {P : Type} [MetricSpace P]

local notation "II" => 𝓘(ℝ, F)

/-- The regular labels are lifted using the unique point over the given open.
The completion of the original metric is marked on its entire space. -/
theorem outgoing_open {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (r : X ⟶ Y) (s : Y ⟶ Sℂ) (sX : X ⟶ Sℂ) (hX : r ≫ s = sX)
    {d n : ℕ} (i : X ⟶ Proj (grading d)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase d = sX) (hj : j ≫ projectiveBase n = s)
    (U : Y.Opens) [Nonempty U] [IsIso (r ∣_ U)] :
    letI := ordinaryTopology sX
    letI := ordinaryTopology s
    let rC := complexPointMap sX s r hX
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ U}
    ∀ [CompactSpace (OverPoint sX)] (e : P ≃ₜ OverPoint s)
      (g : ℝ → SmoothRiemannianMetric II Z) (L : ℝ), 0 < L →
    ∀ p : Z → OverPoint sX,
    (∀ x : OverPoint sX, r (x.val (IsLocalRing.closedPoint ℂ)) ∈ U → x ∈ range p) →
    Dense {z | r ((p z).val (IsLocalRing.closedPoint ℂ)) ∈ U} →
    (∀ t ∈ Ioo 0 L, ∃ a T : ℝ, a < t ∧ t < a + T ∧
      nativeDiscPointSource (fun s => g (a + s)) T p id) →
    ∃ (k : S → Z), Continuous k ∧ DenseRange k ∧ (∀ x, rC (p (k x)) = x.val) ∧
      ∃ (B : ℝ → Slice.{0} P) (a : ∀ t, S → (B t).space),
        ∀ t ∈ Ioo 0 L, Represents (g t) p rC e (B t) ∧
          OutgoingLift (g t) p rC e k (B t) (a t) ∧
          Continuous (a t) ∧ DenseRange (a t) ∧
          (∀ x, (B t).map (a t x) = e.symm x.val) ∧
          (∀ x y, dist (a t x) (a t y) = (riemannianEDistOf (g t) (k x) (k y)).toReal) := by
  subst sX
  let := ordinaryTopology (r ≫ s)
  let := ordinaryTopology s
  intro rC S _ e g L hL p hv hd hs
  let : T2Space (OverPoint s) := e.t2Space
  obtain ⟨hr, hsur⟩ := outgoing_morph r s i j hi hj ⟨U, inferInstance, inferInstance⟩
  have hu (z : S) (x y : OverPoint (r ≫ s)) (hx : rC x = z.val) (hy : rC y = z.val) :
      x = y := by
    refine Subtype.ext (open_point_unique r U x.val y.val
      (congrArg Subtype.val (hx.trans hy.symm)) ?_)
    exact show rC x ∈ S by rw [hx]; exact z.property
  have hl := source_embedding hL (outgoing_source_of_shifts g L p hs)
  obtain ⟨k, hk, he, hd'⟩ :=
    proper_section rC (Subtype.val : S → _) p hr hsur continuous_subtype_val hl hu
      (fun z x hx => hv x (show rC x ∈ S by rw [hx]; exact z.property))
  have hdk : DenseRange k := hd' (hd.mono fun z hz => ⟨⟨rC (p z), hz⟩, rfl⟩)
  obtain ⟨B, a, hB, ha, hm, _, hdist, hc, hdense⟩ := outgoing_family g L hL p rC hr hsur e k hs
  refine ⟨k, hk, hdk, he, B, a, fun t ht =>
    ⟨hB t ht, ha t ht, (hc hk).2 t ht, (hdense hdk).2 t ht, ?_, hdist t ht⟩⟩
  exact fun x => (hm t ht x).trans (congrArg e.symm (he x))

end MMPCheck
end
