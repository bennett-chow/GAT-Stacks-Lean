/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import TensorInputs

/-! # A single stalk multiplier for the rational and analytic determinants -/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open MeasureTheory TensorProduct
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.LocalFrame
open MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

open private centered_generators from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltcoordinates

variable {r : V → (Sℂ ⟶ X)} {v : V}

/-- Forget only the rank condition. -/
def fromChart {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    (c : KltChart (F := F) r E v) : SectionTuple r F v :=
  ⟨c.patch, c.mem, c.sections, c.ψ, c.germ⟩

set_option maxHeartbeats 900000 in
-- Compare the two determinant maps in the same field and stalk.
/-- At the original label, every evaluated tuple is a multiple of one
nonsingular tuple, with the very same multiplier in the stalk and on
the analytic fiber. A tuple of deficient rank is allowed. -/
theorem tuple_factor (s : X ⟶ Sℂ) [IsProper s]
    (hr : r v ≫ s = 𝟙 _) (hreg : IsRegularLocalRing (X.presheaf.stalk (r v pt)))
    (hd : nativeDiscPointHeight s (Module.finrank ℂ F))
    (hj : nativeDiscPointStalkJets s F r) {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F}
    (c : KltChart (F := F) r E v) :
    letI : Algebra ℂ X.functionField := modelScalars s
    ∀ Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField),
    ∀ b : SectionTuple r F v, ∃ a : X.presheaf.stalk (r v pt),
      b.coeff Q = algebraMap _ X.functionField a * (fromChart c).coeff Q ∧
      b.jac E = nativeDiscPointEvaluation (r v) a * (fromChart c).jac E := by
  let : Algebra ℂ X.functionField := modelScalars s
  intro Q
  let x := r v pt
  let A := X.presheaf.stalk x
  let ι := algebraMap A X.functionField
  let ε := nativeDiscPointEvaluation (r v)
  obtain ⟨U, hU, p, hmax⟩ := centered_generators s hd (r v) hr hreg
  let t : Iₙ → A := fun i => X.presheaf.germ U x hU (p i)
  let D₀ := Q.det fun i => KaehlerDifferential.D ℂ X.functionField (ι (t i))
  obtain ⟨D, hadd, hmul, hconst, _, htuple⟩ := hj v
  let f : Iₙ → A → ℂ := fun j a => D a (E j)
  let J₀ := (Matrix.of fun i j => f j (t i)).det
  have factor (b : SectionTuple r F v) :
      ∃ a : A, b.coeff Q = ι a * D₀ ∧ b.jac E = ε a * J₀ ∧ (b.jac E ≠ 0 → IsUnit a) := by
    let u : Iₙ → A := fun i => X.presheaf.germ b.patch x b.mem (b.sections i)
    obtain ⟨a, ha, ht⟩ := native_disc_marking_pointjacratio s ⟨r v, hr⟩
      (Module.finrank ℂ F) Q t hmax u
    have plus (j : Iₙ) (a b : A) : f j (a + b) = f j a + f j b :=
      DFunLike.congr_fun (hadd a b) (E j)
    have prod (j : Iₙ) (a b : A) : f j (a * b) = ε a * f j b + ε b * f j a :=
      DFunLike.congr_fun (hmul a b) (E j)
    have hh := ht f plus prod (fun j z => DFunLike.congr_fun (hconst z) (E j))
    have jac : b.jac E = (Matrix.of fun i j => f j (u i)).det :=
      htuple _ b.patch b.mem b.sections b.ψ b.germ E
    exact ⟨a, ha, jac.trans hh.1, fun hb => (hh.2 (fun h => hb (jac.trans h))).1⟩
  obtain ⟨a, ha, ja, hu⟩ := factor (fromChart c)
  obtain ⟨k, hk⟩ := (hu c.nonsingular).exists_right_inv
  intro b
  obtain ⟨z, hz, jz, _⟩ := factor b
  refine ⟨z * k, ?_, ?_⟩
  · change b.coeff Q = ι (z * k) * _
    rw [hz, ha, map_mul, mul_assoc, ← mul_assoc (ι k), ← map_mul, mul_comm k a, hk,
      map_one, one_mul]
  · change b.jac E = ε (z * k) * _
    rw [jz, ja, map_mul, mul_assoc, ← mul_assoc (ε k), ← map_mul, mul_comm k a, hk,
      map_one, one_mul]

end MMPCheck.LocalFrame
end
