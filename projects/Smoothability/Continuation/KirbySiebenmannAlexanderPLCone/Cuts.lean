import TauCeti.Topology.PL.Cone
import Mathlib.Analysis.Normed.Module.Basic

/-! Finite polyhedral pasting and the affine inequalities for coning a compact-support patch. -/
noncomputable section
open Set TauCeti
namespace Smoothability.AlexanderScale
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Glue finite affine presentations on a finite family of polyhedral cuts of V. -/
theorem affine_on_polyhedral_cuts {ι : Type*} [Finite ι] {V : Set E} {f : E → F}
    (C : ι → Set E) (hC : ∀ i, IsConvexPolyhedron (C i)) (hcov : V ⊆ ⋃ i, C i)
    (h : ∀ i, IsPiecewiseAffineOn f (V ∩ C i)) : IsPiecewiseAffineOn f V := by
  classical
  choose n D A hD hd ha using fun i => isPiecewiseAffineOn_iff.mp (h i)
  refine isPiecewiseAffineOn_of_finite (ι := Σ i, Fin (n i)) (C := fun p => C p.1 ∩ D p.1 p.2)
    (A := fun p => A p.1 p.2) (fun p => (hC p.1).inter (hD p.1 p.2)) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hd i ⟨hx, hi⟩)
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hi, hj⟩
  · rintro ⟨i, j⟩ x ⟨hx, hi, hj⟩
    exact ha i j ⟨⟨hx, hi⟩, hj⟩

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A fiber halfspace in conical coordinates has inequality L(v) − tR ≤ 0. -/
def coneCut (L : E →L[ℝ] ℝ) (R : ℝ) : ((A × E) × ℝ) →L[ℝ] ℝ :=
  L.comp ((ContinuousLinearMap.snd ℝ A E).comp (ContinuousLinearMap.fst ℝ _ _)) -
    R • (ContinuousLinearMap.snd ℝ (A × E) ℝ)

theorem coneCut_apply (L : E →L[ℝ] ℝ) (R : ℝ) (z : (A × E) × ℝ) :
    coneCut L R z = L z.1.2 - R * z.2 := rfl

/-- The whole fiber above the apex is included in this domain. -/
def coneFiberDomain (s : Set A) : Set ((A × E) × ℝ) := {z | (z.1.1, z.2) ∈ s.cone}

/-- At the apex only the base parameter collapses, and the original fiber coordinate survives. -/
def coneFiberEvaluation (f : A × E → E) (z : (A × E) × ℝ) : E :=
  if z.2 = 0 then z.1.2 else (coneMap f z).1

/-- The fiber coordinate projection, regarded as one actual affine piece in conical coordinates. -/
def coneFiberProjection : ((A × E) × ℝ) →ᴬ[ℝ] E :=
  ((ContinuousLinearMap.snd ℝ A E).comp (ContinuousLinearMap.fst ℝ _ _)).toContinuousAffineMap

end Smoothability.AlexanderScale
