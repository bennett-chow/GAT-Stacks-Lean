/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the proper outgoing Kähler metrics.
-/
import PositiveTranslate
import ClassEndpoints
import AmbientCoverForm
import RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
import RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
import Mathlib.Tactic.Linarith

/-! # Closed affine backgrounds and the prescribed Kähler metrics

A model of the ambient cover is closed and real of type (1,1). The same
holds for any representative differing by a smooth ambient ddᶜ. Two
positive times determine the slope and the constant term of the affine
background, even when its class at zero has no Kähler representative.
-/

noncomputable section

open Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff
open private closed_add closed_smul ddc_closed from
  RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

namespace MMPCheck
open Projective

attribute [local instance] ComplexManifold.realIsManifold

variable {Y Z E V : Type*} [TopologicalSpace Y] {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]

local notation "II" => 𝓘(ℝ, E)

omit [FiniteDimensional ℂ E] in
private theorem closed_difference {A B : Form E V 2} (ha : IsClosedReal11 A)
    (hb : IsClosedReal11 B) : IsClosedReal11 (A - B) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B]
  exact closed_add _ _ ha (closed_smul _ _ hb)

variable (p : Y → Z) (f : Y → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f) (lab : V → Y)

/-- Pass from a cover representative to the given affine form at one time. -/
theorem affine_closed {ι : Type*} {K : KahlerCover (fun y => (f y).rep) ι}
    {A χ B : Form E V 2} {t : ℝ} (hB : ModelsCover K lab B)
    (hclass : let D := ambientDdc (F := E) p f hf (p ∘ lab)
              D.mkQ B = D.mkQ A + t • D.mkQ χ) :
    IsClosedReal11 (A + t • χ) := by
  let D := ambientDdc (F := E) p f hf (p ∘ lab)
  have he : D.mkQ B = D.mkQ (A + t • χ) := by
    rw [map_add, map_smul]
    exact hclass
  obtain ⟨_, a, _, _, ha⟩ := (class_primitive p f hf (p ∘ lab) B (A + t • χ)).mp he
  have hc := closed_difference hB.1 (ddc_closed a)
  rwa [ha, add_sub_cancel_right] at hc

variable {L : ℝ} {ι : Ioo 0 L → Type*}

/-- Subtraction at two distinct proper times proves closedness of the
slope. Subtracting its contribution then gives the constant term. -/
theorem affine_background (hL : 0 < L)
    (K : ∀ c : Ioo 0 L, KahlerCover (fun y => (f y).rep) (ι c))
    (A χ : Form E V 2) (models : ∀ c, ∃! B : Form E V 2, ModelsCover (K c) lab B)
    (classes : let D := ambientDdc (F := E) p f hf (p ∘ lab)
               ∀ c (B : Form E V 2), ModelsCover (K c) lab B →
                 D.mkQ B = D.mkQ A + c.val • D.mkQ χ) :
    IsClosedReal11 A ∧ IsClosedReal11 χ ∧ ∀ t : ℝ, IsClosedReal11 (A + t • χ) := by
  have proper (t : ℝ) (ht : t ∈ Ioo 0 L) : IsClosedReal11 (A + t • χ) := by
    obtain ⟨B, hB, _⟩ := models ⟨t, ht⟩
    exact affine_closed p f hf lab hB (classes ⟨t, ht⟩ B hB)
  have ha := proper (L / 3) ⟨by linarith, by linarith⟩
  have hb := proper (L / 2) ⟨by linarith, by linarith⟩
  have hd := closed_difference hb ha
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hd
  have hn : L / 2 - L / 3 ≠ 0 := by linarith
  have hχ := closed_smul (L / 2 - L / 3)⁻¹ _ hd
  rw [inv_smul_smul₀ hn] at hχ
  have hA := closed_difference ha (closed_smul (L / 3) _ hχ)
  rw [add_sub_cancel_right] at hA
  exact ⟨hA, hχ, fun t => closed_add _ _ hA (closed_smul t _ hχ)⟩

variable [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The Hermitian metric in the supplied positive solution has closed
fundamental form at every proper time, with the original time parameter. -/
theorem affine_kahler
    (K : ∀ c : Ioo 0 L, KahlerCover (fun y => (f y).rep) (ι c))
    (A χ : Form E V 2) (models : ∀ c, ∃! B : Form E V 2, ModelsCover (K c) lab B)
    (classes : let D := ambientDdc (F := E) p f hf (p ∘ lab)
               ∀ c (B : Form E V 2), ModelsCover (K c) lab B →
                 D.mkQ B = D.mkQ A + c.val • D.mkQ χ)
    {μ : Measure V} {φ : ℝ → C^∞⟮II, V; ℝ⟯} {h : ℝ → SmoothRiemannianMetric II V}
    (solution : PositiveSolution L A χ μ φ h) :
    ∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (h t) := by
  intro t ht
  obtain ⟨herm, eq⟩ := solution.2.2.1 t ht
  obtain ⟨B, hB, _⟩ := models ⟨t, ht⟩
  have back : IsClosedReal11 (A + t • χ) :=
    affine_closed p f hf lab hB (classes ⟨t, ht⟩ B hB)
  refine ⟨herm, ?_⟩
  rw [eq]
  exact (closed_add _ _ back (ddc_closed (φ t))).1

end MMPCheck
end
