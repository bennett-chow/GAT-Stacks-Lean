/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted restriction to positive subintervals of the supplied restart.
-/
import AffineSolution
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Restricting the prescribed positive-time scalar data

Translate elapsed time by a strictly positive amount. The fixed density
and every proper metric are the original ones.
-/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    [T2Space U] [SigmaCompactSpace U]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := U)
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- Only the positive-time clauses, with no condition at the left endpoint. -/
def PositiveSolution (T : ℝ) (A χ : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      A + s • χ + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
    (fun y => ENNReal.ofReal (Real.exp (deriv (fun a => φ a y) s / 2))))

/-- Translate the interval. In particular, the time derivative in the
scalar density is taken at the translated time, without any rescaling. -/
theorem positive_translate {A χ : DifferentialForm II U 2} {L a T : ℝ}
    {μ : Measure U} {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    (h : PositiveSolution L A χ μ φ g) (ha : 0 < a) (he : a + T ≤ L) :
    PositiveSolution T (A + a • χ) χ μ (fun s => φ (a + s)) (fun s => g (a + s)) := by
  obtain ⟨hφ, hb, hg, hμ⟩ := h
  have htime (s : ℝ) (hs : s ∈ Ioo 0 T) : a + s ∈ Ioo 0 L :=
    ⟨add_pos ha hs.1, (add_lt_add_right hs.2 a).trans_le he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf : ContMDiff (𝓘(ℝ, ℝ).prod II) (𝓘(ℝ, ℝ).prod II) ∞
        (fun p : ℝ × U => (a + p.1, p.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    exact hφ.comp hf.contMDiffOn (fun _ hx => ⟨htime _ hx.1, mem_univ _⟩)
  · intro l r hl hlr hr
    obtain ⟨K, hK⟩ := hb (a + l) (a + r) (add_pos ha hl)
      (add_le_add_right hlr a) ((add_lt_add_right hr a).trans_le he)
    exact ⟨K, fun _ hs => hK _ ⟨add_le_add_right hs.1 a, add_le_add_right hs.2 a⟩⟩
  · intro s hs
    obtain ⟨hh, hω⟩ := hg _ (htime s hs)
    rw [add_smul, ← add_assoc] at hω
    exact ⟨hh, hω⟩
  intro s hs
  refine (hμ _ (htime s hs)).trans ?_
  congr 1
  funext x
  rw [deriv_comp_const_add (fun t => φ t x) a s]

end MMPCheck
end
