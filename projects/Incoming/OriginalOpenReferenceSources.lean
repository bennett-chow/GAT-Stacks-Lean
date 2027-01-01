/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeOpenReference
import OriginalSectionContactSources

/-! # Uniform logarithmic cost on the given resolution locus -/
noncomputable section
open DifferentialGeometry.Geometry.Curvature
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open GlobalHermitianSectionCapacity ConvexHermitianCutoffs
open scoped Manifold ContDiff Topology ComplexConjugate
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
local notation "Sections" => HolSection (E := E) (V := V)
local notation "Line" => LineMetric (E := E) (V := V)
open _root_.MeasureTheory DifferentialGeometry.Integral.Measure SchwarzPotential
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "IC" => 𝓘(ℂ, E)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable [T2Space X] [SigmaCompactSpace X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The open identification, base locus and the actual affine potential
formula suffice. Each potential bound may depend on the proper time. -/
def nativeResolutionLogContract (h : Line) (g : SmoothRiemannianMetric II M)
    {D : RealTimeInterval} (S : SolutionOn (I := II) (M := X) D) : Prop :=
  0 < Module.finrank ℂ E → IsHermitian h → CanonicalKahlerPotential.IsKahler g →
  ∀ (a T : ℝ) (W : TopologicalSpace.Opens X) (O : TopologicalSpace.Opens M)
      (e : W ≃ₘ⟮IC, IC⟯ O) (d : ℕ) (σ : Fin d → Sections),
    (O : Set M) = {y | ∃ i, σ i y ≠ 0} →
    (∀ t ∈ Ioo a T, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∀ (A χ : DifferentialForm II M 2), IsReal11 A → IsReal11 χ →
    let j := fun x => (e x : M)
    let hj : ContMDiff IC IC ∞ j := contMDiff_subtype_val.comp e.contMDiff
    (∀ t ∈ Ioo a T, ∃ (B : ℝ) (u : C^∞⟮II, W; ℝ⟯), 0 ≤ B ∧ (∀ x, |u x| ≤ B) ∧
      canonicalFundamentalForm ((S.family.metric t).restrictOpen W) =
        DifferentialForm.pullback j (contMDiff_real_of_complex hj) (A + t • χ) +
          manifoldDdc J u u.contMDiff) →
    nativeUniformOpenLog S a T W

/-- Construct the reference geometry once and cancel each actual
potential against itself in the upper comparison. -/
theorem native_resolution_log (h : Line) (g : SmoothRiemannianMetric II M)
    {D : RealTimeInterval} (S : SolutionOn (I := II) (M := X) D) :
    nativeResolutionLogContract h g S := by
  intro hn hh hg a T W O e d σ hO hk A χ hA hχ j hj hpath
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨hj', q, hem, hr, hq, hp, _, hv, hb⟩ := native_open_reference g O e hg
  obtain ⟨C, hc, hl⟩ := native_section_exhaustion h g j q hh hg.1 hj' hem hp
  obtain ⟨_, L, _, hL, hK, he⟩ := hl d σ (hr.trans hO)
  obtain ⟨H, hH, hu⟩ := hb A χ hA hχ (|a| + |T|) (by positivity)
  refine native_potential_log S a T W q L C H hn hq hv hL hK hc.le he hH hk ?_
  intro t ht α
  obtain ⟨B, u, hB, hb', heq⟩ := hpath t ht
  have hR : |t| ≤ |a| + |T| := by
    have ht₁ := ht.1
    have ht₂ := ht.2
    exact abs_le.mpr ⟨by linarith [neg_le_abs a, abs_nonneg T],
      by linarith [le_abs_self T, abs_nonneg a]⟩
  refine ⟨B, u, hB, hb', ?_⟩
  unfold α
  rw [heq, add_sub_add_right_eq_sub]
  exact hu t hR

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_resolution_log))

end DifferentialGeometry.PDE.RicciFlow
end
