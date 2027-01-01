/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import OriginalDiscCoverFormsSources

/-! # The physical exceptional slab from geometric data -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens X) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens X) : BorelSpace Ω := ⟨rfl⟩

/-- The action constant is fixed before selecting the time
interval. The exponential growth constants are proper-slab
constants. Both conclusions use one and the same logarithm. -/
def nativeDiscResolutionSlabContract (h : SmoothRiemannianMetric II X) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (Ω : TopologicalSpace.Opens X) {ι : Type*} [Fintype ι] (r : X → ι → ℝ),
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    (∀ x : Ω, ∀ i, r x i ∈ Ioc (0 : ℝ) 1) →
    (∀ i, ContMDiff II 𝓘(ℝ) ∞ (fun x => r x i)) →
    let H := h.restrictOpen Ω
    let L := fun x : Ω => 1 - Real.log (∏ i, r x i)
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
    ∀ k : ℕ, Module.finrank ℂ E = k + 2 →
    ∀ A Z : Form E Ω 2, IsClosedReal11 A → IsClosedReal11 Z →
    (∀ x v, v ≠ 0 → 0 < A x ![v, J x v]) → IsSemipositive11 Z →
    ∀ U : ℝ, 0 ≤ U →
    (∀ F : C^∞⟮II, Ω; ℝ⟯, (∀ x, F x = L x) →
      ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        nativeDiscAdaptedPatch F H (A + Z) k {y | (y : X) ∈ O}) →
    ∃ (F : C^∞⟮II, Ω; ℝ⟯) (B : ℝ), (∀ x, F x = L x) ∧ (0 ≤ B) ∧
    ∀ {D : RealTimeInterval} (S : SolutionOn (I := II) (M := Ω) D)
      {α : Type*} (d : α → X → ℝ) (a : ι → ℝ) (φ v : ℝ → Ω → ℝ)
      (l W : Ω → ℝ) (I : Set ℝ) (s t₀ T : ℝ),
      IsSolutionOn S → 0 < t₀ → 0 ≤ T → (∀ u ∈ Icc 0 T, s + t₀ + u ∈ D.regular) →
      (∀ i, Continuous (d i)) → (∀ x, ∃ i, 0 < d i x) →
      let b := t₀ + T
      let g := fun t => S.family.metric (s + t)
      (∀ i, nativeDiscProjectionData (E := E) Ω (fun x => TangentSpace II x)
        r a φ v l W I t₀ b (fun x u => H.inner x u u)
          (fun t x u => (g t).inner x u u) (d i)) →
      (∀ t ∈ Icc t₀ b, CanonicalKahlerPotential.IsKahler (g t) ∧
        ∃ θ ∈ Ioo (0 : ℝ) 1, (∀ x, |φ t x| ≤ U) ∧
          ∃ hφ : ContMDiff II 𝓘(ℝ) ∞ (φ t),
            canonicalFundamentalForm (g t) - ((1 - θ) • A + θ • Z) =
              manifoldDdc J (φ t) hφ) →
      exceptionalSlabBounds S (s + t₀) T F ∧
      (∫ u, ∫ x, normGradSqFun (S.family.metric (s + t₀ + u)) F x
        ∂riemannianVolumeMeasure II Ω (S.family.metric (s + t₀ + u)) ∂timeMeasure T) ≤ T * B

/-- The integral estimate has one fixed coefficient across slabs.
Only the pointwise exponential estimate uses the restarted disc data. -/
theorem native_disc_resolution_slab (h : SmoothRiemannianMetric II X) :
    nativeDiscResolutionSlabContract h := by
  intro hh Ω ι _ r ho hr hs H L k hd A Z ha hz hp hZ U hU hloc
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
  obtain ⟨hH, hμ, F, hF, hlow, hk, J₀, V, hc, hv⟩ :=
    native_disc_resolution_cover h hh Ω r ho hr hs k (A + Z) hloc
  obtain ⟨B, hB, hact⟩ :=
    native_disc_cover_action H hH hμ F hk k hd A Z ha hz hp hZ U hU V hc hv
  refine ⟨F, B, hF, hB, ?_⟩
  intro D S α d a φ v l W I s t₀ T hS ht₀ ht hreg hd' hi b g hdata hslice
  have hw (u : ℝ) (hu : u ∈ Icc 0 T) : t₀ + u ∈ Icc t₀ b :=
    ⟨le_add_of_nonneg_right hu.1, add_le_add_right hu.2 t₀⟩
  have hbound := hact S (s + t₀) T hS ht hreg (by
    intro u hu
    obtain ⟨hg, θ, hθ, hb, hφ, he⟩ := hslice (t₀ + u) (hw u hu)
    dsimp only
    rw [add_assoc s t₀ u]
    exact ⟨hg, θ, ⟨φ (t₀ + u), hφ⟩, hθ, hb, he⟩)
  obtain ⟨_, _, _, ⟨C, hc', hg⟩, _⟩ := native_disc_exceptional_growth Ω r a φ v l W I
    t₀ b h g d ht₀ (add_nonneg ht₀.le ht) hr ho hs hd' hi hdata
  refine ⟨⟨hlow, hk, hbound.1, C, hc', ?_⟩, hbound.2⟩
  intro u hu x
  rw [add_assoc s t₀ u, show (⇑F) = L from funext hF]
  exact hg _ (hw u hu) x

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_resolution_slab))

end DifferentialGeometry.PDE.RicciFlow
end
