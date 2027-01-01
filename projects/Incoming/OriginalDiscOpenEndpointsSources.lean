/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
import OriginalDiscAxisUnitsSources

/-! # Exceptional estimates from ambient endpoints and affine charts -/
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

/-- Derive the exceptional slab bounds with a fixed action
coefficient from ambient endpoint forms and local affine charts. -/
def nativeDiscAffineSlabContract (h : SmoothRiemannianMetric II X) : Prop :=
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
    ∀ C Z₀ : Form E X 2, IsClosedReal11 C → IsClosedReal11 Z₀ →
    IsSemipositive11 C → IsSemipositive11 Z₀ →
    (∀ x : Ω, ∀ v : TangentSpace II (x : X), v ≠ 0 → 0 < C x ![v, J (x : X) v]) →
    (∀ p, nativeDiscAffineChart r (C + Z₀) k p) →
    let A := DifferentialForm.pullback (Subtype.val : Ω → X) contMDiff_subtype_val C
    let Z := DifferentialForm.pullback (Subtype.val : Ω → X) contMDiff_subtype_val Z₀
    ∀ U : ℝ, 0 ≤ U →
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

/-- The chart argument uses the sum upstairs. Restrict exactly
that sum to the regular space for the physical estimate. -/
theorem native_disc_affine_slab (h : SmoothRiemannianMetric II X) :
    nativeDiscAffineSlabContract h := by
  intro hh Ω ι _ r ho hr hs H L k hd C Z₀ hc hz hC hZ hp hdata A Z U hU
  obtain ⟨hsum, ha, hz', hpos, hsem, he⟩ := native_disc_open_endpoints Ω C Z₀ hc hz hC hZ hp
  apply native_disc_resolution_slab h hh Ω r ho hr hs k hd A Z ha hz' hpos hsem U hU
  have ht := native_disc_affine_cover h hh Ω r ho hs (C + Z₀) k hsum hdata
  dsimp only at he
  rw [he] at ht
  exact ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_slab))

end DifferentialGeometry.PDE.RicciFlow
end
