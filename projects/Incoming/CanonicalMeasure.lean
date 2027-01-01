/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the prescribed adapted volume.
-/
import CanonicalCoefficient
import ChartDensity
import LocalMeasure

/-! # A characterization of the actual adapted volume

The local law is stated only in terms of regular tuples, the chosen
Cartier frames, ordinary charts and the given measure. It uses neither a
reference metric nor any scalar evolution equation.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

variable {r : V → (Sℂ ⟶ X)}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ}
    {U : X → X.Opens} {d : X → X.functionField}
    {S : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric 𝓘(ℝ, F) V} {R : V → ℝ}

open MeasureTheory
variable [FiniteDimensional ℂ F]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

/-- The chart pushforward has the displayed density near its center. -/
def HasVolumeGerm (μ : Measure V) (E : Module.Basis Iₙ ℂ F) (v : V) (D : F → ℝ) : Prop :=
  let b := chartAt F v
  ∃ s : Set F, IsOpen s ∧ b v ∈ s ∧
    ((μ.restrict b.source).map b).restrict s =
      (((complexRealBasis (E := F) E).addHaar.restrict b.target).withDensity
        (fun z => ENNReal.ofReal (D z))).restrict s

/-- A prescribed volume is adapted if, locally at each point, its chart
density is the one calculated with a regular tuple and the actual
rational coefficient. One patch and one tuple per point suffice. -/
def IsCanonicalVolume (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField)
    (S : X → (Sℂ ⟶ X) → ℝ) (C : ℝ) (μ : Measure V) : Prop :=
  ∀ v : V, ∃ (c : KltChart r E v) (j : X) (f : V → ℂ),
    r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
    RepresentsNear r v (rationalCoefficient c Q ℓ (d j)) f ∧
    HasVolumeGerm μ E v (canonicalDensity c ℓ (S j) C f)

variable [T2Space V] [SigmaCompactSpace V]

/-- The canonical chart law for each admissible representative. -/
theorem volume_germ
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hr : IsKltRatio r Q E ℓ U d S C h R) (hc : Continuous R) (hℓ : 0 < ℓ)
    (hp : ∀ j w, r w (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < S j (r w))
    (v : V) (c : KltChart r E v) (j : X) (hj : r v (IsLocalRing.closedPoint ℂ) ∈ U j)
    {f : V → ℂ} (hf : RepresentsNear r v (rationalCoefficient c Q ℓ (d j)) f) :
    HasVolumeGerm (adaptedVolume h R) E v (canonicalDensity c ℓ (S j) C f) := by
  have he := coefficient_density hs hr hℓ hp v c j hj hf
  obtain ⟨s, hsub, ho, hv⟩ := mem_nhds_iff.mp he.eventually
  refine ⟨s, ho, hv, ?_⟩
  have hmap := map_adapted_density E h hc v
  dsimp only at hmap
  rw [hmap, restrict_withDensity ho.measurableSet, restrict_withDensity ho.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  exact congrArg ENNReal.ofReal (hsub hz)

/-- A reference-free test for equality of Borel measures, before time
and the solution have been chosen. -/
theorem canonical_measure_iff
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hr : IsKltRatio r Q E ℓ U d S C h R) (hc : Continuous R) (hℓ : 0 < ℓ)
    (hU : ∀ x, x ∈ U x)
    (hp : ∀ j w, r w (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < S j (r w))
    (μ : Measure V) : IsCanonicalVolume r Q E ℓ U d S C μ ↔ μ = adaptedVolume h R := by
  constructor
  · intro hμ
    apply measure_of_chart_germs (F := F)
    intro v
    obtain ⟨c, j, f, hj, hf, s, ho, hv, he⟩ := hμ v
    obtain ⟨s', ho', hv', he'⟩ := volume_germ hs hr hc hℓ hp v c j hj hf
    refine ⟨s ∩ s', ho.inter ho', ⟨hv, hv'⟩, ?_⟩
    have h₁ := congrArg (fun ρ : Measure F => ρ.restrict s') he
    have h₂ := congrArg (fun ρ : Measure F => ρ.restrict s) he'
    rw [Measure.restrict_restrict ho'.measurableSet,
      Measure.restrict_restrict ho'.measurableSet, inter_comm] at h₁
    rw [Measure.restrict_restrict ho.measurableSet,
      Measure.restrict_restrict ho.measurableSet] at h₂
    exact h₁.trans h₂.symm
  · rintro rfl v
    let x := r v (IsLocalRing.closedPoint ℂ)
    obtain ⟨c⟩ := (hr v).2.1
    obtain ⟨f, hf⟩ := coefficient_representative hs hr v c x (hU x)
    exact ⟨c, x, f, hU x, hf, volume_germ hs hr hc hℓ hp v c x (hU x) hf⟩

end MMPCheck
end
