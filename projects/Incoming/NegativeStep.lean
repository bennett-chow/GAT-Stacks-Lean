/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import RegularWeight
import StepInputs
import ForwardOpen
import RestrictTerminalData

/-! # From the supplied restart and terminal data to a common finite majorant -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
open DifferentialGeometry.DifferentialForm (pullback)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W V N : Type) [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W]
    [T2Space W] [SigmaCompactSpace W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
private local instance : MeasurableSpace W := borel W
private local instance : BorelSpace W := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

set_option maxHeartbeats 4800000 in
-- The two given resolutions have independent atlases and maps to the outgoing model.
/-- The uniform trace and outgoing volume estimate on the chosen labels.
Use relative ampleness only on the incoming side. The identification of
the two comaps uses exactly the parametrizations of the flow estimates. -/
theorem step_determinant : StepDeterminant E W V N := by
  intro R R' X Y Z _ _ _ _ _ _ _ _ _ _ ρ _ p p' r sR sN sX s _ _
    hp hp' hr a b m n iR iN i j _ _ _ _ hiR hiN hi hj l iZ _ hiZ small ny nz nx O _ _ _ _ _
  let := ordinaryTopology sR
  let := ordinaryTopology sN
  let := ordinaryTopology (ρ ≫ s)
  let : Algebra ℂ Z.functionField := modelScalars (ρ ≫ s)
  let : Algebra ℂ X.functionField := modelScalars sX
  let := ordinaryTopology sX
  let := ordinaryTopology s
  let : MeasurableSpace (OverPoint sN) := borel _
  let : BorelSpace (OverPoint sN) := ⟨rfl⟩
  let : T2Space (OverPoint sN) := ordinary_projective_hausdorff sN iN hiN
  let : CompactSpace (OverPoint sN) := (ordinary_compact_embedding sN b iN hiN).1
  intro q' rC S _ _ _ _ _ _ _ hR hN hS h hh lab k hk hpr mark
    f g hX hY ι κ P Q A₀ B₀ χ ha hb T L hT ht hf hclass μ φ metric sol U hU h₀ G he trace
    B hs hg z ν κ₀ κ₁ M A ample π Bminus hB i₀ hi₀ B₁ res h₁ k₀ m₀ σ a₀ c C hin hν
    D _ d hq b₀ hpos hlt
  obtain ⟨hj', _, _⟩ := precompose_lift d k hk hpr
  let w := i₀ ∘ (Subtype.val : D → N)
  have hw : nativeDiscPointForward E w := forward_open hi₀ D
  have matchLabel (x : D) : (z (w x)).val ≫ ρ = (lab ((k ∘ d) x)).val ≫ r :=
    congrArg Subtype.val ((hq x).trans (mark (d x)).symm)
  have inside (x : D) : ρ ((z (w x)).val (IsLocalRing.closedPoint ℂ)) ∈ O := by
    have hmem := (d x).property
    rw [← hq x] at hmem
    exact hmem
  have hex : Nonempty (SmoothRiemannianMetric II W) := by
    let := InnerProductSpace.rclikeToReal ℂ E
    exact Geometry.nonempty_smoothRiemannianMetric (I := II) (M := W)
  obtain ⟨hW⟩ := hex
  have hvol : ν.comap w = adaptedVolume (h₁.restrictOpen D) (fun x : D => m₀ x) :=
    (open_measure D h₁ m₀ (forward_measurable hi₀) ν hν).symm
  have hdata := hin.restrictOpen D
  have hm := hdata.2.2.2.2.2
  have low := (regular_weight ρ r (ρ ≫ s) sX s rfl hr iZ i j hiZ hi hj
    small ny nz nx O z lab B ν μ M A ample w (k ∘ d) hw hj' matchLabel inside
    hW (metric b₀) (h₁.restrictOpen D)).2 _ hm.1 hm.2.1 hvol
  have cp := (ordinary_projective_morphism (ρ ≫ s) s ρ rfl iZ j hiZ hj).comp M.labels
  exact projective_determinant p p' r sR sN sX s hp hp' hr iR iN i j hiR hiN hi hj O
    hR hN hS h hh lab A.labels k hk hpr mark f g hX hY ha hb hT ht hf hclass
    sol hU h₀ he trace B hs hg π cp Bminus hB i₀ hi₀.1 B₁ res D d (π ∘ i₀)
    (fun _ => rfl) hq (h₁.restrictOpen D) (k₀.restrictOpen D) (fun x : D => m₀ x) _
    hdata low b₀ hpos hlt

end MMPCheck.Projective
end
