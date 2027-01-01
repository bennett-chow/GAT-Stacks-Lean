/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialModelCharts
import SpatialAtlasPole
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforms

/-! # Strict comparison on the prescribed resolution open -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}

open DifferentialGeometry.DifferentialForm (pullback)
local notation "Met" => SmoothRiemannianMetric I G
local notation "Op" => TopologicalSpace.Opens G

/-- Use the ambient germs of the base and the original parameters
of the model. The restricted form obtained in coordinates agrees
with the prescribed form on the entire chosen open. -/
theorem spatial_projective_pole [IsIntegral M] [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) [IsClosedImmersion j]
    (i : X ⟶ Proj (gradeℂ b₁)) [IsClosedImmersion i] (m : G → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (Ω : Op) (h : Met) (D : Form E G 2) : SpatialProjectivePole p b₀ b₁ j i m ε Ω h D := by
  unfold SpatialProjectivePole
  intro c v hv hs hp hh hD a P hg hd V hv' hΩ hn
  let K := fun y t => P y fun l => nativeDiscPatchEval (gradeℂ b₁) (p ≫ i) m ε (v (a y))
    (Away.isLocalizationElem (hv (a y)) (hv l)) t
  have hc (y : G) : c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G ∧ y ∈ (c y).source :=
    ⟨IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y⟩
  obtain ⟨U, hu, hz, glue⟩ :=
    native_disc_marking_pointambient (gradeℂ b₁) (p ≫ i) v hv m ε a P c hs hc hg
  have patch (y : G) : y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y :=
    ⟨(hc y).2, hu y⟩
  obtain ⟨C, hC, _⟩ := native_disc_marking_pointforms c U (fun y => K y ∘ (c y).symm)
    (fun y => (hc y).1) patch (fun y z hz' => (hz y z hz').2.2.2) glue
  let R := fun H : Form E G 2 => pullback (Subtype.val : Ω → G) contMDiff_subtype_val H
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Subtype.val : Ω → G) := contMDiff_subtype_val
  have he : R D = R C := native_disc_marking_pointtargetform Ω Subtype.val hi c U K K D C
    hc (fun y => (hu y).2.2) hd hC (fun _ => rfl)
  obtain ⟨O, k, ho, reg, pos⟩ := spatial_model_charts b₀ j m ε h hs hp
  refine spatial_atlas_pole p b₀ b₁ j i m ε Ω h D hs.1 hh hD V hv' hΩ hn
    (fun y => U y ∩ O y) a k P
    (fun y => ⟨(hu y).1.inter (ho y).1, fun _ hz' => (hu y).2.1 hz'.1,
      (hu y).2.2, (ho y).2.2⟩)
    (fun y z t => (native_disc_marking_pointpatch (gradeℂ b₁) (p ≫ i) v hv E m ε hs
      (c y) (hc y).1 z ((hu y).2.1 t.1) (a y) (hz y z t.1).1).1)
    (fun y z t => reg y z t.2)
    (fun y z t => (hz y z t.1).2.1.of_le (by simp))
    (fun y => (hz y _ (hu y).2.2).2.2.1)
    (fun y z t => pos y z t.2) ?_
  intro y z t w u
  dsimp only [R] at he
  rw [he]
  exact hC.2.2 Ω hn y z ⟨t.1.1,t.2⟩ w


end MMPCheck.Projective
end
