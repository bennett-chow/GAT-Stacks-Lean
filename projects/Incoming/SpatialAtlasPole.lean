/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialRestrictedWeight
import SpatialStrictWeight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading

/-! # One strict pole from a common finite atlas -/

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

/-- Use a single finite choice for the base denominator cost and
the model metric gain. The selected centers can lie off the prescribed
open. All evaluations are at the given regular points. -/
theorem spatial_atlas_pole [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀))
    (i : X ⟶ Proj (gradeℂ b₁)) [IsClosedImmersion i] (m : G → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (Ω : Op) (h : Met) (D : Form E G 2) : SpatialAtlasPole p b₀ b₁ j i m ε Ω h D := by
  unfold SpatialAtlasPole
  intro c v hv w hw hm hh hD V hV hΩ hn U a k P hu hZ hW Z W hp hbase hmodel S R matchD
  have hc (y : G) : c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G :=
    IsManifold.chart_mem_maximalAtlas y
  have ht (y : G) := native_disc_pullback_metric h (c y) (hc y)
  let H := fun y => pullbackMetricCoefficients h (c y).symm
  obtain ⟨b, O, c₀, c₁, _, h₀, h₁, sub, atlas, bound⟩ :=
    native_disc_paired_atlas (gradeℂ b₁) (gradeℂ b₀) v hv w hw (p ≫ i) j m ε
      c U a k P (fun y => P y ∘ Z y) H
      (fun y => ⟨(ht y).2.1.continuousOn.mono (hu y).2.1,
        fun z hz => ((ht y).2.2.1 z ((hu y).2.1 hz)).2⟩)
      (fun y => ⟨mem_chart_source E y, hu y⟩)
      (fun y u x hy hx => ((ht y).2.2.2 (c u) (hc u) x hy hx).1)
      hZ hW (fun y z hz => ⟨hp y z hz, fun _ => rfl⟩) hbase hmodel
  obtain ⟨q, κ', d, _, _, hd, eq, lev, neg, strict⟩ :=
    spatial_strict_weight (gradeℂ b₁) (gradeℂ b₀) v hv w hw
      (native_disc_marking_pointgrading b₁).2.1 (native_disc_marking_pointgrading b₀).2.1
      p i j V hV m ε hm (E := E) c₀ c₁ h₀ h₁
  have eq' (y : G) := (hΩ y).trans (eq y).symm
  refine spatial_restricted_weight Ω h D hh hD hn q (fun y => κ' * Real.log (q y))
    d hd eq' lev (fun x => neg _ ((eq' x).mp x.property)) ?_
  intro x
  let y := b x.val
  let z := c y x.val
  have hx : x.val ∈ (c y).source := (atlas x.val).1
  have ho : z ∈ O x.val := (atlas x.val).2.2.2.1
  have hz : z ∈ U y := sub _ ho
  have hxs : x ∈ (S y).source := by
    rw [show (S y).source = Subtype.val ⁻¹' (c y).source from (c y).subtypeRestr_source hn]
    exact hx
  have hzt : z ∈ (S y).target := (c y).map_subtype_source (s := Ω) hn (x := x) hx
  have hq : 0 < q ((c y).symm z) := by
    rw [show (c y).symm z = x.val from (c y).left_inv hx]
    exact (eq' x).mp x.property
  obtain ⟨smooth, gain⟩ := strict (c y).symm z (a y) (k y) (P y ∘ Z y)
    (fun u => H y z u u) hq (hZ y z hz) (hW y z hz)
    (fun u => (bound x.val z ho u).2) (fun u => (bound x.val z ho u).1)
  refine ⟨c y, z, hc y, hzt, (S y).left_inv hxs, smooth, ?_⟩
  intro u
  exact (gain u).trans_eq (congrArg (· + _) (matchD y z ⟨hz, hzt⟩ u))


end MMPCheck.Projective
end
