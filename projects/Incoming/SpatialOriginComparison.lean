/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialTargetTransfer
import SpatialCoverGram

/-! # A uniform target comparison before the clock starts -/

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


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

open private on_whole class_model from SpatialCoverGram
open private chart_transfer common_margin from SpatialTargetTransfer

omit [T2Space B] [FiniteDimensional ℂ F] in
private theorem comparison_from_model (b : ℕ) (i : M ⟶ Proj (gradeℂ b))
    (pt : G → (Sℂ ⟶ M)) (a : G → Fin (b + 1)) (Q : ∀ y, ({l // l ≠ a y} → ℂ) → ℝ)
    (P : Form E G 2) (k : SmoothRiemannianMetric IF B) (f : G → B) :
    let m := fun y => pt y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (pt y)
    let v : Fin (b + 1) → MvPolynomial (Fin (b + 1)) ℂ := MvPolynomial.X
    let hv : ∀ l, v l ∈ gradeℂ b 1 := MvPolynomial.isHomogeneous_X ℂ
    nativeDiscPointSections E m ε → nativeDiscPointGerms (gradeℂ b) i v hv m ε a Q →
    nativeDiscPointModel (fun y t => Q y (schemeRatios i (a y) (pt t))) P →
    SpatialTargetReturns (F := F) b i pt f → ContMDiff I IF ∞ f →
    ∃ d : ℝ, 0 < d ∧ ∀ x w, d * SchwarzPotential.pullbackValue k f x w ≤ P x ![w,J x w] := by
  intro m ε v hv hs hg model returns hf
  let c := fun y : G => chartAt E y
  let K := fun y t => Q y (schemeRatios i (a y) (pt t))
  have hc (y : G) : c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G ∧ y ∈ (c y).source :=
    ⟨IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y⟩
  obtain ⟨U,hu,hz,glue⟩ := native_disc_marking_pointambient (gradeℂ b) i v hv m ε a Q c hs hc hg
  have patch (y : G) : y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y :=
    ⟨(hc y).2,hu y⟩
  obtain ⟨D,hD,_⟩ := native_disc_marking_pointforms c U (fun y => K y ∘ (c y).symm)
    (fun y => (hc y).1) patch (fun y z hz' => (hz y z hz').2.2.2) glue
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (Subtype.val : (⊤ : TopologicalSpace.Opens G) → G) := contMDiff_subtype_val
  have eq : P = D := on_whole P D (native_disc_marking_pointtargetform ⊤ Subtype.val hi c U K K
    P D hc (fun y => (hu y).2.2) model hD (fun _ => rfl))
  subst D
  apply common_margin
  intro y
  let Z := fun z => schemeRatios i (a y) (pt ((c y).symm z))
  obtain ⟨g,hg',ret⟩ := returns (a y)
  have near := (hu y).1.mem_nhds (hu y).2.2
  have regular : ∀ᶠ z in 𝓝 (c y y), ContDiffAt ℂ 2 Z z ∧ ContDiffAt ℝ 2 (Q y) (Z z) := by
    filter_upwards [near] with z h
    have r := native_disc_marking_pointpatch (gradeℂ b) i v hv E m ε hs (c y) (hc y).1
      z ((hu y).2.1 h) (a y) (hz y z h).1
    have hol : ContDiffAt ℂ ∞ Z z := contDiffAt_pi.mpr fun l => r.1.2.2 l
    exact ⟨hol.of_le (by simp),(hz y z h).2.1.of_le (by simp)⟩
  obtain ⟨d,hd,comp⟩ := spatial_target_chart k g (Q y) Z (c y y) hg'
    regular.self_of_nhds.2 (hz y _ (hu y).2.2).2.2.1 regular
  refine ⟨d,hd,chart_transfer k f hf P y (g ∘ Z) (Q y ∘ Z) d ?_ ?_ comp⟩
  · filter_upwards [near] with z h
    exact ret _ (hz y z h).1
  · filter_upwards [near] with z h
    exact hD.2.1 y z h

omit [T2Space B] [FiniteDimensional ℂ F] in
/-- Use any interior representative of the constant class path at
the origin. The margin is global on the fixed compact space. -/
theorem spatial_origin_comparison.{w} (p : M ⟶ X) (base : X ⟶ Sℂ) (a : ℕ)
    (i : X ⟶ Proj (gradeℂ a)) [IsClosedImmersion i] (pt : G → (Sℂ ⟶ M))
    (Ω : TopologicalSpace.Opens G) (P : Form E G 2)
    (k : SmoothRiemannianMetric IF B) (f : G → B) :
    SpatialOriginComparison.{_,_,_,_,w} p base a i pt Ω P k f := by
  unfold SpatialOriginComparison
  intro m ε hi hr hs path ret hf
  obtain ⟨_,l,Q,hg,model⟩ := class_model p base a i pt Ω P 0 1 (1/2) hi hr hs path
    ⟨by norm_num,by norm_num⟩
  rw [smul_zero,add_zero] at model
  exact comparison_from_model a (p ≫ i) pt l Q P k f hs hg model ret
    (SchwarzPotential.contMDiff_real_of_complex hf)


end MMPCheck.Projective
end
