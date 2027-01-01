/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointconstants
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Complex atlases from local projective graphs -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Local graph presentations in the given topology and original degree-one ratios. -/
def nativeDiscPointGraphAtlas {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M))
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] : Prop :=
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  ∀ y : Y, ∃ (c : OpenPartialHomeomorph Y F) (b : Fin (n + 1))
      (L : (Fin (n + 1) → ℂ) →L[ℂ] F),
    y ∈ c.source ∧ (∀ x ∈ c.source, j (m x) ∈ Proj.basicOpen (gradeℂ n) (v b) ∧
      c x = L (Z b x)) ∧ ContDiffOn ℂ ∞ (Z b ∘ c.symm) c.target

/-- Construct the analytic manifold, ratio charts and full differential rank. -/
def nativeDiscMarkingPointgraphatlasContract : Prop :=
  ∀ {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    (s : M ⟶ Sℂ), j ≫ baseℂ n = s →
    ∀ {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M))
      (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F],
      (∀ y, q y ≫ s = 𝟙 _) → nativeDiscPointGraphAtlas n j q F →
      let m := fun y => q y (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (q y)
      let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
      let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
      ∃ _ : ChartedSpace F Y, ∃ _ : IsManifold 𝓘(ℂ, F) ∞ Y, ∃ k : Y → Fin (n + 1),
        (∀ y, nativeDiscPointRatioChart n j (q ∘ (chartAt F y).symm) (chartAt F y y) (k y)) ∧
        (∀ y, let c := chartAt F y
          let Z := fun z a => nativeDiscPatchEval (gradeℂ n) j (m ∘ c.symm)
            (fun t => ε (c.symm t)) (v (k y)) (Away.isLocalizationElem (hv (k y)) (hv a)) z
          Function.Injective (fderiv ℂ Z (c y)))

open private section_patch section_germ from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsections

private lemma graph_change {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    [IsClosedImmersion j] (s : M ⟶ Sℂ) (hj : j ≫ baseℂ n = s)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : F → (Sℂ ⟶ M)) (hs : ∀ y, u y ≫ s = 𝟙 _) (x : F) (b b' : Fin (n + 1))
    (hb : nativeDiscPointRatioChart n j u x b)
    (hx : j (u x (IsLocalRing.closedPoint ℂ)) ∈
      Proj.basicOpen (gradeℂ n) (MvPolynomial.X b')) :
    nativeDiscPointRatioChart n j u x b' := by
  let m := fun y => u y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (u y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  have ha := (native_disc_marking_pointgrading n).2.1
  have hr := (native_disc_marking_pointconstants n j s hj u hs x b).2.mp hb
  have hc : chartAt F x ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ F :=
    IsManifold.chart_mem_maximalAtlas x
  obtain ⟨U, hu, hmem, hU⟩ := section_patch (gradeℂ n) j v hv ha m ε x (chartAt F x) b
    hc (mem_chart_source F x) hr
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (u y)
  let V := Proj.basicOpen (gradeℂ n) (v b')
  obtain ⟨hV, hsec⟩ := section_germ (F := F) m ε x U hu hmem hU (j ⁻¹ᵁ V) hx
  refine ⟨hV, contDiffAt_pi.mpr fun a => contMDiffAt_iff_contDiffAt.mp ?_⟩
  apply hsec (j.app V (Proj.awayToSection (gradeℂ n) (v b')
    (Away.isLocalizationElem (hv b') (hv a))))
  filter_upwards with y
  intro hy
  have h : j (m y) ∈ Proj.basicOpen (gradeℂ n) (v b') := hy
  change nativeDiscPatchEval (gradeℂ n) j m ε (v b')
    (Away.isLocalizationElem (hv b') (hv a)) y = _
  rw [nativeDiscPatchEval, dite_eq_left h]

private lemma graph_rank {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (Z : F → G) (L : G →L[ℂ] F) (x : F)
    (hd : ContDiffAt ℂ ∞ Z x) (he : L ∘ Z =ᶠ[𝓝 x] id) :
    Function.Injective (fderiv ℂ Z x) := by
  have h := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x L.differentiableAt (hd.differentiableAt (by simp)), L.fderiv,
    fderiv_id] at h
  intro a b hab
  have hh := congrArg L hab
  change (L.comp (fderiv ℂ Z x)) a = (L.comp (fderiv ℂ Z x)) b at hh
  rw [h] at hh
  exact hh

/-- On overlaps use stalk evaluation to change denominators before projecting.
Projecting each inverse graph back to its parameter proves injectivity. -/
theorem native_disc_marking_pointgraphatlas : nativeDiscMarkingPointgraphatlasContract := by
  classical
  intro M n j _ s hj Y _ q F _ _ hs hg m ε v hv
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  dsimp only [nativeDiscPointGraphAtlas] at hg
  choose c k L hc hm hd using hg
  have hchart (y : Y) (x : F) (hx : x ∈ (c y).target) :
      nativeDiscPointRatioChart n j (q ∘ (c y).symm) x (k y) := by
    refine ⟨?_, (hd y).contDiffAt ((c y).open_target.mem_nhds hx)⟩
    filter_upwards [(c y).open_target.mem_nhds hx] with w hw
    exact (hm y _ ((c y).map_target hw)).1
  let C : ChartedSpace F Y := {
    atlas := Set.range c
    chartAt := c
    mem_chart_source := hc
    chart_mem_atlas := fun a => Set.mem_range_self a }
  have H : IsManifold 𝓘(ℂ, F) ∞ Y := by
    refine isManifold_of_contDiffOn 𝓘(ℂ, F) ∞ Y ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ z hz
    have hz₀ : z ∈ (c a).target := hz.1.1
    have hz₁ : (c a).symm z ∈ (c b).source := hz.1.2
    have hZ : ContDiffAt ℂ ∞ (Z (k b) ∘ (c a).symm) z :=
      (graph_change n j s hj (q ∘ (c a).symm) (fun w => hs _) z (k a) (k b)
        (hchart a z hz₀) (hm b _ hz₁).1).2
    apply ContDiffAt.contDiffWithinAt
    apply ((L b).contDiff.contDiffAt.comp z hZ).congr_of_eventuallyEq
    filter_upwards [(c a).continuousAt_symm hz₀ ((c b).open_source.mem_nhds hz₁)] with w hw
    exact (hm b _ hw).2
  refine ⟨C, H, k, fun y => hchart y _ ((c y).map_source (hc y)), ?_⟩
  intro y d f
  have hy := (c y).map_source (hc y)
  apply graph_rank (Z (k y) ∘ (c y).symm) (L y) (c y y) ((hchart y _ hy).2)
  filter_upwards [(c y).open_target.mem_nhds hy] with x hx
  exact (hm y _ ((c y).map_target hx)).2.symm.trans ((c y).right_inv hx)

end DifferentialGeometry.PDE.RicciFlow
end
