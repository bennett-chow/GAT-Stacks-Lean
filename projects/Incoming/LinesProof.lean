/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import LinesContract

/-! # The incoming curve argument without a fiber premise -/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open private compact_target_test from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreduction
open private lift_transition from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlift

/-- Use projective evaluations only for continuity. The normal curve theorem already
gives the isomorphism, including its unique point over each target point. -/
theorem native_disc_point_curve_lines : nativeDiscPointCurveLinesContract.{uChart} := by
  intro n t ℬ 𝒞 w v₁ hw h₁ X X' _ _ π j _ i' _ s' hi hj hd hn hπ hn'
  have cn := native_disc_marking_pointgrading n
  have ct := native_disc_marking_pointgrading t
  have := ct.2.2.2.2.1
  have : IsProper s' := by rw [← hi]; infer_instance
  obtain ⟨hp, hp', _, _⟩ := cn.2.2.2.2.2 j π s' hj
  let c := Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n))
  have : IsIso c := cn.2.2.2.1
  have hbase : π ≫ s' ≫ inv c = j ≫ Proj.toSpecZero ℬ := by
    rw [← Category.assoc, ← hj]
    change (j ≫ Proj.toSpecZero ℬ ≫ c) ≫ inv c = _
    simp
  have hopen :=
    ((native_disc_marking_pointbirational π).2.1 (inferInstance : IsSeparated π)).2.mp hπ
  obtain ⟨hiπ, hcurve⟩ := (native_disc_iso_marking_pointkltinitial.{0, 0, 0, 0, _, 0, 0} ℬ).1
    w hw cn.2.1 π s' (inv c) j hbase hopen ⟨hd.le, hn⟩ hn'
  refine ⟨hiπ, ?_⟩
  intro Y N _ _ _ _ _ _ hy hnline m ε q
  have ay (y : Y) : y.val ≫ j ≫ baseℂ n = 𝟙 _ := by rw [hj]; exact y.property
  have ax (x : N) : x.val ≫ i' ≫ baseℂ t = 𝟙 _ := by rw [hi]; exact x.property
  have vy := native_disc_marking_pointreduction.{0}.1 n j (fun y : Y => y.val) ay
    (native_disc_marking_pointlines n j _ ay hy)
  have vx := native_disc_marking_pointreduction.{0}.1 t i' (fun x : N => x.val) ax
    (native_disc_marking_pointlines t i' _ ax hnline)
  have hc : Continuous q := compact_target_test s' t i' q (lift_transition π _ vy) vx
  obtain ⟨e, he, _, H⟩ := hcurve (Equiv.refl Y) (Equiv.refl N) hc
  refine ⟨e, he, ?_⟩
  intro _ F _ _ _ hF
  obtain ⟨cY, hm, hch⟩ :=
    (native_disc_marking_pointcurvecharts n j (π ≫ s') hj hd hn).2.2 hy F hF
  obtain ⟨k, hw', hr⟩ := hch.2
  refine ⟨cY, hm, native_disc_marking_pointcompatible n j F (fun y : Y => y.val) ?_, ?_⟩
  · exact fun p => ⟨k p, hw' p, hr p⟩
  intro aX PX aY PY hx hy VX VY
  have hx' := (native_disc_marking_pointatlas ℬ (𝟙 X) (π ≫ s') j w hw aX PX hx
    (fun x : Y => x.val) (fun x => by
      change (x.val ≫ 𝟙 X) ≫ π ≫ s' = 𝟙 _
      rw [Category.comp_id]
      exact x.property) hch.1).1
  simp only [Category.id_comp] at hx'
  have hy' := (native_disc_marking_pointatlas 𝒞 π s' i' v₁ h₁ aY PY hy
    (fun x : Y => x.val) (fun x => by rw [Category.assoc]; exact x.property) hch.1).1
  obtain ⟨B₀, h₀, hu₀⟩ := native_disc_marking_pointcurveforms n j m ε
    (fun x => aX x.val) (fun x => PX x.val) hch.1 hx'
  obtain ⟨B₁, h₁', hu₁⟩ := native_disc_marking_pointcurveforms t (π ≫ i') m ε
    (fun x => aY (x.val ≫ π)) (fun x => PY (x.val ≫ π)) hch.1 hy'
  refine ⟨B₀, B₁, h₀, h₁', hu₀, hu₁, ?_⟩
  as_aux_lemma =>
    intro H₀ H₁ T t₀ ht χ Φ ρ hs
    obtain ⟨g, φ, hf, hg, hp⟩ := native_disc_marking_pointcurvescalar hF T t₀ ht
      H₀ H₁ B₀ B₁ h₀.1 h₁'.1 Φ ρ hs
    obtain ⟨_, _, _, _, _, _, _, _, _, hsol, _, _, H⟩ :=
      H T t₀ ht g B₀ χ B₀ B₁ φ hF hp k hw' hr h₀.2 𝒞 i' v₁ h₁ ct.2.1 h₁'.2
    refine ⟨g, φ, hf, hg, ?_⟩
    intro D S
    let : MeasurableSpace Y := borel Y
    have : BorelSpace Y := ⟨rfl⟩
    obtain ⟨h, h₀', _, _, _, _, P, hp, _, hc, k, hk, _, _, hlim⟩ := H
    have hprop := (native_disc_iso_marking_pointcompactsharp.{0, 0, uChart, 0}).2
      S T (fun _ h => h) hsol P hp hc
    refine ⟨(native_disc_marking_pointsource.{_, _, 0, 0, 0, _} g T).2 q e he, hsol,
      hprop, ?_⟩
    intro μ
    have hdq : DenseRange q := (funext he : ⇑e = q) ▸ e.surjective.denseRange
    obtain ⟨hall, hgap⟩ :=
      native_disc_marking_pointcurveorder S T (ht.1.trans ht.2) hprop q hdq μ k P hp hk
    refine ⟨h, h₀', P, hp, k, hk, ?_⟩
    intro ν
    refine ⟨hall, fun R hR => (hall R hR).2, ?_⟩
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    obtain ⟨hc, hn, hr, hjoint⟩ :=
      native_disc_marking_pointmarkedcurve g h T (ht.1.trans ht.2) h₀'
    exact ⟨hlim.1, hgap h hlim.1, hlim.2, hc, hn, hr, hjoint q _ hlim.1⟩

end DifferentialGeometry.PDE.RicciFlow
end
