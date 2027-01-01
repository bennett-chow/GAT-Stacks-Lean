/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermFaithful
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # A countable cover by inverse projection charts -/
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

/-- A countable family of possibly partial projection formulas. Each point
has a chart agreeing on its source with one of the formulas. -/
def nativeDiscPointProjections (β : Type*) (F : Type*) (V : Type*)
    [TopologicalSpace F] [TopologicalSpace V] : Prop :=
  ∃ f : β × ℕ → V → F, ∀ x : V,
    ∃ (k : β × ℕ) (c : OpenPartialHomeomorph V F), x ∈ c.source ∧ Set.EqOn c (f k) c.source

/-- A separable Hausdorff carrier with the centered projective rank test has
a countable compact covering. No properness of its inclusion is required. -/
def nativeDiscMarkingPointsigmaContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (i : X ⟶ Proj 𝒜) {β : Type*} [Finite β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [T2Space V]
    [TopologicalSpace.SeparableSpace V] (z : V → X) (ε : ∀ y, X.presheaf.stalk (z y) →+* ℂ),
    nativeDiscPointImmersion 𝒜 i v hv F z ε →
      nativeDiscPointProjections β F V ∧ SigmaCompactSpace V ∧
        SecondCountableTopology V

open Metric

variable {V : Type*} [TopologicalSpace V] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F]

omit [NormedSpace ℂ F] in
private lemma sigma_unique [T2Space V] (f : V → F) (U : Set F) (hu : IsPreconnected U)
    (c d : OpenPartialHomeomorph V F) (hc : Set.EqOn c f c.source)
    (hd : Set.EqOn d f d.source) (h₁ : U ⊆ c.target) (h₂ : U ⊆ d.target)
    (p : V) (hp : p ∈ c.source) (hp' : p ∈ d.source) (hx : f p ∈ U) :
    Set.EqOn c.symm d.symm U := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hu
  let g := fun z : U => c.symm z.val
  let h := fun z : U => d.symm z.val
  have hg : Continuous g :=
    continuousOn_iff_continuous_domRestrict.mp (c.continuousOn_symm.mono h₁)
  have hh : Continuous h :=
    continuousOn_iff_continuous_domRestrict.mp (d.continuousOn_symm.mono h₂)
  have he (z : U) : f (h z) = z.val :=
    (hd (d.map_target (h₂ z.property))).symm.trans (d.right_inv (h₂ z.property))
  have ho : IsOpen {z | g z = h z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hm : h z ∈ c.source := (show g z = h z from hz) ▸ c.map_target (h₁ z.property)
    filter_upwards [hh.continuousAt.eventually (c.open_source.eventually_mem hm)] with t ht
    change c.symm t.val = h t
    exact (congrArg c.symm ((hc ht).trans (he t)).symm).trans (c.left_inv ht)
  have hcl : IsClopen {z | g z = h z} := ⟨isClosed_eq hg hh, ho⟩
  have hn : {z | g z = h z}.Nonempty := by
    refine ⟨⟨f p, hx⟩, ?_⟩
    change c.symm (f p) = d.symm (f p)
    exact ((congrArg c.symm (hc hp).symm).trans (c.left_inv hp)).trans
      ((congrArg d.symm (hd hp').symm).trans (d.left_inv hp')).symm
  intro z hz
  exact show (⟨z, hz⟩ : U) ∈ {z | g z = h z} by rw [hcl.eq_univ hn]; trivial

private lemma sigma_cover [T2Space V] [TopologicalSpace.SeparableSpace V]
    [FiniteDimensional ℂ F] {β : Type*} [Finite β] (h : nativeDiscPointProjections β F V) :
    SigmaCompactSpace V := by
  classical
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  rcases isEmpty_or_nonempty V with hv | hv
  · exact ⟨isCompact_univ.isSigmaCompact⟩
  obtain ⟨f, hf⟩ := h
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq V
  let I := (β × ℕ) × ℕ × ℕ
  let R := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let U := fun i : I => closedBall (f i.1 (s i.2.1)) (R i.2.2)
  let good (i : I) (c : OpenPartialHomeomorph V F) :=
    s i.2.1 ∈ c.source ∧ Set.EqOn c (f i.1) c.source ∧ U i ⊆ c.target
  let D := {i : I // ∃ c, good i c}
  let e := fun i : D => i.property.choose
  have he (i : D) : good i.val (e i) := i.property.choose_spec
  let K := fun i : D => (e i).symm '' U i.val
  have hk (i : D) : IsCompact (K i) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((e i).continuousOn_symm.mono (he i).2.2)
  have hall : (⋃ i, K i) = univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro p
    obtain ⟨k, c, hp, hc⟩ := hf p
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hp))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
    have hr : 0 < R n := by unfold R; positivity
    have hsmall : R n < δ / 2 := hn
    obtain ⟨m, hm, hm'⟩ := hs.exists_mem_open
      (c.isOpen_inter_preimage (isOpen_ball (x := c p) (ε := R n)))
      ⟨p, hp, mem_ball_self hr⟩
    have hdist : dist (f k (s m)) (c p) < R n := by
      rw [← hc hm]
      exact hm'
    let i : I := (k, m, n)
    have hi : good i c := by
      refine ⟨hm, hc, ?_⟩
      intro z hz
      have hle : dist z (f k (s m)) ≤ R n := hz
      apply hb
      rw [mem_ball]
      linarith [dist_triangle z (f k (s m)) (c p)]
    let j : D := ⟨i, c, hi⟩
    refine ⟨j, c p, ?_, ?_⟩
    · exact mem_closedBall.mpr ((dist_comm _ _).trans_le hdist.le)
    have hj := he j
    have hu : IsPreconnected (U i) := (convex_closedBall _ _).isPreconnected
    have hcp : c p ∈ U i := mem_closedBall.mpr ((dist_comm _ _).trans_le hdist.le)
    exact (sigma_unique (f k) (U i) hu (e j) c hj.2.1 hc hj.2.2 hi.2.2
      (s m) hj.1 hm (mem_closedBall_self hr.le) hcp).trans (c.left_inv hp)
  exact isSigmaCompact_univ_iff.mp (hall ▸ isSigmaCompact_iUnion_of_isCompact K hk)

private lemma sigma_project [FiniteDimensional ℂ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (L : ℕ → G →L[ℂ] F) (hd : DenseRange L) (u : F → G) (x : F)
    (hs : ContDiffAt ℂ ∞ u x) (hi : Function.Injective (fderiv ℂ u x)) :
    ∃ (n : ℕ) (d : OpenPartialHomeomorph F F),
      x ∈ d.source ∧ ⇑d = L n ∘ u := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let D := fderiv ℂ u x
  obtain ⟨a, ha⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let A := a.toContinuousLinearMap
  have hA : A.comp D = ContinuousLinearMap.id ℂ F :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun ha v
  have hc : Continuous fun l : G →L[ℂ] F => l.comp D := by fun_prop
  have ho : IsOpen {l : G →L[ℂ] F | (l.comp D).det ≠ 0} :=
    isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp hc) continuous_const
  have hn : (A.comp D).det ≠ 0 := by
    rw [hA]
    change LinearMap.det (LinearMap.id : F →ₗ[ℂ] F) ≠ 0
    simp
  obtain ⟨n, h⟩ := hd.exists_mem_open ho ⟨A, hn⟩
  have hdet : IsUnit ((L n).comp D).toLinearMap.det := isUnit_iff_ne_zero.mpr h
  let B := (LinearMap.equivOfIsUnitDet hdet).toContinuousLinearEquiv
  have he : (B : F →L[ℂ] F) = (L n).comp D :=
    ContinuousLinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply hdet v
  have hder : HasFDerivAt (L n ∘ u) (B : F →L[ℂ] F) x := by
    rw [he]
    exact (L n).hasFDerivAt.comp x (hs.differentiableAt (by simp)).hasFDerivAt
  have hu : ContDiffAt ℂ ∞ (L n ∘ u) x := (L n).contDiff.contDiffAt.comp x hs
  have htop : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨n, hu.toOpenPartialHomeomorph _ hder htop,
    hu.mem_toOpenPartialHomeomorph_source hder htop, rfl⟩

/-- Choose the projection from a fixed dense sequence. On a common closed
ball, inverses of the same projection meeting at the anchor agree throughout.
A dense set of anchors and a countable choice of radii therefore suffice. -/
theorem native_disc_marking_pointsigma : nativeDiscMarkingPointsigmaContract := by
  intro σ A _ _ _ 𝒜 _ X i β _ v hv E _ _ _ Y _ _ _ _ z ε h
  let := Fintype.ofFinite β
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨L, hL⟩ := TopologicalSpace.exists_dense_seq ((β → ℂ) →L[ℂ] E)
  let Z := fun b y l => nativeDiscPatchEval 𝒜 i z ε (v b)
    (Away.isLocalizationElem (hv b) (hv l)) y
  have hp : nativeDiscPointProjections β E Y := by
    refine ⟨fun k => L k.2 ∘ Z k.1, ?_⟩
    intro y
    let c := chartAt E y
    obtain ⟨b, hb, hr⟩ := h y
    have hs : ContDiffAt ℂ ∞ (Z b ∘ c.symm) (c y) := contDiffAt_pi.mpr hb.2.2
    obtain ⟨n, d, hd, he⟩ := sigma_project L hL _ _ hs hr
    refine ⟨(b, n), c.trans d, ⟨mem_chart_source E y, hd⟩, ?_⟩
    intro t ht
    change d (c t) = L n (Z b t)
    rw [he, Function.comp_apply, Function.comp_apply, c.left_inv ht.1]
  have hσ : SigmaCompactSpace Y := sigma_cover hp
  exact ⟨hp, hσ, ChartedSpace.secondCountable_of_sigmaCompact E Y⟩

end DifferentialGeometry.PDE.RicciFlow
end
