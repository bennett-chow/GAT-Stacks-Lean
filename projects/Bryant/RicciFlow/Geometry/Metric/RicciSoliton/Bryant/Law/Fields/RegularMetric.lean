/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularProjection
import DifferentialGeometry.Geometry.Metric.FamilyGluing
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # The Riemannian metric on the whole regular locus

The metric on the image of each regular centered ball is transported by its
parametrization. The derivatives of the orbifold changes identify these metrics
on the overlap, so the ordinary smooth metrics glue.
-/

noncomputable section
open Set Filter Manifold Topology DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] [T2Space X] {A : Atlas X} (g : RiemannianMetric A)

/-- The metric seen on an open window of regular points. -/
def windowMetric (p : A.regularOpen) : SmoothRiemannianMetric model (A.regularWindow p) :=
  Diffeomorph.pullbackMetricCross (g.lift p.val) (A.windowDiffeomorph p).symm

/-- The centered regular parametrization pulls the window metric back to the
metric supplied in the uniformizing chart. -/
theorem windowMetric_param (p : A.regularOpen) (z : (A.chart p.val).Domain) (a b : V) :
    (g.windowMetric p).inner (A.paramToWindow p z)
      (mfderiv model model (A.regularParam p) z a) (mfderiv model model (A.regularParam p) z b) =
      (g.lift p.val).inner z a b := by
  let D := A.windowDiffeomorph p
  have heq : Diffeomorph.pullbackMetricCross (g.windowMetric p) D = g.lift p.val :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr rfl
  have hv := congrArg (fun k : SmoothRiemannianMetric model (A.chart p.val).Domain =>
    k.inner z a b) heq
  have hpull := (Diffeomorph.pullbackMetricCross_inner (g.windowMetric p) D z a b).symm.trans hv
  have hdiff : mfderiv model model (A.regularParam p) z = mfderiv model model D z :=
    DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (A.regularWindow p) D z
  rw [hdiff]
  exact hpull

/-- The locally transported metrics agree on every chart overlap. -/
theorem windowMetric_compatible (p q : A.regularOpen) (x : A.regularOpen)
    (hp : x ∈ A.regularWindow p) (hq : x ∈ A.regularWindow q) (v w : V) :
    (g.windowMetric p).inner ⟨x, hp⟩ v w = (g.windowMetric q).inner ⟨x, hq⟩ v w := by
  obtain ⟨z, hz⟩ := (show x ∈ range (A.regularParam p) from hp)
  obtain ⟨y, hy⟩ := (show x ∈ range (A.regularParam q) from hq)
  obtain ⟨T⟩ := A.compatible p.val q.val z y (congrArg Subtype.val (hz.trans hy.symm))
  have heg : A.regularParam p =ᶠ[𝓝 z] A.regularParam q ∘ T.lift := by
    filter_upwards [T.lift.open_source.mem_nhds T.source] with u hu
    exact Subtype.ext (T.over_base u hu).symm
  let D := (A.regularParam_local p z).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨a, ha⟩ := D.surjective v
  obtain ⟨b, hb⟩ := D.surjective w
  change mfderiv model model (A.regularParam p) z a = v at ha
  change mfderiv model model (A.regularParam p) z b = w at hb
  have hd := heg.mfderiv_eq (I := model) (I' := model)
  rw [mfderiv_comp z ((A.regularParam_local q _).mdifferentiableAt (by simp))
    ((T.lift.isLocalDiffeomorphAt _ _ _ T.source).mdifferentiableAt (by simp)), T.at_base] at hd
  have hleft := g.windowMetric_param p z a b
  have hright := g.windowMetric_param q y (mfderiv model model T.lift z a)
    (mfderiv model model T.lift z b)
  have hchange := g.change_inner p.val q.val z y T z T.source a b
  rw [T.at_base] at hchange
  rw [ha, hb] at hleft
  have hc (u : V) := congrArg (fun T : V →L[ℝ] V => T u) hd
  change ∀ u : V, mfderiv model model (A.regularParam p) z u =
    mfderiv model model (A.regularParam q) y (mfderiv model model T.lift z u) at hc
  have harr := (hc a).symm.trans ha
  have hbrr := (hc b).symm.trans hb
  have hpair := congrArg₂ (fun a b : V => (g.windowMetric q).inner (A.paramToWindow q y) a b)
    harr hbrr
  have hright' := hpair.symm.trans hright
  have hp' : A.paramToWindow p z = ⟨x, hp⟩ := Subtype.ext hz
  have hq' : A.paramToWindow q y = ⟨x, hq⟩ := Subtype.ext hy
  rw [hp'] at hleft
  rw [hq'] at hright'
  exact hleft.trans (hchange.trans hright'.symm)

omit [T2Space X] in
private theorem windows_cover (x : A.regularOpen) : x ∈ A.regularWindow x :=
  ⟨(A.chart x.val).origin, Subtype.ext (A.center x.val)⟩

private def regularTopMetric :
    SmoothRiemannianMetric model ↥(⊤ : TopologicalSpace.Opens A.regularOpen) :=
  glueMetricFamilyOn A.regularWindow g.windowMetric ⊤ (fun _ => le_top)
    (fun x => ⟨x.val, windows_cover x.val⟩) g.windowMetric_compatible

private def regularToTop (x : A.regularOpen) : (⊤ : TopologicalSpace.Opens A.regularOpen) :=
  ⟨x, mem_univ _⟩

omit [T2Space X] in
private theorem regularToTop_local :
    IsLocalDiffeomorph model model ∞ (regularToTop (A := A)) := by
  intro x
  let U : TopologicalSpace.Opens A.regularOpen := ⊤
  let D := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph model U ⟨regularToTop x⟩
  have ht : x ∈ D.target := by
    have htarget : D.target = U :=
      DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target ..
    rw [htarget]
    exact mem_univ _
  apply IsLocalDiffeomorphAt.of_eventuallyEq _ (D.symm.isLocalDiffeomorphAt _ _ _ ht)
  exact .of_forall fun z => (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply
    model U _ (show z ∈ U from mem_univ _)).symm

/-- The smooth metric on all regular points. -/
def regularMetric : SmoothRiemannianMetric model A.regularOpen :=
  localPullMetric g.regularTopMetric regularToTop regularToTop_local

/-- In every centered regular parametrization the ordinary metric is exactly
the supplied orbifold lift. -/
theorem regularMetric_param (p : A.regularOpen) (z : (A.chart p.val).Domain) (a b : V) :
    g.regularMetric.inner (A.regularParam p z)
      (mfderiv model model (A.regularParam p) z a) (mfderiv model model (A.regularParam p) z b) =
      (g.lift p.val).inner z a b := by
  let x := A.regularParam p z
  have hid : mfderiv model model (regularToTop (A := A)) x = ContinuousLinearMap.id ℝ V := by
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp]
    exact mfderiv_id
  rw [regularMetric, localPullMetric_inner]
  change g.regularTopMetric.inner (regularToTop x) (mfderiv model model regularToTop x _)
    (mfderiv model model regularToTop x _) = _
  rw [hid]
  have he := glueMetricFamilyOn_inner A.regularWindow g.windowMetric ⊤ (fun _ => le_top)
    (fun y => ⟨y.val, windows_cover y.val⟩) g.windowMetric_compatible p (A.paramToWindow p z)
    (mfderiv model model (A.regularParam p) z a) (mfderiv model model (A.regularParam p) z b)
  exact he.trans (g.windowMetric_param p z a b)

end BryantOrbifold.RiemannianMetric
