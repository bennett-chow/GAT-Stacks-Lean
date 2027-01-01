/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularProjectGerm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Isotropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.IntrinsicParallelPuncture

/-! # Parallel regular-locus directions on an orbifold sheet -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint BryantLaw
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
local notation "IE" => model
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold IE ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace V N] [IsManifold IE ∞ N] [T2Space N]
local notation "SV" => Cₛ^∞⟮IE; V, (TangentSpace IE : M → Type _)⟯
local notation "TV" => Cₛ^∞⟮IE; V, (TangentSpace IE : N → Type _)⟯

/-- The pullback of a parallel direction under a smooth local isometry is
parallel at each preimage of a point where the direction is parallel. -/
theorem parallel_pullTangent_of_local_isometry (g : SmoothRiemannianMetric IE M)
    (h : SmoothRiemannianMetric IE N) (F : M → N) (hF : IsLocalDiffeomorph IE IE ∞ F)
    (hm : ∀ y (a b : TangentSpace IE y), g.inner y a b =
      h.inner (F y) (mfderiv IE IE F y a) (mfderiv IE IE F y b))
    (W : TV) (x : M) (hp : LeviCivita h W (F x) = 0) :
    LeviCivita g (pullTangent F hF W) x = 0 := by
  let U := pullTangent F hF W
  let A := metricDualOneForm g U
  let B := metricDualOneForm h W
  have hab (y : M) (vs : Fin 1 → TangentSpace IE y) :
      A y vs = B (F y) (fun i => mfderiv IE IE F y (vs i)) := by
    have he : vs = fun _ => vs 0 := funext fun i => congrArg vs (Subsingleton.elim i 0)
    rw [he]
    change metricDualOneForm g U y (fun _ => _) = metricDualOneForm h W (F y) (fun _ => _)
    rw [metricDualOneForm_apply, metricDualOneForm_apply, hm, mfderiv_pullTangent]
  ext1 v
  apply (metricFlatEquiv g x).injective
  ext z
  rw [metricFlatEquiv_apply, metricFlatEquiv_apply]
  have hh := local_isometry_iterCov g h F hF hm A B hab 1 x (vec2 (I := IE) v z)
  let D := mfderiv IE IE F x
  have he : (fun i => D (vec2 (I := IE) v z i)) = vec2 (I := IE) (D v) (D z) := by
    funext i
    fin_cases i <;> rfl
  change metricNabla0S g A x (vec2 (I := IE) v z) =
    metricNabla0S h B (F x) (fun i => D (vec2 (I := IE) v z i)) at hh
  rw [he] at hh
  change g.inner x ((LeviCivita g) U x v) z = g.inner x 0 z
  rw [← metricNabla_metricDualOneForm, hh, metricNabla_metricDualOneForm, hp]
  simp

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
local notation "RV" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯

/-- The raw pullback on the punctured uniformizer respects its deck action;
this uses its definition on the regular sheet alone. -/
theorem Atlas.rawChartField_move (p : X) (W : RV) (γ : (A.chart p).group)
    (x : (A.chart p).Domain) (hx : x.val ≠ 0) :
    A.rawChartField p W ((A.chart p).move γ.val x) = γ.val (A.rawChartField p W x) := by
  let c := A.chart p
  have h := A.rawChartField_change p p c.origin c.origin (c.moveChange γ) x
    (mem_univ _) (A.regular_off_center p x hx) W
  change mfderiv model model (c.move γ.val) x (A.rawChartField p W x) =
    A.rawChartField p W (c.move γ.val x) at h
  exact h.symm.trans (c.mfderiv_move_apply γ.val x _)

/-- At a regular lift the raw chart pullback is smooth and parallel for
the actual smooth Levi-Civita connection of the ambient uniformizer. -/
theorem RiemannianMetric.rawChartField_parallel [T2Space X] (g : RiemannianMetric A)
    (W : RV) (hp : ∀ y, LeviCivita g.regularMetric W y = 0)
    (p : X) (z : A.regularSheet p) :
    ContMDiffAt model (ModelWithCorners.prod model model) ∞ (T% (A.rawChartField p W)) z.val ∧
      LeviCivita (g.lift p) (A.rawChartField p W) z.val = 0 := by
  let R := A.regularSheet p
  let m := (g.lift p).restrictOpen R
  let P := pullTangent (A.sheetMap p) (A.sheetMap_local p) W
  let i : R → (A.chart p).Domain := Subtype.val
  let hi := isLocalDiffeomorph_subtype_val (I := model) R
  obtain ⟨S,hS⟩ := exists_tangent_image_representative i hi P (A.rawChartField p W) (fun y =>
    (A.rawChartField_sheet p W y).trans (mfderiv_subtype_val_apply R y (P y)).symm) z
  have hs : ContMDiffAt model (ModelWithCorners.prod model model) ∞ (T% (A.rawChartField p W))
      z.val := S.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (hS.mono fun y hy => congrArg (TotalSpace.mk y) hy)
  refine ⟨hs,?_⟩
  have hz : LeviCivita m P z = 0 := parallel_pullTangent_of_local_isometry m g.regularMetric
    (A.sheetMap p) (A.sheetMap_local p) (g.regularMetric_sheet p) W z (hp _)
  let T := restrictOpenTangentSection R S
  have ht : ∀ᶠ y in 𝓝 z, T y = P y := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hS] with y hy
    exact (restrictOpenTangentSection_apply R S y).trans
      (hy.symm.trans (A.rawChartField_sheet p W y))
  have h1 := (LeviCivita m).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (T.contMDiff.mdifferentiableAt (by simp)) (P.contMDiff.mdifferentiableAt (by simp)) univ_mem ht
  have h2 := (LeviCivita (g.lift p)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hs.mdifferentiableAt (by simp)) (S.contMDiff.mdifferentiableAt (by simp)) univ_mem hS
  rw [h2]
  ext1 v
  have hr : LeviCivita m T z v = LeviCivita (g.lift p) S z.val v :=
    metricCov_restrictOpen_globalSection (g.lift p) R S z v
  exact hr.symm.trans (DFunLike.congr_fun (h1.trans hz) v)

/-- A global nonvanishing parallel direction on the regular manifold of a
four-orbifold with isolated quotient singularities removes every singular point.
No extension of the field to the missing points is an assumption. -/
theorem RiemannianMetric.regular_of_nonvanishing_parallel [T2Space X] (g : RiemannianMetric A)
    (W : RV) (hp : ∀ y, LeviCivita g.regularMetric W y = 0)
    (hn : ∀ y, W y ≠ 0) (p : X) : A.Regular p := by
  apply g.regular_of_punctured_parallel_lift p (A.rawChartField p W)
  · intro x hx
    let z : A.regularSheet p := ⟨x,A.regular_off_center p x hx⟩
    exact (g.rawChartField_parallel W hp p z).1.of_le (by simp)
  · intro x hx
    exact (g.rawChartField_parallel W hp p ⟨x,A.regular_off_center p x hx⟩).2
  · intro x hx hz
    let z : A.regularSheet p := ⟨x,A.regular_off_center p x hx⟩
    apply hn (A.sheetMap p z)
    let base := A.sheetMap p z
    have hh := A.map_rawChartField base p W z
    exact hh.symm.trans ((congrArg (mfderiv model model (A.regularProject base p) x) hz).trans
      (map_zero _))
  · exact fun γ x hx => A.rawChartField_move p W γ x hx

end BryantOrbifold
