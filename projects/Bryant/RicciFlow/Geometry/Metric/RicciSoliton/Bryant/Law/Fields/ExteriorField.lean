/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ExteriorRegular
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.OrbifoldDescent

/-! # The named exterior representative of the harmonic orbifold extension -/

noncomputable section
open Set Filter Bundle Manifold Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem BryantLaw BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.SmoothExterior
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N] [T3Space N]
  (E : SmoothExterior g f N)
local notation "RV" => Cₛ^∞⟮model; V, (TangentSpace model : A.regularOpen → Type _)⟯

/-- The whole exterior expression of the orbifold field obtained by extending
its regular-locus representative. -/
def representativeOfRegular (W : RV) (Z : VectorField A)
    (hZ : ∀ p (z : A.regularSheet p), Z.lift p z.val = A.rawChartField p W z.val) :
    E.VectorRepresentative Z where
  field := pullTangent E.toRegular E.toRegular_local W
  agrees p z hz := by
    let F := E.project.symm ∘ (A.chart p).project
    let base := E.toRegular (F z)
    let y : A.regularSheet p := ⟨z, E.regular _ hz⟩
    have h := (E.project.open_target.preimage (A.chart p).continuous_project).mem_nhds hz
    have he : E.toRegular ∘ F =ᶠ[𝓝 z] A.regularProject base p := by
      filter_upwards [h] with w hw
      exact (Subtype.ext (E.project.right_inv hw)).trans
        (A.regularProject_of_regular base p w (E.regular _ hw)).symm
    have hD := he.mfderiv_eq (I := model) (I' := model)
    rw [mfderiv_comp z ((E.toRegular_local _).mdifferentiableAt (by simp))
      ((E.coordinates p z hz).mdifferentiableAt (by simp))] at hD
    let a := Z.lift p z
    have hlin : mfderiv model model E.toRegular (F z) (mfderiv model model F z a) =
        mfderiv model model (A.regularProject base p) z a :=
      congrArg (fun L : V →L[ℝ] V => L a) hD
    have hp : A.sheetMap p y = E.toRegular (F z) := Subtype.ext (E.project.right_inv hz).symm
    have hmap := (congrArg (mfderiv model model (A.regularProject base p) z) (hZ p y)).trans
      (A.map_rawChartField base p W y)
    apply ((E.toRegular_local (F z)).mfderivToContinuousLinearEquiv (by simp)).injective
    exact hlin.trans (hmap.trans ((congrArg (fun t : A.regularOpen => (W t : V)) hp).trans
      (mfderiv_pullTangent E.toRegular E.toRegular_local W (F z)).symm))

/-- Restriction to the named exterior preserves homogeneous drift harmonicity. -/
theorem pull_regular_harmonic (W : RV)
    (hW : ∀ y, weightedVectorLaplacian g.regularMetric (-f.regularPotential) W y = 0)
    (y : N) : weightedVectorLaplacian E.metric (-E.potential)
      (pullTangent E.toRegular E.toRegular_local W) y = 0 := by
  have H := local_isometry_weightedVector E.metric g.regularMetric E.toRegular E.toRegular_local
    E.toRegular_metric (-E.potential) (-f.regularPotential) (fun z =>
      congrArg Neg.neg (E.potential_project z).symm) (pullTangent E.toRegular E.toRegular_local W) W
    (mfderiv_pullTangent E.toRegular E.toRegular_local W) y
  apply ((E.toRegular_local y).mfderivToContinuousLinearEquiv (by simp)).injective
  exact H.trans ((hW _).trans (map_zero _).symm)

end BryantOrbifold.SmoothExterior
