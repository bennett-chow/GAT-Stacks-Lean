/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ChartGerms
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.LocalStability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.Restriction
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # The soliton equation on the open part of a chart representative

All differential identities below are proved on the region where the smooth
metric and tensor extensions equal their pullbacks. Their values outside
that region do not enter the equations.
-/

noncomputable section
open Set Filter Bundle Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T2Space M]
local notation "MTwo" => Tensor0SField (I := I₄) (M := M) (n := ∞) 2
variable {Φ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞} {g : SmoothRiemannianMetric I₄ M}
    {K : Set (Euc 4)}

/-- The original chart map restricted to the open set of metric and tensor agreement. -/
def PullbackGerm.regionMap {B : MTwo} (P : PullbackGerm Φ g B K) (y : P.region) : M := Φ (y : Euc 4)

omit [T2Space M] in
theorem PullbackGerm.regionMap_localDiffeomorph {B : MTwo} (P : PullbackGerm Φ g B K) :
    IsLocalDiffeomorph I₄ I₄ ∞ P.regionMap := by
  exact isLocalDiffeomorph_restrict_open P.region
    (fun y => Φ.isLocalDiffeomorphAt I₄ I₄ ∞ (P.inside y.property))

omit [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.regionMap_deriv {B : MTwo} (P : PullbackGerm Φ g B K) (y : P.region)
    (v : Euc 4) :
    mfderiv I₄ I₄ P.regionMap y v = mfderiv I₄ I₄ Φ (y : Euc 4) v := by
  change mfderiv I₄ I₄ ((Φ : Euc 4 → M) ∘ (Subtype.val : P.region → Euc 4)) y v = _
  have hs := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (P.inside y.property))
  have hd := hs.mdifferentiableAt (by simp)
  have hv : MDifferentiableAt I₄ I₄ (Subtype.val : P.region → Euc 4) y :=
    (contMDiff_subtype_val (I := I₄) (U := P.region) (n := ∞)).mdifferentiableAt (by simp)
  rw [mfderiv_comp y hd hv]
  exact congrArg (mfderiv I₄ I₄ Φ (y : Euc 4)) (mfderiv_subtype_val_apply ..)

omit [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.metric_restrictOpen {B : MTwo} (P : PullbackGerm Φ g B K) :
    P.metric.restrictOpen P.region =
      localPullMetric g P.regionMap P.regionMap_localDiffeomorph := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [localPullMetric_inner, P.regionMap_deriv, P.regionMap_deriv]
  exact P.metric_eq y y.property v w

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.scalar_eq {B : MTwo} (P : PullbackGerm Φ g B K) {x : Euc 4}
    (hx : x ∈ P.region) :
    metricScalarAt P.metric x = metricScalarAt g (Φ x) := by
  let y : P.region := ⟨x,hx⟩
  have hs := metricScalarAt_restrictOpen P.metric P.region y
  rw [P.metric_restrictOpen] at hs
  apply hs.symm.trans
  exact metricScalarAt_localPull g P.regionMap P.regionMap_localDiffeomorph ⟨x,hx⟩

omit [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
/-- Differential of the representative chart carries the pullback gradient
to the ambient gradient. -/
theorem PullbackGerm.grad_pushforward {B : MTwo} (P : PullbackGerm Φ g B K)
    (p : C^∞⟮I₄, M; ℝ⟯) (y : P.region) :
    mfderiv I₄ I₄ P.regionMap y (gradFun (P.metric.restrictOpen P.region) (p ∘ P.regionMap) y) =
      gradFun g p (P.regionMap y) := by
  rw [P.metric_restrictOpen]
  let e := P.regionMap_localDiffeomorph.mfderivToContinuousLinearEquiv (by simp) y
  have hd : e.toContinuousLinearMap = mfderiv I₄ I₄ P.regionMap y :=
    P.regionMap_localDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) y
  rw [← hd]
  change e (gradientFun (localPullMetric g P.regionMap P.regionMap_localDiffeomorph)
    (p ∘ P.regionMap) y) = _
  rw [gradientFun_localPull g P.regionMap P.regionMap_localDiffeomorph p y
    (p.contMDiff.mdifferentiableAt (by simp))]
  exact e.apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.steadyStability {B : MTwo} (P : PullbackGerm Φ g B K)
    (p : C^∞⟮I₄, M; ℝ⟯) (hB : SteadyStabilityEquation g p B) :
    SteadyStabilityEquation (P.metric.restrictOpen P.region)
      (p.comp ⟨P.regionMap, P.regionMap_localDiffeomorph.contMDiff⟩)
      (restrictOpen0S 2 (V := P.region) P.tensor) := by
  let U := restrictOpen0S 2 (V := P.region) P.tensor
  have hU (y : P.region) (w : Fin 2 → TangentSpace I₄ y) :
      U y w = B (P.regionMap y) (fun i => mfderiv I₄ I₄ P.regionMap y (w i)) := by
    simp_rw [P.regionMap_deriv]
    exact P.tensor_eq y y.property w
  rw [P.metric_restrictOpen]
  exact steadyStability_localPull g p P.regionMap P.regionMap_localDiffeomorph U B hU hB

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.steadyLie [SigmaCompactSpace M] {B : MTwo} (P : PullbackGerm Φ g B K)
    (p : C^∞⟮I₄, M; ℝ⟯) (hs : gradientRicciSoliton g p 0) (hB : SteadyStabilityEquation g p B)
    (x : P.region) (u v : Euc 4) :
    let G := P.metric.restrictOpen P.region
    let U := restrictOpen0S 2 (V := P.region) P.tensor
    let q := p.comp ⟨P.regionMap, P.regionMap_localDiffeomorph.contMDiff⟩
    tensorLieAlong G U (gradG G q) x u v = lichnerowiczValue G U x u v := by
  dsimp only
  let : SigmaCompactSpace P.region := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I₄ P.region.isOpen)
  apply steady_tensorLieAlong _ (P.steadyStability p hB)
  rw [P.metric_restrictOpen]
  exact gradientRicciSoliton_localPullMetric hs P.regionMap_localDiffeomorph

end BryantLaw
