/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section05Rest
public import GenericTypeI.Blackbox.BamCompact
public import GenericTypeI.Blackbox.BamStructure
public import GenericTypeI.Blackbox.Brendle
public import DifferentialGeometry.Geometry.Comparison.Variation.Flow
public import DifferentialGeometry.Geometry.Metric.ProjectiveSpace
public import DifferentialGeometry.Geometry.Metric.Pullback.CarrierRechart
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderProjectiveSlice

/-!
# Section 5 rest: qualitative entry, topological exclusion and material surfaces

Fidelity audit of the remaining Section 5 statements of `paper/generic-type-i.tex`
(lines 312--331 and 997--2130), non-vacuity of the tangent-bundle `IsTwoSidedSurface` predicate in
`GenericTypeI/Statements/Section05Rest.lean`, and unconditional structural facts.  This file
does **not** prove the seven headline statements; the missing Bamler/entropy/model-flow/graph and
surgery inputs are documented in `the project notes`.  No `axiom` or assumed declaration is introduced.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Analysis.Calculus
open scoped Bundle
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

section Basic

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05QEMeas : MeasurableSpace M := borel M
local instance sec05QEBorel : BorelSpace M := ⟨rfl⟩

/-- Every cylinder kind is one of the three constructors.  This is the explicit form of the
trichotomy used in `prop:br-qualitative-entry`. -/
theorem cylinderKind_trichotomy (kind : CylinderKind) :
    kind = CylinderKind.cover ∨ kind = CylinderKind.antipodal ∨
      kind = CylinderKind.diagonal := by
  cases kind <;> simp

end Basic

/-! ## Fidelity audit: the two-sidedness predicate of `SurfaceTopology` -/

section TwoSidedAudit

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05QEAuditMeas : MeasurableSpace M := borel M
local instance sec05QEAuditBorel : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A chart line through `x` realizes the prescribed tangent vector `v` as its velocity at
parameter `0`.  This is the tangent-realization computation behind
`not_isTwoSidedSurface_of_nonempty`. -/
theorem exists_chartLineCurve_velocity (x : M) (v : TangentSpace Sec05RestI3 x) :
    ∃ (δ : ℝ) (γ : ℝ → M), 0 < δ ∧ ContMDiff 𝓘(ℝ, ℝ) Sec05RestI3 ∞ γ ∧
      γ 0 = x ∧ mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 γ 0
        (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = v := by
  obtain ⟨δ, hδ, hγ, h0, hderiv⟩ :=
    DifferentialGeometry.Manifold.exists_contMDiff_chartLineCurve_with_velocity
      (I := Sec05RestI3) (M := M) x v
  refine ⟨δ, DifferentialGeometry.Manifold.chartLineCurve (I := Sec05RestI3) x v δ,
    hδ, hγ, h0, ?_⟩
  rw [hderiv.mfderiv]
  simp only [DifferentialGeometry.tangentLinearMapOfModel]
  change (tangentSpaceModelContinuousLinearEquiv (I := Sec05RestI3) x).symm
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((tangentSpaceModelContinuousLinearEquiv (I := Sec05RestI3) x) v))
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (0 : ℝ)) (1 : ℝ))) = v
  have h1 : (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (0 : ℝ)) (1 : ℝ) = 1 :=
    tangentSpaceModelContinuousLinearEquiv_apply (I := 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : ℝ)
  rw [h1, ContinuousLinearMap.smulRight_apply]
  change (tangentSpaceModelContinuousLinearEquiv (I := Sec05RestI3) x).symm
    (1 • (tangentSpaceModelContinuousLinearEquiv (I := Sec05RestI3) x) v) = v
  rw [one_smul]
  exact ContinuousLinearEquiv.symm_apply_apply
    (tangentSpaceModelContinuousLinearEquiv (I := Sec05RestI3) x) v

omit [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Non-vacuity of the tangent-bundle `IsTwoSidedSurface` predicate: every singleton surface
has a continuous nonvanishing normal section (the orthogonality clause is vacuous because
every smooth curve lying in a singleton is constant). -/
theorem isTwoSidedSurface_singleton
    (g : SmoothRiemannianMetric Sec05RestI3 M) (x : M) :
    IsTwoSidedSurface (M := M) g {x} := by
  let n : (y : M) → TangentSpace Sec05RestI3 y := fun y =>
    (tangentSpaceModelContinuousLinearEquiv (I := Sec05RestI3) y).symm
      (EuclideanSpace.single 0 (1 : ℝ))
  refine ⟨n, ?_, continuousOn_singleton
    (fun y : M => (⟨y, n y⟩ : TangentBundle Sec05RestI3 M)) x, ?_⟩
  · intro y hy
    have hyx : y = x := by simpa using hy
    subst y
    intro hzero
    have hsingle : (EuclideanSpace.single 0 (1 : ℝ) : E3) = 0 := hzero
    have h0 := congrArg (fun z : E3 => z 0) hsingle
    norm_num at h0
  · intro γ t hγ hS
    have hγconst : γ = fun _ => x := by
      funext s
      simpa using hS s
    subst hγconst
    simp

end TwoSidedAudit

/-! ## Surface configuration from `SurfaceTopology` and the topology alternative -/

section SurfaceConfiguration

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05QESurfMeas : MeasurableSpace M := borel M
local instance sec05QESurfBorel : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel S K}


/-- The topological configuration carried by a material surface and the topological
alternative: unpacking `SurfaceTopology` and `CylinderTopologyExcludesBryant` gives, branch by
branch, the sphere with essential central section, the two-sided projective plane, or the
one-sided projective plane on a manifold not diffeomorphic to `RP^3`.  This is the genuine
"surface configuration" half of the topological exclusion argument; the surgery/incompressibility
step that excludes a Bryant blow-up is separate and is not proved here. -/
theorem surfaceTopology_configuration
    (g : SmoothRiemannianMetric Sec05RestI3 M) {Ssurface : Set M} {kind : CylinderKind}
    {z : TerminalKernel S K}
    (hsurf : SurfaceTopology (M := M) g kind Ssurface)
    (htop : CylinderTopologyExcludesBryant (S := S) (K := K) (T := T) z kind) :
    (kind = CylinderKind.cover ∧ IsSphereSurface (M := M) Ssurface ∧
        HasEssentialCentralSphere (S := S) (K := K) (T := T) z) ∨
      (kind = CylinderKind.antipodal ∧ IsProjectivePlaneSurface (M := M) Ssurface ∧
        IsTwoSidedSurface (M := M) g Ssurface) ∨
      (kind = CylinderKind.diagonal ∧ IsProjectivePlaneSurface (M := M) Ssurface ∧
        ¬ IsDiffeomorphicToRP3 (M := M)) := by
  rcases kind with _ | _ | _ <;>
    simp only [SurfaceTopology, CylinderTopologyExcludesBryant] at hsurf htop ⊢ <;>
    tauto



end SurfaceConfiguration

/-! ## Unconditional structural cores of the metric-flow reductions -/

section MetricFlowCore

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05QECoreMeas : MeasurableSpace M := borel M
local instance sec05QECoreBorel : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := Sec05RestI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel S K}
variable {kind : CylinderKind} {Q : MetricFlowPair.{u}}

/-- The every-scale conclusion of `prop:br-qualitative-entry` is stronger than the existence
of one cylindrical tangent flow: choosing the constant scale sequence recovers a parabolic
tangent flow isometric to `Q`.  This is an unconditional core of `cor:any-cyl-kernel`. -/
theorem hasCylindricalTangentFlow_of_everyScale
    (h : EveryScaleHasCylindricalSubsequence (S := S) (K := K) (T := T) z kind Q) :
    HasCylindricalTangentFlow (S := S) (K := K) (T := T) z Q := by
  classical
  let τseq : ℕ → ℝ := fun n => T / (2 * ((n : ℝ) + 1))
  have hτpos : ∀ n, 0 < τseq n := by
    intro n
    positivity
  have hτlt : ∀ n, τseq n < T := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [τseq]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hT]
  have hτ : ∀ n, 0 < τseq n ∧ τseq n < T := fun n => ⟨hτpos n, hτlt n⟩
  have hτ0 : Tendsto τseq atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hmul : Tendsto (fun n : ℕ => (T / 2) * ((1 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 ((T / 2) * 0)) := hbase.const_mul (T / 2)
    simpa [τseq, mul_div_assoc, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
      using hmul
  obtain ⟨φ, P_seq, P_lim, C, hφ, hrescaled, hI, hXI, hconv, hiso, _hrest⟩ :=
    h τseq hτ hτ0
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hcomp : Tendsto (fun k => τseq (φ k)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hτ0.comp hφtop, Eventually.of_forall fun k => (hτ (φ k)).1⟩
  have hlam : ∀ k, 0 < (τseq (φ k))⁻¹ := fun k => inv_pos.mpr (hτ (φ k)).1
  have hlamtop : Tendsto (fun k => (τseq (φ k))⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hcomp
  refine ⟨P_lim, ?_, hiso⟩
  exact ⟨hI, hXI, (fun k => (τseq (φ k))⁻¹), hlam, fun k => P_seq (φ k),
    hlamtop, (fun k => hrescaled k), C, hconv⟩

end MetricFlowCore


section BryantConjuncts

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance sec05QEBryMeas : MeasurableSpace M := borel M
local instance sec05QEBryBorel : BorelSpace M := ⟨rfl⟩

/-- The Bryant-exclusion conjunct of `Sec05Unnumbered1246Statement` follows unconditionally
from `TopologicalExclusionStatement`, because the antipodal topology alternative is automatic
for `kind = CylinderKind.antipodal`. -/
theorem not_hasBryantBlowUpAlong_antipodal_of_topologicalExclusion
    (htop : TopologicalExclusionStatement (M := M))
    {g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K}
    {z : TerminalKernel S K} {x : ℕ → M} {t : ℕ → ℝ}
    (hreg : RegularPolesConvergeTo (S := S) (K := K) (T := T) (hT := hT)
      hSetup.2.1 x t z)
    (htan : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z
      CylinderKind.antipodal) :
    ¬ HasBryantBlowUpAlong (M := M) g0 x t := by
  exact htop g0 T hT S K hSetup z x t hreg CylinderKind.antipodal htan (Or.inl rfl)

/-- The Bryant-exclusion conjunct of `Sec05Unnumbered1544Statement` follows unconditionally
from `TopologicalExclusionStatement` and the essential-sphere or reflected-not-`RP^3`
topology alternative. -/
theorem not_hasBryantBlowUpAlong_of_topologicalExclusion
    (htop : TopologicalExclusionStatement (M := M))
    {g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ}
    {hSetup : IsFiniteFlowSetup (M := M) (T := T) (hT := hT) g0 S K}
    {z : TerminalKernel S K} {x : ℕ → M} {t : ℕ → ℝ} {kind : CylinderKind}
    (hreg : RegularPolesConvergeTo (S := S) (K := K) (T := T) (hT := hT)
      hSetup.2.1 x t z)
    (htan : Sec05RestHasCylindricalTangent (S := S) (K := K) (T := T) z kind)
    (htopology : (kind = CylinderKind.cover ∧
        HasEssentialCentralSphere (S := S) (K := K) (T := T) z) ∨
      (kind = CylinderKind.diagonal ∧ ¬ IsDiffeomorphicToRP3 (M := M))) :
    ¬ HasBryantBlowUpAlong (M := M) g0 x t := by
  exact htop g0 T hT S K hSetup z x t hreg kind htan (Or.inr htopology)


end BryantConjuncts


/-- The literal product manifold `RP^2 x R` (with its product topology). -/
abbrev RP2xR := RealProjectivePlane × ℝ

/-- The rechart carrier of `RP^2 x R`, modeled on `E3` by the linear rechart
`E2 x R ≃L E3`.  This is the smooth 3-manifold used in the two-sided separation model. -/
abbrev RP2Carrier := DifferentialGeometry.Geometry.Metric.CarrierRechart
  (Homeomorph.refl RP2xR) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- The rechart carrier is homeomorphic to the literal product `RP^2 x R`. -/
noncomputable def rp2CarrierHomeomorph : RP2Carrier ≃ₜ RP2xR :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart.homeomorphPoint
    (Homeomorph.refl RP2xR) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- The diffeomorphism from the product model of `RP^2 x R` to the `E3`-rechart carrier. -/
noncomputable def rp2CarrierDiffeomorph :
    RP2xR ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), Sec05RestI3⟯ RP2Carrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart.diffeomorph
    (Homeomorph.refl RP2xR) (DifferentialGeometry.Topology.productModelEquiv 2)

/-- The product Riemannian metric `g_{RP^2} + ds^2`, pulled back to the `E3`-rechart
carrier.  This is the metric in which the central slice is totally geodesic. -/
noncomputable def rp2CarrierMetric : SmoothRiemannianMetric Sec05RestI3 RP2Carrier :=
  Diffeomorph.pullbackMetricCross
    (SmoothRiemannianMetric.prod
      (DifferentialGeometry.Geometry.roundProjectiveMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
      (euclideanMetric (E := ℝ)))
    rp2CarrierDiffeomorph.symm

/-- The central surface `RP^2 x {0}` in the rechart carrier. -/
def rp2CarrierSlice : Set RP2Carrier := {y | (rp2CarrierDiffeomorph.symm y).2 = 0}

/-- The central slice is homeomorphic to the real projective plane. -/
noncomputable def rp2SliceHomeomorph : rp2CarrierSlice ≃ₜ RealProjectivePlane where
  toFun y := (rp2CarrierDiffeomorph.symm y.1).1
  invFun p := ⟨rp2CarrierDiffeomorph (p, 0), by
    simp [rp2CarrierSlice]⟩
  left_inv y := by
    apply Subtype.ext
    change rp2CarrierDiffeomorph ((rp2CarrierDiffeomorph.symm y.1).1, (0 : ℝ)) = y.1
    have hy : (rp2CarrierDiffeomorph.symm y.1).2 = 0 := y.2
    rw [show ((rp2CarrierDiffeomorph.symm y.1).1, (0 : ℝ)) =
        rp2CarrierDiffeomorph.symm y.1 by
      rw [← hy]]
    exact rp2CarrierDiffeomorph.apply_symm_apply y.1
  right_inv p := by
    simp
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

/-- The central slice is a projective plane in the sense of `SurfaceTopology`. -/
theorem isProjectivePlaneSurface_rp2Carrier :
    IsProjectivePlaneSurface (M := RP2Carrier) rp2CarrierSlice :=
  ⟨rp2SliceHomeomorph⟩

/-- The central slice is two-sided: the gradient of the axial coordinate is a smooth,
nowhere-vanishing normal section. -/
theorem isTwoSidedSurface_rp2Carrier :
    IsTwoSidedSurface (M := RP2Carrier) rp2CarrierMetric rp2CarrierSlice := by
  let f : RP2Carrier → ℝ := fun y => (rp2CarrierDiffeomorph.symm y).2
  have hf : ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ f := by
    exact contMDiff_snd.comp rp2CarrierDiffeomorph.symm.contMDiff
  refine ⟨fun y => gradientFun (I := Sec05RestI3) rp2CarrierMetric f y, ?_, ?_, ?_⟩
  · intro y hy hzero
    change gradientFun (I := Sec05RestI3) rp2CarrierMetric f y = 0 at hzero
    let a : RP2xR := rp2CarrierDiffeomorph.symm y
    let c : ℝ → RP2Carrier := fun t => rp2CarrierDiffeomorph (a.1, t)
    have hc : ContMDiff 𝓘(ℝ, ℝ) Sec05RestI3 ∞ c := by
      exact rp2CarrierDiffeomorph.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)
    have hc0 : c a.2 = y := by
      simp [c, a]
    have hfmd : MDifferentiableAt Sec05RestI3 𝓘(ℝ, ℝ) f (c a.2) :=
      hf.mdifferentiableAt (by simp)
    have hcmd : MDifferentiableAt 𝓘(ℝ, ℝ) Sec05RestI3 c a.2 :=
      hc.mdifferentiableAt (by simp)
    let w : TangentSpace Sec05RestI3 y := mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 c a.2
      (realTangentOne a.2)
    have hderiv : deriv (fun t => f (c t)) a.2 = 1 := by
      have hfun : (fun t => f (c t)) = fun t => t := by
        funext t
        simp [f, c, a]
      rw [hfun]
      simp
    have hcomp := deriv_comp_mfderiv_along (I := Sec05RestI3) f c a.2 hfmd hcmd
    rw [hderiv] at hcomp
    rw [hc0] at hcomp
    change (1 : ℝ) = (NormedSpace.fromTangentSpace (f y))
      (mfderiv Sec05RestI3 𝓘(ℝ, ℝ) f y w) at hcomp
    have hinner := inner_gradientFun (I := Sec05RestI3) rp2CarrierMetric f (c a.2) w
    rw [hc0] at hinner
    rw [hzero] at hinner
    simp only [map_zero, zero_apply] at hinner
    change (0 : ℝ) = (NormedSpace.fromTangentSpace (f y))
      (mfderiv Sec05RestI3 𝓘(ℝ, ℝ) f y w) at hinner
    linarith
  · have hgrad := gradientFun_smooth (I := Sec05RestI3) rp2CarrierMetric hf
    exact hgrad.continuous.continuousOn
  · intro γ t hγ hS
    have hz : f (γ t) = 0 := hS t
    have hderiv : deriv (fun s => f (γ s)) t = 0 := by
      have hfun : (fun s => f (γ s)) = fun _ => 0 := by
        funext s
        exact hS s
      rw [hfun]
      simp
    have hcomp := deriv_comp_mfderiv_along (I := Sec05RestI3) f γ t
      (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    rw [hderiv] at hcomp
    rw [inner_gradientFun]
    exact hcomp.symm



/-- **The two-sided projective-plane separation case.**  On the smooth product
`RP^2 x R` with the product metric, the central surface `RP^2 x {0}` is a projective
plane and is two-sided: the global unit normal section is the gradient of the axial
coordinate.  This realizes the `CylinderKind.antipodal` branch of `SurfaceTopology`.
-/
theorem surfaceTopology_rp2Carrier_antipodal :
    SurfaceTopology (M := RP2Carrier) rp2CarrierMetric CylinderKind.antipodal
      rp2CarrierSlice :=
  ⟨isProjectivePlaneSurface_rp2Carrier, isTwoSidedSurface_rp2Carrier⟩


namespace Sec05Diagonal

open Bundle
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.CylinderDiagonalQuotient

/-- The diagonal quotient `(S^2 x R) / ((p,x) ~ (-p,-x))`. -/
abbrev DiagQuot := DifferentialGeometry.Geometry.CylinderDiagonalQuotient
/-- The `E3`-rechart carrier of the diagonal quotient. -/
abbrev DiagCarrier := DifferentialGeometry.Geometry.Metric.CarrierRechart
  (Homeomorph.refl DiagQuot) (DifferentialGeometry.Topology.productModelEquiv 2)
/-- The rechart diffeomorphism from the product model to the diagonal carrier. -/
noncomputable def diagCarrierDiffeomorph :
    DiagQuot ≃ₘ⟮CylinderI, Sec05RestI3⟯ DiagCarrier :=
  DifferentialGeometry.Geometry.Metric.CarrierRechart.diffeomorph
    (Homeomorph.refl DiagQuot) (DifferentialGeometry.Topology.productModelEquiv 2)
/-- The quotient metric `cylinderDiagonalQuotientMetric` pulled back to the rechart carrier. -/
noncomputable def diagCarrierMetric : SmoothRiemannianMetric Sec05RestI3 DiagCarrier :=
  Diffeomorph.pullbackMetricCross
    (DifferentialGeometry.Geometry.cylinderDiagonalQuotientMetric)
    diagCarrierDiffeomorph.symm
/-- The quotient projection `S^2 x R -> DiagCarrier`, followed by the rechart. -/
noncomputable def diagProjection : SphereTwo × ℝ → DiagCarrier :=
  fun z => diagCarrierDiffeomorph
    (DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap z)
/-- The antipodal quotient `S^2 / (p ~ -p)`. -/
theorem isLocalDiffeomorph_diagProjection :
    IsLocalDiffeomorph CylinderI Sec05RestI3 ∞ diagProjection :=
  isLocalDiffeomorph_comp diagCarrierDiffeomorph.isLocalDiffeomorph
    DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph

abbrev SphereQ := DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient

/-- The projection `S^2 -> S^2 / (p ~ -p)`. -/
abbrev sphereProj : SphereTwo → SphereQ :=
  DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.SphereAntipodalQuotient.proj

/-- The central projective plane as the image of `projectiveSlice` in the carrier. -/
noncomputable def diagSliceQuot : SphereQ → DiagCarrier :=
  fun q => diagCarrierDiffeomorph
    (projectiveSlice q)

/-- The central slice map is a topological embedding. -/
theorem isEmbedding_diagSliceQuot : IsEmbedding diagSliceQuot :=
  diagCarrierDiffeomorph.toHomeomorph.isEmbedding.comp
    (isSmoothEmbedding_projectiveSlice |>.isEmbedding)

/-- The central slice `RP^2` in the diagonal carrier. -/
def diagCentral : Set DiagCarrier := Set.range diagSliceQuot

section SphereQuotient2

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

/-- The antipodal sphere quotient is homeomorphic to `RealProjectivePlane`. -/
noncomputable def sphereAntipodalHomeomorphRP2 : SphereQ ≃ₜ RealProjectivePlane := by
  classical
  refine Classical.choose (SphereAntipodalQuotient.exists_homeomorph
    realProjectivePlaneQuotientMap realProjectivePlaneQuotientMap_isOpenQuotientMap.continuous
    realProjectivePlaneQuotientMap_isOpenQuotientMap.isOpenMap
    realProjectivePlaneQuotientMap_surjective ?_)
  intro x y
  rw [realProjectivePlaneQuotientMap_eq_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · right
      apply Subtype.ext
      change (y : E3) = -(x : E3)
      rw [h]
      simp
  · rintro (h | h)
    · exact Or.inl h.symm
    · right
      rw [h]
      simp

end SphereQuotient2

/-- The central slice is a projective plane. -/
theorem isProjectivePlaneSurface_diagCentral :
    IsProjectivePlaneSurface (M := DiagCarrier) diagCentral :=
  ⟨(isEmbedding_diagSliceQuot.toHomeomorph.symm).trans sphereAntipodalHomeomorphRP2⟩

/-- The axial derivative `dQ(q,0)(0,1)`, the normal direction to the central slice. -/
noncomputable def diagAxis (q : SphereTwo) :
    TangentSpace Sec05RestI3 (diagProjection (q, 0)) :=
  mfderiv CylinderI Sec05RestI3 diagProjection (q, 0) (0, 1)

/-- The metric pairing of a continuous normal section with the axial direction is continuous. -/
theorem continuous_diag_inner
    (n : (x : DiagCarrier) → TangentSpace Sec05RestI3 x)
    (hnq : Continuous (fun q : SphereTwo =>
      (⟨diagProjection (q, 0), n (diagProjection (q, 0))⟩ :
        TangentBundle Sec05RestI3 DiagCarrier)))
    (haxis : Continuous (fun q : SphereTwo =>
      (⟨diagProjection (q, 0), diagAxis q⟩ :
        TangentBundle Sec05RestI3 DiagCarrier))) :
    Continuous (fun q : SphereTwo =>
      diagCarrierMetric.inner (diagProjection (q, 0))
        (n (diagProjection (q, 0))) (diagAxis q)) := by
  have hQcont : Continuous diagProjection :=
    diagCarrierDiffeomorph.continuous.comp
      (DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph
        ).contMDiff.continuous
  have hQcont2 : Continuous (fun q : SphereTwo => diagProjection (q, 0)) :=
    hQcont.comp (continuous_id.prodMk continuous_const)
  have hG : Continuous (fun x : DiagCarrier =>
      (⟨x, diagCarrierMetric.inner x⟩ :
        TotalSpace (E3 →L[ℝ] E3 →L[ℝ] ℝ)
          (fun x => TangentSpace Sec05RestI3 x →L[ℝ] TangentSpace Sec05RestI3 x →L[ℝ] ℝ))) :=
    diagCarrierMetric.toContinuousRiemannianMetric.continuous
  have hGq : Continuous (fun q : SphereTwo =>
      (⟨diagProjection (q, 0), diagCarrierMetric.inner (diagProjection (q, 0))⟩ :
        TotalSpace (E3 →L[ℝ] E3 →L[ℝ] ℝ)
          (fun x : DiagCarrier => TangentSpace Sec05RestI3 x →L[ℝ]
            TangentSpace Sec05RestI3 x →L[ℝ] ℝ))) := by
    exact hG.comp hQcont2
  have hval := hGq.clm_bundle_apply₂ (F₁ := E3) (F₂ := E3) (F₃ := ℝ)
    (E₁ := fun x : DiagCarrier => TangentSpace Sec05RestI3 x)
    (E₂ := fun x : DiagCarrier => TangentSpace Sec05RestI3 x)
    (E₃ := fun _ : DiagCarrier => ℝ) hnq haxis
  have hprod := (Bundle.Trivial.homeomorphProd DiagCarrier ℝ).continuous.comp hval
  simpa only [Function.comp_def, Bundle.Trivial.homeomorphProd_apply] using
    continuous_snd.comp hprod


/-- The axial derivative is odd under the deck involution `q -> -q`. -/
theorem continuous_diagAxis : Continuous (fun q : SphereTwo =>
    (⟨diagProjection (q, 0), diagAxis q⟩ : TangentBundle Sec05RestI3 DiagCarrier)) := by
  have hσ : ContMDiff (𝓡 2) CylinderI.tangent ∞
      (fun q : SphereTwo =>
        (⟨(q, (0 : ℝ)), (0, 1)⟩ : TangentBundle CylinderI (SphereTwo × ℝ))) :=
    DifferentialGeometry.Geometry.Metric.contMDiff_cylinderAxis.comp
      (contMDiff_id.prodMk contMDiff_const)
  have hQ : ContMDiff CylinderI Sec05RestI3 ∞ diagProjection :=
    diagCarrierDiffeomorph.contMDiff.comp
      DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff
  have hcomp := (hQ.contMDiff_tangentMap (m := ∞) (by simp)).comp hσ
  simpa only [diagAxis, Function.comp_def, tangentMap] using hcomp.continuous

/-- A chart line on the two-sphere realizing a prescribed tangent velocity. -/
theorem exists_sphereChartLineCurve_velocity (x : SphereTwo)
    (v : TangentSpace (𝓡 2) x) :
    ∃ (δ : ℝ) (γ : ℝ → SphereTwo), 0 < δ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧ γ 0 = x ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = v := by
  obtain ⟨δ, hδ, hγ, h0, hderiv⟩ :=
    DifferentialGeometry.Manifold.exists_contMDiff_chartLineCurve_with_velocity
      (I := 𝓡 2) (M := SphereTwo) x v
  refine ⟨δ, DifferentialGeometry.Manifold.chartLineCurve (I := 𝓡 2) x v δ,
    hδ, hγ, h0, ?_⟩
  rw [hderiv.mfderiv]
  simp only [DifferentialGeometry.tangentLinearMapOfModel]
  change (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 2) x).symm
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓡 2) x) v))
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (0 : ℝ)) (1 : ℝ))) = v
  have h1 : (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (0 : ℝ)) (1 : ℝ) = 1 :=
    tangentSpaceModelContinuousLinearEquiv_apply (I := 𝓘(ℝ, ℝ)) (0 : ℝ) (1 : ℝ)
  rw [h1, ContinuousLinearMap.smulRight_apply]
  change (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 2) x).symm
    (1 • (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 2) x) v) = v
  rw [one_smul]
  exact ContinuousLinearEquiv.symm_apply_apply
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 2) x) v

theorem mfderiv_centralSlice_curve
    (q : SphereTwo) (v : TangentSpace (𝓡 2) q)
    (γ : ℝ → SphereTwo) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hγ0 : γ 0 = q) (hγv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = v) :
    mfderiv 𝓘(ℝ, ℝ) CylinderI (fun t : ℝ => (γ t, (0 : ℝ))) 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (v, 0) := by
  change (tangentMap 𝓘(ℝ, ℝ) CylinderI (fun t : ℝ => (γ t, (0 : ℝ)))
    (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).2 = (v, 0)
  rw [show (fun t : ℝ => (γ t, (0 : ℝ))) =
    (fun x : SphereTwo => (x, (0 : ℝ))) ∘ γ from rfl]
  rw [tangentMap_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := CylinderI)
    (f := γ) (g := fun x : SphereTwo => (x, (0 : ℝ)))
    (fun x : SphereTwo => mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    (hγ.mdifferentiable (by simp))]
  have hγt : tangentMap 𝓘(ℝ, ℝ) (𝓡 2) γ
      (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) =
      (⟨q, v⟩ : TangentBundle (𝓡 2) SphereTwo) := by
    simp only [tangentMap]
    change (⟨γ 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : ℝ)⟩ :
      TangentBundle (𝓡 2) SphereTwo) = ⟨q, v⟩
    subst hγ0
    cases hγv
    rfl
  change (tangentMap (𝓡 2) CylinderI (fun x : SphereTwo => (x, (0 : ℝ)))
    (tangentMap 𝓘(ℝ, ℝ) (𝓡 2) γ
      (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))).2 = (v, 0)
  rw [hγt]
  rw [tangentMap_prod_left]
  rfl

/-- The differential of the diagonal projection at `(q,0)`, bundled as a linear equivalence. -/
noncomputable def diagMfderivEquiv (q : SphereTwo) :
    TangentSpace CylinderI (q, (0 : ℝ)) ≃L[ℝ]
      TangentSpace Sec05RestI3 (diagProjection (q, (0 : ℝ))) :=
  (isLocalDiffeomorph_diagProjection (q, (0 : ℝ))).mfderivToContinuousLinearEquiv
    (by simp : (∞ : ℕ∞ω) ≠ 0)

theorem diagAxis_neg (q : SphereTwo) : diagAxis (-q) = -diagAxis q := by
  have hQeq : ∀ t : ℝ, diagProjection (-q, t) = diagProjection (q, -t) := by
    intro t
    apply congrArg diagCarrierDiffeomorph
    rw [DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_eq_iff]
    right
    rw [DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph_apply]
    ext <;> simp [DifferentialGeometry.Geometry.cylinderDiagonal]
  have hfun : (fun t : ℝ => diagProjection (-q, t)) =
      (fun t : ℝ => diagProjection (q, -t)) := funext hQeq
  have hder := congrArg
    (fun f : ℝ → DiagCarrier => mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 f 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) hfun
  have hL : mfderiv 𝓘(ℝ, ℝ) Sec05RestI3
      (fun t : ℝ => diagProjection (-q, t)) 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = diagAxis (-q) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) CylinderI ∞ (fun t : ℝ => (-q, t)) :=
      contMDiff_const.prodMk contMDiff_id
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := CylinderI) (I'' := Sec05RestI3)
      (f := fun t : ℝ => (-q, t)) (g := diagProjection) 0
      (diagCarrierDiffeomorph.contMDiff.comp
        DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff
        |>.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, ℝ) Sec05RestI3
      (diagProjection ∘ (fun t : ℝ => (-q, t))) 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = diagAxis (-q)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    have hv : mfderiv 𝓘(ℝ, ℝ) CylinderI (fun t : ℝ => (-q, t)) 0
        (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (0, 1) := by
      rw [mfderiv_prod_right]
      change (ContinuousLinearMap.inr ℝ (TangentSpace (𝓡 2) (-q))
        (TangentSpace 𝓘(ℝ, ℝ) 0)) 1 =
        ((0 : TangentSpace (𝓡 2) (-q)), (1 : ℝ))
      rw [ContinuousLinearMap.inr_apply]
      rfl
    rw [hv]
    rfl
  have hR : mfderiv 𝓘(ℝ, ℝ) Sec05RestI3
      (fun t : ℝ => diagProjection (q, -t)) 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = -diagAxis q := by
    have hder_g : mfderiv 𝓘(ℝ, ℝ) Sec05RestI3
        (fun s : ℝ => diagProjection (q, s)) 0
        (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = diagAxis q := by
      have hc : ContMDiff 𝓘(ℝ, ℝ) CylinderI ∞ (fun s : ℝ => (q, s)) :=
        contMDiff_const.prodMk contMDiff_id
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := CylinderI) (I'' := Sec05RestI3)
        (f := fun s : ℝ => (q, s)) (g := diagProjection) 0
        (diagCarrierDiffeomorph.contMDiff.comp
          DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff
          |>.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))
      change mfderiv 𝓘(ℝ, ℝ) Sec05RestI3
        (diagProjection ∘ (fun s : ℝ => (q, s))) 0
        (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = diagAxis q
      rw [hcomp, ContinuousLinearMap.comp_apply]
      have hv : mfderiv 𝓘(ℝ, ℝ) CylinderI (fun s : ℝ => (q, s)) 0
          (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (0, 1) := by
        change (tangentMap 𝓘(ℝ, ℝ) CylinderI (fun s : ℝ => (q, s))
          (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).2 = (0, 1)
        rw [tangentMap_prod_right]
      rw [hv]
      rfl
    have hnegid : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 =
        - ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) 0) := by
      have h : (fun t : ℝ => -t) = -(@id ℝ) := by funext t; simp
      rw [h, mfderiv_neg, mfderiv_id]
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) Sec05RestI3
        (fun s : ℝ => diagProjection (q, s)) (-0) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) CylinderI (fun s : ℝ => (q, s)) (-0) :=
        (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
      have h2 : MDifferentiableAt CylinderI Sec05RestI3 diagProjection
          ((fun s : ℝ => (q, s)) (-0)) :=
        (diagCarrierDiffeomorph.contMDiff.comp
          DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff
          |>.mdifferentiableAt (n := ∞) (by simp))
      exact h2.comp (-0) h1
    have hneg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) 0 :=
      mdifferentiable_id.neg 0
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := Sec05RestI3)
      (f := fun t : ℝ => -t) (g := fun s : ℝ => diagProjection (q, s)) 0
      hg hneg
    change mfderiv 𝓘(ℝ, ℝ) Sec05RestI3
      ((fun s : ℝ => diagProjection (q, s)) ∘ (fun t : ℝ => -t)) 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = -diagAxis q
    rw [hcomp, ContinuousLinearMap.comp_apply, hnegid]
    rw [show (-0 : ℝ) = 0 by rw [neg_zero]]
    rw [neg_apply]
    rw [ContinuousLinearMap.id_apply]
    rw [map_neg, hder_g]
  rw [← hL, hder, hR]

/-- A vector orthogonal to every smooth curve in the central `ℝP²` of the diagonal quotient
is orthogonal to the entire horizontal tangent space `T_q S² × {0}`. -/
private lemma diagCentral_normal_orth_slice
    (n : (x : DiagCarrier) → TangentSpace Sec05RestI3 x)
    (hn_orth : ∀ (γ : ℝ → DiagCarrier) (t : ℝ), ContMDiff 𝓘(ℝ, ℝ) Sec05RestI3 ∞ γ →
      (∀ s : ℝ, γ s ∈ diagCentral) →
      diagCarrierMetric.inner (γ t) (n (γ t))
        (mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) = 0)
    (q : SphereTwo) (v : TangentSpace (𝓡 2) q) :
    diagCarrierMetric.inner (diagProjection (q, (0 : ℝ))) (n (diagProjection (q, (0 : ℝ))))
      (mfderiv CylinderI Sec05RestI3 diagProjection (q, (0 : ℝ)) (v, 0)) = 0 := by
  let x : DiagCarrier := diagProjection (q, (0 : ℝ))
  obtain ⟨_, γ, _, hγ, hγ0, hγv⟩ := exists_sphereChartLineCurve_velocity q v
  let γ' : ℝ → DiagCarrier := fun t => diagProjection (γ t, (0 : ℝ))
  have hγ'smooth : ContMDiff 𝓘(ℝ, ℝ) Sec05RestI3 ∞ γ' :=
    diagCarrierDiffeomorph.contMDiff.comp
      (DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff
        |>.comp (hγ.prodMk contMDiff_const))
  have hγ'mem : ∀ t : ℝ, γ' t ∈ diagCentral := by
    intro t
    refine ⟨sphereProj (γ t), ?_⟩
    simp only [γ', diagSliceQuot, diagProjection, projectiveSlice_proj]
    rfl
  have horth' := hn_orth γ' 0 hγ'smooth hγ'mem
  have hγ'0 : γ' 0 = x := by simp only [γ', hγ0, x]
  have hvel : mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 γ' 0 (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv CylinderI Sec05RestI3 diagProjection (q, (0 : ℝ)) (v, 0) := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) CylinderI ∞ (fun t : ℝ => (γ t, (0 : ℝ))) :=
      hγ.prodMk contMDiff_const
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := CylinderI) (I'' := Sec05RestI3)
      (f := fun t : ℝ => (γ t, (0 : ℝ))) (g := diagProjection) 0
      (diagCarrierDiffeomorph.contMDiff.comp
        DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff
        |>.mdifferentiableAt (n := ∞) (by simp))
      (hc.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, ℝ) Sec05RestI3
      (diagProjection ∘ (fun t : ℝ => (γ t, (0 : ℝ)))) 0
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      mfderiv CylinderI Sec05RestI3 diagProjection (q, (0 : ℝ)) (v, 0)
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_centralSlice_curve q v γ hγ hγ0 hγv, hγ0]
    rfl
  rw [hvel, hγ'0] at horth'
  exact horth'

/-- A nonvanishing normal field on the central `ℝP²` of the diagonal quotient has nonzero inner
product with the lifted axial vector `diagAxis q` at every `q ∈ S²`. -/
private lemma diagCentral_normal_axis_ne_zero
    (n : (x : DiagCarrier) → TangentSpace Sec05RestI3 x)
    (hn_ne : ∀ x ∈ diagCentral, n x ≠ 0)
    (hn_orth : ∀ (γ : ℝ → DiagCarrier) (t : ℝ), ContMDiff 𝓘(ℝ, ℝ) Sec05RestI3 ∞ γ →
      (∀ s : ℝ, γ s ∈ diagCentral) →
      diagCarrierMetric.inner (γ t) (n (γ t))
        (mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)) = 0)
    (q : SphereTwo) :
    diagCarrierMetric.inner (diagProjection (q, (0 : ℝ)))
      (n (diagProjection (q, (0 : ℝ)))) (diagAxis q) ≠ 0 := by
  intro hq
  let x : DiagCarrier := diagProjection (q, (0 : ℝ))
  have hxmem : x ∈ diagCentral := by
    refine ⟨sphereProj q, ?_⟩
    simp only [diagSliceQuot, diagProjection, projectiveSlice_proj, x]
    rfl
  let A : TangentSpace CylinderI (q, (0 : ℝ)) ≃L[ℝ] TangentSpace Sec05RestI3 x :=
    diagMfderivEquiv q
  let e : TangentSpace CylinderI (q, (0 : ℝ)) ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    tangentSpaceModelContinuousLinearEquiv (I := CylinderI) (q, (0 : ℝ))
  let ax : TangentSpace CylinderI (q, (0 : ℝ)) :=
    e.symm ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
  have hA : A ax = diagAxis q := rfl
  let w : TangentSpace Sec05RestI3 x := n x
  let z : TangentSpace CylinderI (q, (0 : ℝ)) := A.symm w
  have hz : A z = w := A.apply_symm_apply w
  let z1 : EuclideanSpace ℝ (Fin 2) := (e z).1
  let z2 : ℝ := (e z).2
  have hz_eq : z = e.symm ((z1, (0 : ℝ)) + z2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := by
    have hze : e z = (z1, z2) := rfl
    calc z = e.symm (e z) := (e.symm_apply_apply z).symm
      _ = e.symm ((z1, (0 : ℝ)) + z2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) := by
        rw [hze]
        congr 1
        ext <;> simp
  have hz_split : z = e.symm (z1, (0 : ℝ)) + z2 • ax := by
    rw [hz_eq, map_add, map_smul]
  have hz1 : A (e.symm (z1, (0 : ℝ))) =
      mfderiv CylinderI Sec05RestI3 diagProjection (q, (0 : ℝ)) (z1, 0) := rfl
  have hself : diagCarrierMetric.inner x (n x) (n x) = 0 := by
    change diagCarrierMetric.inner x (n x) w = 0
    rw [← hz, hz_split, map_add, map_smul, hz1, hA]
    rw [map_add, map_smul, diagCentral_normal_orth_slice n hn_orth q z1, hq]
    simp
  have hpos := diagCarrierMetric.pos x (n x) (hn_ne x hxmem)
  linarith

/-- **The one-sided projective-plane separation case.**  On the diagonal quotient
`(S² × ℝ) / ((ω, s) ↦ (-ω, -s))` with its descended product metric, the central projective
plane `diagCentral` admits no continuous nonvanishing tangent-bundle normal section: pairing
such a section with the lifted axial vector yields a continuous nowhere-vanishing odd function
on the connected sphere `S²`, contradicting the intermediate value theorem. -/
theorem not_isTwoSidedSurface_diagCentral :
    ¬ IsTwoSidedSurface (M := DiagCarrier) diagCarrierMetric diagCentral := by
  rintro ⟨n, hn_ne, hn_cont, hn_orth⟩
  let h : SphereTwo → ℝ := fun q =>
    diagCarrierMetric.inner (diagProjection (q, (0 : ℝ)))
      (n (diagProjection (q, (0 : ℝ)))) (diagAxis q)
  have hQcont : Continuous diagProjection :=
    diagCarrierDiffeomorph.continuous.comp
      cylinderDiagonalQuotientMap_isLocalDiffeomorph.contMDiff.continuous
  have hQcont2 : Continuous (fun q : SphereTwo => diagProjection (q, (0 : ℝ))) :=
    hQcont.comp (continuous_id.prodMk continuous_const)
  have hmem (q : SphereTwo) : diagProjection (q, (0 : ℝ)) ∈ diagCentral := by
    refine ⟨sphereProj q, ?_⟩
    simp only [diagSliceQuot, diagProjection, projectiveSlice_proj]
    rfl
  have hnq : Continuous (fun q : SphereTwo =>
      (⟨diagProjection (q, (0 : ℝ)), n (diagProjection (q, (0 : ℝ)))⟩ :
        TangentBundle Sec05RestI3 DiagCarrier)) :=
    continuousOn_univ.mp
      (hn_cont.comp (s := (Set.univ : Set SphereTwo)) hQcont2.continuousOn (fun q _ => hmem q))
  have hcont : Continuous h := continuous_diag_inner n hnq continuous_diagAxis
  have hodd : ∀ q : SphereTwo, h (-q) = -h q := by
    intro q
    have hbase : diagProjection (-q, (0 : ℝ)) = diagProjection (q, (0 : ℝ)) := by
      apply congrArg diagCarrierDiffeomorph
      rw [DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap_eq_iff]
      right
      rw [DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph_apply]
      ext <;> simp [DifferentialGeometry.Geometry.cylinderDiagonal]
    simp only [h]
    rw [hbase, diagAxis_neg q, map_neg]
  have hzero : ∀ q : SphereTwo, h q ≠ 0 :=
    fun q => diagCentral_normal_axis_ne_zero n hn_ne hn_orth q
  have : PreconnectedSpace SphereTwo := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      apply Module.one_lt_rank_of_one_lt_finrank
      norm_num
    exact Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
  let q₀ : SphereTwo := Classical.ofNonempty
  rcases lt_or_gt_of_ne (hzero q₀) with hneg | hpos
  · have hpos' : 0 < h (-q₀) := by rw [hodd]; linarith
    obtain ⟨q, hq⟩ := intermediate_value_univ₂ hcont continuous_const
      (le_of_lt hneg) (le_of_lt hpos')
    exact hzero q hq
  · have hneg' : h (-q₀) < 0 := by rw [hodd]; linarith
    obtain ⟨q, hq⟩ := intermediate_value_univ₂ hcont continuous_const
      (le_of_lt hneg') (le_of_lt hpos)
    exact hzero q hq

/-- The central projective plane in the diagonal quotient `(S² × ℝ)/(-ω, -s)` realizes the
`CylinderKind.diagonal` branch of `SurfaceTopology`, separating it from the two-sided
`CylinderKind.antipodal` model `surfaceTopology_rp2Carrier_antipodal`. -/
theorem surfaceTopology_diagCentral_diagonal :
    SurfaceTopology (M := DiagCarrier) diagCarrierMetric CylinderKind.diagonal diagCentral :=
  ⟨isProjectivePlaneSurface_diagCentral, not_isTwoSidedSurface_diagCentral⟩

end Sec05Diagonal


end GenericTypeI
