/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
import DifferentialGeometry.Geometry.Exponential.Radial
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative
import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Germ
import DifferentialGeometry.Geometry.Thurston.Models.HomogeneousCompleteness
import DifferentialGeometry.Tensor.Coordinates.PartialDerivative
import DifferentialGeometry.Topology.Manifold.InverseFunction
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval

/-! # Analytic dependence of pointwise composition near a constant path

An analytic function applied pointwise to a continuous path in a compact
parameter space is analytic in the sup norm near each constant path. -/

noncomputable section
open scoped Topology ENNReal
open Filter Function

namespace RicciFlowStacksProject.AnalyticFlow
universe u v w
variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def multilinearOnPaths {n : ℕ} (p : E [×n]→L[ℝ] F) :
    MultilinearMap ℝ (fun _ : Fin n => C(K, E)) C(K, F) where
  toFun m := ⟨fun t => p (fun i => m i t),
    p.cont.comp (continuous_pi fun i => (m i).continuous)⟩
  map_update_add' m i a b := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
    have ev (c : C(K, E)) : (fun j => (update m i c j) t) =
        update (fun j => m j t) i (c t) := by
      funext j
      by_cases h : j = i <;> simp [h, update]
    rw [ev, ev, ev]
    exact p.map_update_add _ _ _ _
  map_update_smul' m i c a := by
    ext t
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply]
    have ev (a : C(K, E)) : (fun j => (update m i a j) t) =
        update (fun j => m j t) i (a t) := by
      funext j
      by_cases h : j = i <;> simp [h, update]
    rw [ev, ev]
    exact p.map_update_smul _ _ _ _

private theorem path_bound {n : ℕ} (p : E [×n]→L[ℝ] F) (m : Fin n → C(K, E)) :
    ‖multilinearOnPaths p m‖ ≤ ‖p‖ * ∏ i, ‖m i‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  exact p.le_opNorm_mul_prod_of_le (fun i => (m i).norm_coe_le_norm t)

/-- Evaluate each multilinear coefficient pointwise on continuous paths. -/
def liftCoefficient {n : ℕ} (p : E [×n]→L[ℝ] F) : C(K, E) [×n]→L[ℝ] C(K, F) :=
  (multilinearOnPaths (K := K) p).mkContinuous ‖p‖ (path_bound (K := K) p)

/-- Lifting to the space of paths does not increase any coefficient norm. -/
theorem liftCoefficient_norm {n : ℕ} (p : E [×n]→L[ℝ] F) :
    ‖liftCoefficient (K := K) p‖ ≤ ‖p‖ :=
  (multilinearOnPaths (K := K) p).mkContinuous_norm_le (norm_nonneg _) (path_bound (K := K) p)

/-- Composition with an analytic map is analytic in the sup norm near a
constant path. The lifted power series has at least the original radius. -/
theorem analytic_composition_on_paths [CompleteSpace F] (f : C(E, F)) {x : E}
    (analytic : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun c : C(K, E) => f.comp c) (ContinuousMap.const K x) := by
  obtain ⟨p, r, hp⟩ := analytic
  let q : FormalMultilinearSeries ℝ C(K, E) C(K, F) := fun n => liftCoefficient (p n)
  have radius : p.radius ≤ q.radius :=
    FormalMultilinearSeries.radius_le_of_le (fun n => liftCoefficient_norm (p n))
  refine ⟨q, r, hp.r_le.trans radius, hp.r_pos, ?_⟩
  intro v hv
  have sum := q.summable (hv.trans_le (hp.r_le.trans radius))
  apply (sum.hasSum_iff).2
  ext t
  have eval := (ContinuousMap.evalCLM ℝ t : C(K, F) →L[ℝ] F).hasSum sum.hasSum
  have ht : v t ∈ Metric.eball (0 : E) r := by
    rw [mem_eball_zero_iff] at hv ⊢
    exact (enorm_le_iff_norm_le.mpr (v.norm_coe_le_norm t)).trans_lt hv
  exact eval.unique (hp.hasSum ht)
end RicciFlowStacksProject.AnalyticFlow
end

/-! # The bounded primitive operator on a unit time interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology unitInterval Interval
namespace RicciFlowStacksProject.AnalyticFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Extend the velocity by its endpoint values outside the interval. -/
def prolong (c : C(I, E)) : C(ℝ, E) := c.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
@[simp] theorem prolong_at (c : C(I, E)) (t : I) : prolong c t = c t := by
  simp [prolong, Set.projIcc_of_mem]

private def primitiveLinear : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun c := ⟨fun t => ∫ s in (0 : ℝ)..t.1, prolong c s,
    (intervalIntegral.continuous_primitive
      (fun _ _ => (prolong c).continuous.intervalIntegrable ..) 0).comp continuous_subtype_val⟩
  map_add' c d := by
    ext t
    exact intervalIntegral.integral_add ((prolong c).continuous.intervalIntegrable ..)
      ((prolong d).continuous.intervalIntegrable ..)
  map_smul' k c := by
    ext t
    exact intervalIntegral.integral_smul k (fun s => prolong c s)

omit [CompleteSpace E] in
private theorem primitive_bound (c : C(I, E)) : ‖primitiveLinear c‖ ≤ 1 * ‖c‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
    (f := fun s => prolong c s) (fun s _ => c.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one s))
  simp only [sub_zero, abs_of_nonneg t.2.1, one_mul] at bound ⊢
  exact bound.trans (mul_le_of_le_one_right (norm_nonneg _) t.2.2)

/-- Integrate a continuous path from 0 to t. In the sup norm this is a
continuous linear map of operator norm at most one. -/
def primitive : C(I, E) →L[ℝ] C(I, E) := primitiveLinear.mkContinuous 1 primitive_bound

omit [CompleteSpace E] in
theorem primitive_norm : ‖primitive (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [CompleteSpace E] in
@[simp] theorem primitive_zero_time (c : C(I, E)) : primitive c 0 = 0 := by
  change (∫ s in (0 : ℝ)..0, prolong c s) = _
  simp

/-- The integral equation differentiates to the differential equation at every
interior time. -/
theorem primitive_derivative (c : C(I, E)) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (prolong (primitive c)) (prolong c t) t := by
  have he : (fun s : ℝ => prolong (primitive c) s) =ᶠ[𝓝 t]
      (fun s => ∫ r in (0 : ℝ)..s, prolong c r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    change primitive c (Set.projIcc 0 1 zero_le_one s) = _
    rw [Set.projIcc_of_mem _ ⟨hs.1.le, hs.2.le⟩]
    rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  exact intervalIntegral.integral_hasDerivAt_right ((prolong c).continuous.intervalIntegrable ..)
    (prolong c).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (prolong c).continuous.continuousAt

/-- At the initial endpoint the fundamental theorem gives the right derivative.
This is the derivative needed for uniqueness of the initial value problem. -/
theorem primitive_right_derivative (c : C(I, E)) {t : ℝ} (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt (prolong (primitive c)) (prolong c t) (Ici t) t := by
  have he : (fun s : ℝ => prolong (primitive c) s) =ᶠ[𝓝[Ici t] t]
      (fun s => ∫ r in (0 : ℝ)..s, prolong c r) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht.2)] with s hs hs'
    change primitive c (Set.projIcc 0 1 zero_le_one s) = _
    rw [Set.projIcc_of_mem _ ⟨ht.1.trans hs, hs'.le⟩]
    rfl
  apply HasDerivWithinAt.congr_of_eventuallyEq_of_mem _ he (le_refl t)
  exact (intervalIntegral.integral_hasDerivAt_right ((prolong c).continuous.intervalIntegrable ..)
    (prolong c).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (prolong c).continuous.continuousAt).hasDerivWithinAt

end RicciFlowStacksProject.AnalyticFlow
end

/-!
# Analytic dependence for a second order equation at a resting trajectory

The parameter is initial position and velocity. The unknown is a continuous
acceleration path. Integrating it once and twice recovers velocity and position.
At a constant geodesic the acceleration and its derivative vanish, making the
partial derivative of the residual in the acceleration variable the identity. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff unitInterval
namespace RicciFlowStacksProject.AnalyticFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private abbrev Inputs (E : Type*) [TopologicalSpace E] := (E × E) × C(I, E)

/-- Pointwise pairing of two paths, as one bounded linear operator. -/
private def pairPaths : C(I, E) × C(I, E) →L[ℝ] C(I, E × E) :=
  let L : C(I, E) × C(I, E) →ₗ[ℝ] C(I, E × E) :=
    { toFun := fun z => z.1.prodMk z.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.mkContinuous 1 (fun z => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    exact max_le_max (z.1.norm_coe_le_norm t) (z.2.norm_coe_le_norm t))

/-- Initial velocity plus the integral of acceleration. -/
private def velocityPath : Inputs E →L[ℝ] C(I, E) :=
  (ContinuousLinearMap.const ℝ I).comp
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) C(I, E))) +
  primitive.comp (ContinuousLinearMap.snd ℝ (E × E) C(I, E))

/-- Initial position plus the integral of velocity. -/
private def positionPath : Inputs E →L[ℝ] C(I, E) :=
  (ContinuousLinearMap.const ℝ I).comp
    ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) C(I, E))) +
  primitive.comp velocityPath

private def phasePath : Inputs E →L[ℝ] C(I, E × E) :=
  pairPaths.comp (positionPath.prod velocityPath)

omit [CompleteSpace E] in
private theorem phase_at_rest (a : E) :
    phasePath ((a, 0), 0) = ContinuousMap.const I (a, 0) := by
  ext t <;> simp [phasePath, pairPaths, positionPath, velocityPath] <;> rfl

private theorem same_zero_derivative_on_paths {D R : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [CompleteSpace R] (F : C(D, R)) {a : D} (analytic : AnalyticAt ℝ F a)
    (zero : HasFDerivAt F (0 : D →L[ℝ] R) a) :
    HasFDerivAt (fun φ : C(I, D) => F.comp φ) (0 : C(I, D) →L[ℝ] C(I, R))
      (ContinuousMap.const I a) := by
  let N (φ : C(I, D)) := F.comp φ
  let c := ContinuousMap.const I a
  have hN : DifferentiableAt ℝ N c := (analytic_composition_on_paths F analytic).differentiableAt
  convert hN.hasFDerivAt using 1
  ext v t
  let ev := (ContinuousMap.evalCLM ℝ t : C(I, R) →L[ℝ] R)
  let input := (ContinuousMap.evalCLM ℝ t : C(I, D) →L[ℝ] D)
  have left := ev.hasFDerivAt.comp c hN.hasFDerivAt
  have right := zero.comp c input.hasFDerivAt
  have eq := left.unique right
  exact (congrArg (fun A : C(I, D) →L[ℝ] R => A v) eq).symm

/-- For an analytic acceleration field F vanishing to first order at (a,0),
there is an analytic choice of acceleration paths for all nearby initial data.
They solve the given second-order equation on the whole unit interval. -/
theorem analytic_acceleration_paths (F : C(E × E, E)) (a : E)
    (analytic : AnalyticAt ℝ F (a, 0)) (rest : F (a, 0) = 0)
    (zero : HasFDerivAt F (0 : E × E →L[ℝ] E) (a, 0)) :
    ∃ A : E × E → C(I, E), AnalyticAt ℝ A (a, 0) ∧ A (a, 0) = 0 ∧
      ∀ᶠ z in 𝓝 (a, (0 : E)), ∀ t : I,
        A z t = F (z.1 + primitive (ContinuousMap.const I z.2 + primitive (A z)) t,
          z.2 + primitive (A z) t) := by
  let u : Inputs E := ((a, 0), 0)
  let N (φ : C(I, E × E)) := F.comp φ
  let residual (z : Inputs E) : C(I, E) := z.2 - N (phasePath z)
  have hN : AnalyticAt ℝ N (phasePath u) :=
    phase_at_rest a ▸ analytic_composition_on_paths F analytic
  have hR : AnalyticAt ℝ residual u :=
    (ContinuousLinearMap.snd ℝ (E × E) C(I, E)).analyticAt u |>.sub
      (hN.comp (phasePath.analyticAt u))
  have dz : HasFDerivAt N (0 : C(I, E × E) →L[ℝ] C(I, E)) (phasePath u) := phase_at_rest a ▸
    same_zero_derivative_on_paths F analytic zero
  let snd := ContinuousLinearMap.snd ℝ (E × E) C(I, E)
  have dr : HasFDerivAt residual snd u := by
    have hp : HasFDerivAt (phasePath (E := E)) phasePath u := (phasePath (E := E)).hasFDerivAt
    have h := (snd.hasFDerivAt (x := u)).sub (dz.comp u hp)
    convert h using 1 <;> simp [residual, snd]
    rfl
  have invert :
      (fderiv ℝ residual u ∘L ContinuousLinearMap.inr ℝ (E × E) C(I, E)).IsInvertible := by
    rw [dr.fderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let hω : ContDiffAt ℝ ω residual u := hR.contDiffAt
  let A := hω.implicitFunction (by simp) invert
  refine ⟨A, (hω.contDiffAt_implicitFunction (by simp) invert).analyticAt,
    hω.implicitFunction_apply_self (by simp) invert, ?_⟩
  have residual_zero : residual u = 0 := by
    change (0 : C(I, E)) - F.comp (phasePath ((a, 0), 0)) = 0
    rw [phase_at_rest]
    ext t
    simp [rest]
  filter_upwards [hω.eventually_apply_implicitFunction (by simp) invert] with z hz
  rw [residual_zero] at hz
  have eq := sub_eq_zero.mp hz
  exact fun t => congrArg (fun φ : C(I, E) => φ t) eq

/-- The endpoint at t=1 depends analytically on initial position and velocity.
The returned paths also start at the prescribed position and velocity. -/
theorem analytic_endpoint (F : C(E × E, E)) (a : E)
    (analytic : AnalyticAt ℝ F (a, 0)) (rest : F (a, 0) = 0)
    (zero : HasFDerivAt F (0 : E × E →L[ℝ] E) (a, 0)) :
    ∃ q v : E × E → C(I, E), AnalyticAt ℝ (fun z => q z 1) (a, 0) ∧
      ∀ᶠ z in 𝓝 (a, (0 : E)), q z 0 = z.1 ∧ v z 0 = z.2 ∧
        ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (prolong (q z)) (prolong (v z) t) (Ici t) t ∧
          HasDerivWithinAt (prolong (v z)) (F (prolong (q z) t, prolong (v z) t)) (Ici t) t := by
  obtain ⟨A, hA, _, hsolve⟩ := analytic_acceleration_paths F a analytic rest zero
  let q (z : E × E) := positionPath (z, A z)
  let v (z : E × E) := velocityPath (z, A z)
  refine ⟨q, v, (ContinuousMap.evalCLM ℝ (1 : I) : C(I, E) →L[ℝ] E).analyticAt _
    |>.comp ((positionPath (E := E)).analyticAt _ |>.comp (analyticAt_id.prod hA)), ?_⟩
  filter_upwards [hsolve] with z eq
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · simp [q, positionPath]
  · simp [v, velocityPath]
  have deriv (c : E) (f : C(I, E)) :
      HasDerivWithinAt (prolong (ContinuousMap.const I c + primitive f))
        (prolong f t) (Ici t) t := by
    exact (primitive_right_derivative f ht).const_add c
  refine ⟨deriv z.1 (v z), ?_⟩
  have h := deriv z.2 (A z)
  let s : I := ⟨t, ht.1, ht.2.le⟩
  have e : prolong (A z) t = F (prolong (q z) t, prolong (v z) t) := by
    change prolong (A z) s = F (prolong (q z) s, prolong (v z) s)
    simp only [prolong_at]
    exact eq s
  exact e ▸ h

end RicciFlowStacksProject.AnalyticFlow
end

/-! # Identifying the analytic endpoint with a supplied geometric solution -/
noncomputable section
open Set Filter
open scoped Topology ContDiff unitInterval
namespace RicciFlowStacksProject.AnalyticFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two trajectories of a continuously differentiable field agree on the
whole compact time interval once their initial values agree. -/
theorem same_trajectory {V : E → E} (smooth : ContDiff ℝ 1 V) {f g : ℝ → E}
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (hf : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (V (f t)) (Ici t) t)
    (hg : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g (V (g t)) (Ici t) t)
    (initial : f 0 = g 0) : EqOn f g (Icc 0 1) := by
  let S := f '' Icc 0 1 ∪ g '' Icc 0 1
  have compact : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have loc : LocallyLipschitzOn S V := by
    intro x _
    obtain ⟨K, U, hu, hL⟩ := smooth.locallyLipschitz x
    exact ⟨K, U, nhdsWithin_le_nhds hu, hL⟩
  obtain ⟨K, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact loc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => S)
    (fun _ _ => hL) cf hf (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    cg hg (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) initial

/-- Suppose a given endpoint is realized for each small initial velocity by a
solution of the same second-order equation. Uniqueness identifies it with the
analytic endpoint constructed by the implicit function theorem. -/
theorem analytic_geometric_endpoint [CompleteSpace E] (F : C(E × E, E)) (a : E)
    (allAnalytic : ∀ z, AnalyticAt ℝ F z) (rest : F (a, 0) = 0)
    (zero : HasFDerivAt F (0 : E × E →L[ℝ] E) (a, 0)) (endpoint : E → E)
    (geometric : ∀ᶠ u in 𝓝 (0 : E), ∃ g : ℝ → E × E, ContinuousOn g (Icc 0 1) ∧
      g 0 = (a, u) ∧ (g 1).1 = endpoint u ∧ ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivWithinAt g ((g t).2, F (g t)) (Ici t) t) : AnalyticAt ℝ endpoint 0 := by
  obtain ⟨q, v, hq, hsolve⟩ := analytic_endpoint F a (allAnalytic _) rest zero
  have init : Tendsto (fun u : E => (a, u)) (𝓝 0) (𝓝 (a, 0)) :=
    continuousAt_const.prodMk continuousAt_id
  have eq : endpoint =ᶠ[𝓝 0] (fun u => q (a,u) 1) := by
    filter_upwards [geometric, init.eventually hsolve] with u geo sol
    obtain ⟨g, cg, start, last, derivative⟩ := geo
    obtain ⟨q0, v0, ode⟩ := sol
    let f (t : ℝ) := (prolong (q (a,u)) t, prolong (v (a,u)) t)
    let V (z : E × E) := (z.2, F z)
    have smooth : ContDiff ℝ 1 V := by
      rw [contDiff_iff_contDiffAt]
      intro z
      exact (analyticAt_snd.prod (allAnalytic z)).contDiffAt
    have same : EqOn f g (Icc 0 1) := by
      apply same_trajectory smooth
      · exact ((prolong (q (a,u))).continuous.prodMk (prolong (v (a,u))).continuous).continuousOn
      · exact cg
      · exact fun t ht => (ode t ht).1.prodMk (ode t ht).2
      · exact derivative
      · rw [start]
        exact Prod.ext ((prolong_at (q (a,u)) 0).trans q0) ((prolong_at (v (a,u)) 0).trans v0)
    exact last.symm.trans ((congrArg Prod.fst (same (show (1 : ℝ) ∈ Icc 0 1 by simp))).symm.trans
      (prolong_at (q (a,u)) 1))
  exact (hq.comp (analyticAt_const.prod analyticAt_id)).congr eq.symm
end RicciFlowStacksProject.AnalyticFlow
end

/-! # Analytic continuation of the metric identity in five Thurston models -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry Filter GC.Geometry Set
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- The coordinate coframes are analytic in both the base point and the
tangent vector, for each of the five global coordinate models. -/
theorem coframe_analytic (k : CoordinateModel) {p v : E → E} {a : E}
    (hp : AnalyticAt ℝ p a) (hv : AnalyticAt ℝ v a) (i : Fin 3) :
    AnalyticAt ℝ (fun x => coordinateCoframe k (p x) (v x) i) a := by
  have P (j : Fin 3) : AnalyticAt ℝ (fun x => p x j) a :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).analyticAt _).comp hp
  have V (j : Fin 3) : AnalyticAt ℝ (fun x => v x j) a :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).analyticAt _).comp hv
  cases k <;> fin_cases i <;> dsimp [coordinateCoframe] <;> first
    | exact V _
    | exact ((P _).neg.rexp.mul (V _))
    | exact ((P _).rexp.mul (V _))
    | exact (V _).add ((P _).neg.rexp.mul (V _))
    | exact (V _).sub ((P _).mul (V _))

/-- Evaluate the actual model metric on any two analytic vector fields along
an analytic map. -/
theorem coordinate_metric_analytic (k : CoordinateModel) {f v w : E → E} {a : E}
    (hf : AnalyticAt ℝ f a) (hv : AnalyticAt ℝ v a) (hw : AnalyticAt ℝ w a) :
    AnalyticAt ℝ (fun x => (coordinateModelMetric k).inner (f x) (v x) (w x)) a := by
  simp only [coordinateModelMetric_inner, coordinateInner]
  exact Finset.analyticAt_fun_sum _ (fun i _ => (coframe_analytic k hf hv i).mul
    (coframe_analytic k hf hw i))

/-- The original and pulled-back metric coefficients are real analytic. An
isometry identity on a neighborhood of a single point therefore holds on the
entire connected coordinate domain. -/
theorem metric_identity_extends (k : CoordinateModel) {f : E → E} {U : Set E}
    (analytic : AnalyticOnNhd ℝ f U) (connected : IsPreconnected U) {a : E} (ha : a ∈ U)
    (initial : ∀ᶠ x in 𝓝 a, ∀ v w : E, (coordinateModelMetric k).inner (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w) :
    ∀ x ∈ U, ∀ v w : E, (coordinateModelMetric k).inner (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w := by
  intro x hx v w
  have deriv (y : E) (hy : y ∈ U) (z : E) : AnalyticAt ℝ (fun t => fderiv ℝ f t z) y :=
    ((ContinuousLinearMap.apply ℝ E z).analyticAt _).comp (analytic y hy).fderiv
  have left := fun y hy => coordinate_metric_analytic k (analytic y hy) (deriv y hy v)
    (deriv y hy w)
  have right : AnalyticOnNhd ℝ (fun t : E => (coordinateModelMetric k).inner t v w) U :=
    fun _ _ => coordinate_metric_analytic k analyticAt_id analyticAt_const analyticAt_const
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq left right connected ha
    (initial.mono fun _ ht => ht v w) hx

/-- Positivity now makes the extended derivative injective, and the equal
dimensions make it invertible. Thus the analytic continuation is still a local
diffeomorphism preserving the whole model metric. -/
theorem continued_local_isometry (k : CoordinateModel) {f : E → E} {U : Set E}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℝ f U) (connected : IsPreconnected U)
    {a : E} (ha : a ∈ U) (initial : ∀ᶠ x in 𝓝 a, ∀ v w : E,
      (coordinateModelMetric k).inner (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        (coordinateModelMetric k).inner x v w) :
    ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧
      ∀ v w : E, (coordinateModelMetric k).inner (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        (coordinateModelMetric k).inner x v w := by
  have metric := metric_identity_extends k analytic connected ha initial
  have invert (y : E) (hy : y ∈ U) : (fderiv ℝ f y).IsInvertible := by
    have inj : Function.Injective (fderiv ℝ f y) := by
      apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (fderiv ℝ f y).toLinearMap)
      rw [LinearMap.ker_eq_bot']
      intro v hv
      by_contra ne
      have eq := metric y hy v v
      change fderiv ℝ f y v = 0 at hv
      rw [hv, coordinateModelMetric_inner, coordinateModelMetric_inner] at eq
      have zero : coordinateInner k (f y) 0 0 = 0 := by
        simp [coordinateInner, coordinateCoframe_zero]
      rw [zero] at eq
      exact (ne_of_gt (coordinateInner_pos k y v ne)) eq.symm
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f y)
      (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective (f := (fderiv ℝ f y).toLinearMap)).mp inj)), rfl⟩
  intro x hx
  refine ⟨?_, metric x hx⟩
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    openU hx
  · intro y hy
    exact (analytic y hy).contDiffAt.contMDiffAt.contMDiffWithinAt
  · simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] using invert x hx

end RicciFlowStacksProject.ModelContinuation
end

/-! # The geodesic equations of the five global-coordinate Thurston metrics -/
noncomputable section
open DifferentialGeometry GC.Geometry Filter Set Bundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates
local notation "ι" => Fin (Module.finrank ℝ ModelCoordinates)

/-- The coordinate Gram matrix in the native geodesic equation has analytic entries. -/
theorem gram_analytic (k : CoordinateModel) (a x : E) (i j : ι) :
    AnalyticAt ℝ (fun y : E => chartGramMatrix (coordinateModelMetric k) a y i j) x := by
  have basis (y : E) (l : ι) : chartBasisVecFiber (I := 𝓡 3) a l y = chartModelBasis E l := by
    change (trivializationAt E (TangentSpace (𝓡 3)) a).symmL ℝ y _ = _
    rw [TangentBundle.symmL_model_space]
    rfl
  simp_rw [chartGramMatrix_apply, basis]
  exact coordinate_metric_analytic k analyticAt_id analyticAt_const analyticAt_const

private theorem det_analytic {D n : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype n] [DecidableEq n] {M : D → Matrix n n ℝ} {a : D}
    (h : ∀ i j, AnalyticAt ℝ (fun x => M x i j) a) :
    AnalyticAt ℝ (fun x => (M x).det) a := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ (fun i _ => h (σ i) i)))

private theorem inverse_analytic {D n : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fintype n] [DecidableEq n] {M : D → Matrix n n ℝ} {a : D}
    (h : ∀ i j, AnalyticAt ℝ (fun x => M x i j) a) (hd : (M a).det ≠ 0) (i j : n) :
    AnalyticAt ℝ (fun x => (M x)⁻¹ i j) a := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ((det_analytic h).inv hd).mul
  apply det_analytic
  intro r c
  by_cases eq : r = j
  · subst r
    simp only [Matrix.updateRow_self]
    apply analyticAt_const
  · simpa only [Matrix.updateRow_ne eq] using h r c

/-- The connection coefficients are analytic. The inverse Gram matrix is
analytic because its determinant is positive at the observation point. -/
theorem christoffel_analytic (k : CoordinateModel) (a x : E) (i j l : ι) :
    AnalyticAt ℝ (chartChristoffel (coordinateModelMetric k) a i j l) x := by
  let g := coordinateModelMetric k
  have hx : x ∈ (trivializationAt E (TangentSpace (𝓡 3)) a).baseSet := Set.mem_univ x
  have nonzero := (chartGramMatrix_posDef g a hx).det_pos.ne'
  have H (m n : ι) : AnalyticAt ℝ (chartGramOnE g a m n) x := by
    exact gram_analytic k a x m n
  have deriv (r m n : ι) : AnalyticAt ℝ (partialDeriv r (chartGramOnE g a m n)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E r)).analyticAt _).comp (H m n).fderiv
  unfold chartChristoffel
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro r _
  apply AnalyticAt.mul
  · exact inverse_analytic (gram_analytic k a x) nonzero l r
  · exact ((deriv i r j).add (deriv j r i)).sub (deriv r i j)

/-- The actual acceleration in the geodesic equation, in the single global chart. -/
def coordinateAcceleration (k : CoordinateModel) (z : E × E) : E :=
  -chartChristoffelContraction (coordinateModelMetric k) 0 z.2 z.2 z.1

/-- The native acceleration is real analytic in position and velocity. -/
theorem acceleration_analytic (k : CoordinateModel) (z : E × E) :
    AnalyticAt ℝ (coordinateAcceleration k) z := by
  unfold coordinateAcceleration
  apply AnalyticAt.neg
  simp_rw [chartChristoffelContraction_def]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply AnalyticAt.fun_smul _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  have coord (r : ι) : AnalyticAt ℝ (fun y : E × E => chartCoord r y.2) z :=
    (((chartModelBasis E).coord r).toContinuousLinearMap.analyticAt _).comp analyticAt_snd
  exact (((christoffel_analytic k 0 z.1 i j l).comp analyticAt_fst).mul (coord i)).mul (coord j)

/-- Quadratic dependence on velocity makes both the acceleration and its
whole first derivative vanish at a resting state. -/
theorem resting_acceleration (k : CoordinateModel) (a : E) :
    coordinateAcceleration k (a, 0) = 0 ∧
      HasFDerivAt (coordinateAcceleration k) (0 : E × E →L[ℝ] E) (a, 0) := by
  let F := coordinateAcceleration k
  have rest : F (a, 0) = 0 := by
    simp only [F, coordinateAcceleration, chartChristoffelContraction_zero_left, neg_zero]
  refine ⟨rest, ?_⟩
  have D := (acceleration_analytic k (a, 0)).differentiableAt.hasFDerivAt
  suffices h : fderiv ℝ F (a, 0) = 0 by
    exact h ▸ D
  apply ContinuousLinearMap.ext
  intro u
  let q (s : ℝ) := a + s • u.1
  have dq : HasDerivAt q u.1 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const u.1).const_add a
  have dv : HasDerivAt (fun s : ℝ => s • u.2) u.2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u.2
  let c (s : ℝ) := (q s, s • u.2)
  have dc : HasDerivAt c u 0 := dq.prodMk dv
  have c0 : c 0 = (a,0) := by simp [c,q]
  have hleft : HasDerivAt (fun s => F (c s)) (fderiv ℝ F (a,0) u) 0 :=
    by
      have h : HasFDerivAt F (fderiv ℝ F (a,0)) (c 0) := by rw [c0]; exact D
      exact h.comp_hasDerivAt 0 dc
  have dr : DifferentiableAt ℝ (fun s : ℝ => F (q s, u.2)) 0 :=
    (acceleration_analytic k _).differentiableAt.comp 0
      (dq.differentiableAt.prodMk (differentiableAt_const _))
  have ds : HasDerivAt (fun s : ℝ => s*s) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
    change HasDerivAt (fun s : ℝ => s*s) (1*0+0*1) 0 at h
    simpa only [mul_zero,zero_mul,add_zero] using h
  have hright := ds.smul dr.hasDerivAt
  have eq (s : ℝ) : F (c s) = (s*s) • F (q s, u.2) := by
    simp only [F, c, coordinateAcceleration, chartChristoffelContraction_smul_smul, smul_neg]
  have hzero : HasDerivAt (fun s => F (c s)) 0 0 := by
    simp_rw [eq]
    change HasDerivAt (fun s : ℝ => (s*s) • F (q s, u.2))
      ((0*0 : ℝ) • deriv (fun s : ℝ => F (q s,u.2)) 0 + (0 : ℝ) • F (q 0,u.2)) 0 at hright
    simpa only [mul_zero, zero_smul, add_zero] using hright
  exact hleft.unique hzero

end RicciFlowStacksProject.ModelContinuation
end

/-! # Analyticity of the actual Riemannian exponential in the five coordinate models -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open scoped Manifold ContDiff Topology
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- At every center the exponential of the given Riemannian metric is analytic
near the zero tangent vector. Its defining maximal geodesic solves the same
initial value problem as the endpoint constructed in the path space. -/
theorem model_exponential_analytic (k : CoordinateModel) (a : E) :
    AnalyticAt ℝ (fun u : E => expMap (coordinateModelMetric k) a u) 0 := by
  let g := coordinateModelMetric k
  let F : C(E × E, E) := ⟨coordinateAcceleration k,
    continuous_iff_continuousAt.mpr (fun z => (acceleration_analytic k z).continuousAt)⟩
  obtain ⟨rest, zero⟩ := resting_acceleration k a
  apply AnalyticFlow.analytic_geometric_endpoint F a (acceleration_analytic k) rest zero
  obtain ⟨r, hr, properties⟩ := exists_maximalGeodesic_local_properties g a
  obtain ⟨d, hd, equation⟩ := radial_maximalGeodesic_hasGeodesicEquationAt_of_small g a
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr hd)] with u hu
  have small : ‖u‖ < min r d := by simpa only [Metric.mem_ball, dist_zero_right] using hu
  obtain ⟨s, t, hs, ht, cont, vel, _⟩ := properties (small.trans_le (min_le_left _ _))
  let γ : ℝ → E := maximalGeodesic g a u
  have data (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
      HasDerivAt γ (deriv γ l) l ∧ HasDerivAt (deriv γ) (F (γ l, deriv γ l)) l := by
    have hc : ContinuousAt γ l := cont.continuousAt <| isOpen_Ioo.mem_nhds
      ⟨hs.trans_le hl.1, hl.2.trans_lt ht⟩
    have hgeom : HasGeodesicEquationAt (I := 𝓡 3) g γ l :=
      equation (small.trans_le (min_le_right _ _)) l ⟨by linarith [hl.1], by linarith [hl.2]⟩
    have mem : γ l ∈ (chartAt E (0 : E)).source := Set.mem_univ _
    have hp := (hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt g 0 hc mem hgeom).self_of_nhds
    have hv := hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity g 0 hc mem hgeom
    exact ⟨hp, hv⟩
  have h0 : deriv γ 0 = u := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1 = u at vel
    rw [mfderiv_eq_fderiv] at vel
    change fderiv ℝ γ 0 1 = u at vel
    simpa only [fderiv_apply_one_eq_deriv] using vel
  refine ⟨fun l => (γ l, deriv γ l), ?_, ?_, rfl, ?_⟩
  · exact fun l hl => ((data l hl).1.continuousAt.prodMk
      (data l hl).2.continuousAt).continuousWithinAt
  · exact Prod.ext (maximalGeodesic_zero g a u) h0
  · exact fun l hl => ((data l (Ico_subset_Icc_self hl)).1.prodMk
      (data l (Ico_subset_Icc_self hl)).2).hasDerivWithinAt

end RicciFlowStacksProject.ModelContinuation
end

/-! # The exponential and logarithm on a single analytic normal neighborhood -/
noncomputable section
open DifferentialGeometry GC.Geometry Filter Set Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- The first variation at zero initial velocity is the identity. -/
theorem model_exponential_derivative (k : CoordinateModel) (a : E) :
    HasFDerivAt (fun v : E => expMap (coordinateModelMetric k) a v)
      (ContinuousLinearMap.id ℝ E) 0 := by
  have d := mfderiv_expMap_at_zero (coordinateModelMetric k) a
  rw [mfderiv_eq_fderiv] at d
  have hd : fderiv ℝ (fun v : E => expMap (coordinateModelMetric k) a v) 0 =
      ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext (fun v =>
        congrArg (fun L : E →L[ℝ] E => L v) d)
  exact hd ▸ (model_exponential_analytic k a).differentiableAt.hasFDerivAt

/-- The forward chart is the actual exponential on a ball of tangent vectors;
the logarithm is its analytic inverse everywhere on the chart image. -/
theorem analytic_normal_ball (k : CoordinateModel) (a : E) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph E E), 0 < r ∧ e.source = ball 0 r ∧
      (e : E → E) = expMap (coordinateModelMetric k) a ∧ e 0 = a ∧
      AnalyticOnNhd ℝ e e.source ∧ AnalyticOnNhd ℝ e.symm e.target := by
  let exp := fun v : E => expMap (coordinateModelMetric k) a v
  have analytic : AnalyticAt ℝ exp 0 := model_exponential_analytic k a
  have regular : ContDiffAt ℝ ω exp 0 := analytic.contDiffAt
  let idE := ContinuousLinearEquiv.refl ℝ E
  have diff : HasFDerivAt exp (idE : E →L[ℝ] E) 0 := model_exponential_derivative k a
  let h := regular.toOpenPartialHomeomorph exp diff (by simp)
  have zero : (0 : E) ∈ h.source := regular.mem_toOpenPartialHomeomorph_source diff (by simp)
  have inverse : AnalyticAt ℝ (h.symm : E → E) (h 0) :=
    (regular.to_localInverse diff (by simp)).analyticAt
  have good : ∀ᶠ v in 𝓝 (0 : E), v ∈ h.source ∧ AnalyticAt ℝ exp v ∧
      AnalyticAt ℝ (h.symm : E → E) (h v) := by
    filter_upwards [h.open_source.mem_nhds zero, analytic.eventually_analyticAt,
      (h.continuousAt zero).eventually inverse.eventually_analyticAt] with v hv ha hb
    exact ⟨hv, ha, hb⟩
  obtain ⟨r, hr, subset⟩ := Metric.mem_nhds_iff.mp good
  let e := h.restrOpen (ball 0 r) isOpen_ball
  have src : e.source = ball 0 r := inter_eq_right.mpr (fun x hx => (subset hx).1)
  refine ⟨r,e,hr,src,rfl,expMap_zero _ a,fun v hv => (subset (src ▸ hv)).2.1, ?_⟩
  intro x hx
  have hv : e.symm x ∈ ball 0 r := src ▸ e.map_target hx
  have hh : AnalyticAt ℝ (e.symm : E → E) (e (e.symm x)) := (subset hv).2.2
  rwa [e.right_inv hx] at hh

/-- The formula taking a tangent vector through A and exponentiating at b
is analytic on exactly the part of the chart on which both normal charts apply. -/
theorem normal_candidate_analytic {a b : OpenPartialHomeomorph E E}
    (logA : AnalyticOnNhd ℝ (a.symm : E → E) a.target)
    (expB : AnalyticOnNhd ℝ (b : E → E) b.source) (A : E →L[ℝ] E) :
    AnalyticOnNhd ℝ (fun x => b (A (a.symm x))) (a.target ∩ (A ∘ a.symm) ⁻¹' b.source) :=
  fun x hx => (expB _ hx.2).comp ((A.analyticAt _).comp (logA x hx.1))

end RicciFlowStacksProject.ModelContinuation
end

/-! # A local isometry in normal coordinates is its tangent isometry -/
noncomputable section
open DifferentialGeometry GC.Geometry Set Filter Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- The radial geodesic at a center, parametrized through its initial velocity. -/
def ray (k : CoordinateModel) (a v : E) (s : ℝ) := expMap (coordinateModelMetric k) a (s • v)

private theorem ray_start (k : CoordinateModel) (a v : E) :
    ray k a v 0 = a ∧ HasDerivAt (ray k a v) v 0 := by
  refine ⟨?_, ?_⟩
  · unfold ray
    rw [zero_smul]
    exact expMap_zero _ a
  have dv : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have de : HasFDerivAt (expMap (coordinateModelMetric k) a) (ContinuousLinearMap.id ℝ E)
      ((0 : ℝ) • v) := by rw [zero_smul]; exact model_exponential_derivative k a
  exact de.comp_hasDerivAt 0 dv

/-- Radial paths for all sufficiently small initial velocities remain in any
prescribed neighborhood of the center on the entire time interval. -/
theorem small_rays (k : CoordinateModel) (a : E) {U : Set E} (hU : U ∈ 𝓝 a) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ s ∈ Ioo (-1 : ℝ) 2,
      ray k a v s ∈ U ∧ IsGeodesicAt (coordinateModelMetric k) (ray k a v) s := by
  let g := coordinateModelMetric k
  let exp : E → E := expMap g a
  have analytic : AnalyticAt ℝ exp 0 := model_exponential_analytic k a
  have h0 : exp 0 = a := expMap_zero _ _
  have good : ∀ᶠ w in 𝓝 (0 : E), AnalyticAt ℝ exp w ∧ exp w ∈ U :=
    analytic.eventually_analyticAt.and (analytic.continuousAt (h0 ▸ hU))
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp good
  obtain ⟨d,hd,equation⟩ := radial_maximalGeodesic_hasGeodesicEquationAt_of_small g a
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min (half_pos hr) hd)] with v hv
  have small : ‖v‖ < min (r/2) d := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have stays (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 2) : s • v ∈ ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
    have bound : |s| ≤ 2 := (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩).le
    exact (mul_le_mul_of_nonneg_right bound (norm_nonneg v)).trans_lt
      (by linarith [small.trans_le (min_le_left _ _)])
  have cont : ContinuousOn (ray k a v) (Ioo (-1 : ℝ) 2) := by
    intro s hs
    have line : ContinuousAt (fun l : ℝ => l • v) s := by fun_prop
    exact ((inside (stays s hs)).1.continuousAt.comp (f := fun l : ℝ => l • v) line).continuousWithinAt
  have geo : IsGeodesicOn g (ray k a v) (Ioo (-1 : ℝ) 2) := by
    have eq : ray k a v = maximalGeodesic g a v := funext fun s => expMap_smul g a v s
    rw [eq]
    exact equation (small.trans_le (min_le_right _ _))
  exact fun s hs => ⟨(inside (stays s hs)).2,
    Geometry.isGeodesicAt_of_isGeodesicOn g (isOpen_Ioo.mem_nhds hs) geo cont⟩

private theorem geodesic_phase (k : CoordinateModel) {γ : ℝ → E} {t : ℝ}
    (h : IsGeodesicAt (coordinateModelMetric k) γ t) :
    HasDerivAt (fun s => (γ s, deriv γ s)) (deriv γ t, coordinateAcceleration k (γ t,deriv γ t)) t := by
  have eq := h.hasGeodesicEquationAt (coordinateModelMetric k)
  have ht : γ t ∈ (chartAt E (0 : E)).source := Set.mem_univ _
  have x := (hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt _ 0 h.continuousAt ht eq).self_of_nhds
  have v := hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity _ 0 h.continuousAt ht eq
  exact x.prodMk v

/-- A local isometry sends short radial geodesics to the radial geodesics
with the transported initial velocities, including their time-one endpoints. -/
theorem intertwines_exponential (k : CoordinateModel)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E E ∞) (a : E) (ha : a ∈ e.source)
    (metric : ∀ x ∈ e.source, ∀ v w : TangentSpace (𝓡 3) x,
      (coordinateModelMetric k).inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
        (mfderiv (𝓡 3) (𝓡 3) e x w) = (coordinateModelMetric k).inner x v w) :
    ∀ᶠ v in 𝓝 (0 : E), e (expMap (coordinateModelMetric k) a v) =
      expMap (coordinateModelMetric k) (e a) (fderiv ℝ (e : E → E) a v) := by
  let g := coordinateModelMetric k
  let A := fderiv ℝ (e : E → E) a
  have mapAt : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e e.source :=
    fun x => e.isLocalDiffeomorphAt _ _ _ x.2
  have src := small_rays k a (e.open_source.mem_nhds ha)
  have dst := small_rays k (e a) (show Set.univ ∈ 𝓝 (e a) from univ_mem)
  have push : Tendsto A (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using A.continuous.tendsto 0
  filter_upwards [src, push.eventually dst] with v hv hw
  let x (t : ℝ) := e (ray k a v t)
  let y := ray k (e a) (A v)
  let V (z : E × E) := (z.2, coordinateAcceleration k z)
  have regular : ContDiff ℝ 1 V := contDiff_iff_contDiffAt.mpr
    fun z => (analyticAt_snd.prod (acceleration_analytic k z)).contDiffAt
  have phases (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => (x s, deriv x s)) (V (x t, deriv x t)) t ∧
      HasDerivAt (fun s => (y s, deriv y s)) (V (y t, deriv y t)) t := by
    have ht' : t ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hs, hγ⟩ := hv t ht'
    exact ⟨geodesic_phase k (isGeodesicAt_map_of_local_isometry_on g g e.open_source mapAt
      (fun p hp v w => (metric p hp v w).symm) hs hγ), geodesic_phase k (hw t ht').2⟩
  obtain ⟨sx, dx⟩ := ray_start k a v
  obtain ⟨sy, dy⟩ := ray_start k (e a) (A v)
  have diff : HasFDerivAt (e : E → E) A a :=
    (mdifferentiableAt_iff_differentiableAt.mp (e.mdifferentiableAt (by simp) ha)).hasFDerivAt
  have start : (x 0, deriv x 0) = (y 0, deriv y 0) := by
    apply Prod.ext
    · exact (congrArg e sx).trans sy.symm
    · have h : HasFDerivAt (e : E → E) A (ray k a v 0) := by rw [sx]; exact diff
      exact (h.comp_hasDerivAt 0 dx).deriv.trans dy.deriv.symm
  have same := AnalyticFlow.same_trajectory regular
    (fun t ht => (phases t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (phases t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (phases t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (phases t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt) start
  have he := congrArg Prod.fst (same (show (1 : ℝ) ∈ Icc 0 1 by simp))
  change e (expMap g a ((1 : ℝ) • v)) = expMap g (e a) ((1 : ℝ) • A v) at he
  simpa only [one_smul] using he

end RicciFlowStacksProject.ModelContinuation
end

#print axioms RicciFlowStacksProject.AnalyticFlow.analytic_composition_on_paths
#print axioms RicciFlowStacksProject.AnalyticFlow.primitive_right_derivative
#print axioms RicciFlowStacksProject.AnalyticFlow.analytic_acceleration_paths
#print axioms RicciFlowStacksProject.AnalyticFlow.analytic_endpoint
#print axioms RicciFlowStacksProject.AnalyticFlow.same_trajectory
#print axioms RicciFlowStacksProject.AnalyticFlow.analytic_geometric_endpoint
#print axioms RicciFlowStacksProject.ModelContinuation.gram_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.christoffel_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.acceleration_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.resting_acceleration
#print axioms RicciFlowStacksProject.ModelContinuation.model_exponential_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.model_exponential_derivative
#print axioms RicciFlowStacksProject.ModelContinuation.analytic_normal_ball
#print axioms RicciFlowStacksProject.ModelContinuation.normal_candidate_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.small_rays
#print axioms RicciFlowStacksProject.ModelContinuation.intertwines_exponential
