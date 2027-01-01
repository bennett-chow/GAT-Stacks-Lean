/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.AreaBridge
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Lifting

/-!
# Spanning disks under a Riemannian covering

Lifting fixes the prescribed branch of the boundary. Projecting preserves the parametric
area of each continuous disk for the two metrics related by a local isometry.
-/

noncomputable section

open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Topology Manifold ContDiff

namespace RicciFlow.Poincare.CoveringDisk

section Lifting

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {p : M → N}

-- BEGIN READER lift_prescribed_trace
theorem lift_prescribed_trace (hp : IsCoveringMap p) (u : C(closedDisk, N))
    (γ : freeLoop M) (htrace : p ∘ γ = diskTrace u) :
    ∃! U : C(closedDisk, M), p ∘ U = u ∧ diskTrace U = γ := by
  let : LocallyPathConnectedSpace closedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let a := diskBoundary (0 : loopCircle)
  have h0 : p (γ 0) = u a := congrFun htrace 0
  obtain ⟨U, ⟨hbase, hproj⟩, hunique⟩ := hp.existsUnique_continuousMap_lifts u a (γ 0) h0
  have ht : diskTrace U = γ := by
    apply DFunLike.ext'
    apply hp.eq_of_comp_eq (diskTrace U).continuous γ.continuous _ 0 hbase
    funext θ
    exact (congrFun hproj (diskBoundary θ)).trans (congrFun htrace θ).symm
  refine ⟨U, ⟨hproj, ht⟩, ?_⟩
  rintro V ⟨hV, hVt⟩
  exact hunique V ⟨DFunLike.congr_fun hVt 0, hV⟩
-- END READER lift_prescribed_trace

end Lifting

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
  {p : M → N} (hp : IsLocalDiffeomorph I J ∞ p)
  (hmetric : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w =
    h.inner (p x) (mfderiv I J p x v) (mfderiv I J p x w))

include hp hmetric

-- BEGIN READER density_project
theorem density_project {U : ℂ → M} {z : ℂ} (hU : ContinuousAt U z) :
    riemannianAreaDensity h (p ∘ U) z = riemannianAreaDensity g U z := by
  let hx := hp (U z)
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℂ) I U z
  · have hc := mfderiv_comp z (hx.mdifferentiableAt (by simp)) hd
    have hv (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) J (p ∘ U) z v =
        mfderiv I J p (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) := by rw [hc]; rfl
    simp only [riemannianAreaDensity, tangentTwoJacobian, Function.comp_apply, hv, ← hmetric]
  · have hnd : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) J (p ∘ U) z := by
      intro hcomp
      apply hd
      have hlocal := (hx.mdifferentiableAt_localInverse (by simp)).comp z hcomp
      have he : U =ᶠ[𝓝 z] hx.localInverse ∘ (p ∘ U) :=
        hx.localInverse_eventuallyEq_left.symm.comp_tendsto hU
      exact hlocal.congr_of_eventuallyEq he
    rw [riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hd,
      riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hnd]
-- END READER density_project

-- BEGIN READER disk_area_project
theorem disk_area_project (u : C(closedDisk, M)) :
    riemannianDiskArea h (p ∘ u) = riemannianDiskArea g u := by
  unfold riemannianDiskArea riemannianArea
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z _
  exact density_project g h hp hmetric
    (u.continuous.comp diskRetraction_lipschitz.continuous).continuousAt
-- END READER disk_area_project

-- BEGIN READER width_diskArea_project
theorem width_diskArea_project (u : C(closedDisk, M)) :
    PDE.RicciFlow.Extinction.Width.diskArea h (p ∘ u) =
    PDE.RicciFlow.Extinction.Width.diskArea g u := by
  rw [PDE.RicciFlow.Extinction.Width.diskArea_eq_riemannianDiskArea,
    PDE.RicciFlow.Extinction.Width.diskArea_eq_riemannianDiskArea]
  exact disk_area_project g h hp hmetric u
-- END READER width_diskArea_project

open Bundle PDE.RicciFlow.Extinction.Width
open scoped NNReal Bundle

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T3Space M] [T3Space N]
  [PreconnectedSpace M] [PreconnectedSpace N]

omit hmetric [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
-- BEGIN READER lifted_disk_lipschitz
theorem lifted_disk_lipschitz (u : LipschitzDisk h) (U : C(closedDisk, M))
    (he : p ∘ U = u.map) :
    ∃ L : ℝ≥0, ∀ x y : closedDisk, riemannianEDistOf g (U x) (U y) ≤ L * edist x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (TangentSpace J : N → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoMetricSpace N := h.toPseudoMetricSpace
  let : IsRiemannianManifold J N := ⟨fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ := u.isLipschitz
  have hlocal : LocallyLipschitzOn univ U := by
    intro z _
    let hx := hp (U z)
    have hinv := hx.contMDiffAt_localInverse.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    obtain ⟨K, V, hV, hK⟩ := hinv.exists_lipschitzOnWith
    have hleft : ∀ᶠ w in 𝓝 z, hx.localInverse (u.map w) = U w := by
      filter_upwards [hx.localInverse_eventuallyEq_left.comp_tendsto U.continuous.continuousAt]
        with w hw
      simpa only [← he, Function.comp_apply, id_eq] using hw
    have hV' : u.map ⁻¹' V ∈ 𝓝 z := by
      apply u.map.continuous.continuousAt.preimage_mem_nhds
      simpa only [← he, Function.comp_apply] using hV
    refine ⟨K*L, {w | hx.localInverse (u.map w) = U w} ∩ u.map ⁻¹' V,
      mem_nhdsWithin_of_mem_nhds (inter_mem hleft hV'), ?_⟩
    intro x hx' y hy'
    rw [← hx'.1, ← hy'.1, ENNReal.coe_mul, mul_assoc]
    exact (hK hx'.2 hy'.2).trans (mul_le_mul' le_rfl (hL x y))
  obtain ⟨C, hC⟩ := hlocal.exists_lipschitzOnWith_of_compact isCompact_univ
  exact ⟨C, fun x y => hC (mem_univ x) (mem_univ y)⟩
-- END READER lifted_disk_lipschitz

omit [FiniteDimensional ℝ F] in
-- BEGIN READER same_competitor_areas
theorem same_competitor_areas (cov : IsCoveringMap p) (γ : freeLoop M) :
    competitorAreas g γ = competitorAreas h ((⟨p, cov.continuous⟩ : C(M, N)).comp γ) := by
  ext a
  constructor
  · rintro ⟨⟨U, ht⟩, rfl⟩
    let u := (⟨p, cov.continuous⟩ : C(M, N)).comp U.map
    have hnon (x y : M) : riemannianEDistOf h (p x) (p y) ≤ riemannianEDistOf g x y := by
      have hb := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph g h p hp
        (c := 1) (by norm_num) (fun z v => by rw [one_mul, hmetric]) x y
      simpa using hb
    obtain ⟨L, hL⟩ := U.isLipschitz
    let w : LipschitzDisk h := ⟨u, L, fun x y => (hnon _ _).trans (hL x y)⟩
    exact ⟨⟨w, fun θ => congrArg p (ht θ)⟩, width_diskArea_project g h hp hmetric U.map⟩
  · rintro ⟨⟨u, ht⟩, rfl⟩
    have trace : p ∘ γ = diskTrace u.map := funext fun θ => (ht θ).symm
    obtain ⟨U, ⟨hU, hUt⟩, _⟩ := lift_prescribed_trace cov u.map γ trace
    let w : LipschitzDisk g := ⟨U, lifted_disk_lipschitz g h hp u U hU⟩
    refine ⟨⟨w, fun θ => DFunLike.congr_fun hUt θ⟩, ?_⟩
    change diskArea g U = diskArea h u.map
    rw [← hU]
    exact (width_diskArea_project g h hp hmetric U).symm
-- END READER same_competitor_areas

omit [FiniteDimensional ℝ F] in
-- BEGIN READER least_area_of_lift
theorem least_area_of_lift (cov : IsCoveringMap p) (γ : freeLoop M)
    (hc : PDE.RicciFlow.Surgery.Topology.IsContractibleLoop γ) (hl : IsLipschitzLoop g γ)
    (hc' : PDE.RicciFlow.Surgery.Topology.IsContractibleLoop
      ((⟨p, cov.continuous⟩ : C(M, N)).comp γ))
    (hl' : IsLipschitzLoop h ((⟨p, cov.continuous⟩ : C(M, N)).comp γ)) :
    leastArea g γ hc hl = leastArea h ((⟨p, cov.continuous⟩ : C(M, N)).comp γ) hc' hl' := by
  exact congrArg sInf (same_competitor_areas g h hp hmetric cov γ)
-- END READER least_area_of_lift

end RicciFlow.Poincare.CoveringDisk

#print axioms RicciFlow.Poincare.CoveringDisk.lift_prescribed_trace
#print axioms RicciFlow.Poincare.CoveringDisk.density_project
#print axioms RicciFlow.Poincare.CoveringDisk.disk_area_project
#print axioms RicciFlow.Poincare.CoveringDisk.width_diskArea_project
#print axioms RicciFlow.Poincare.CoveringDisk.lifted_disk_lipschitz
#print axioms RicciFlow.Poincare.CoveringDisk.same_competitor_areas
#print axioms RicciFlow.Poincare.CoveringDisk.least_area_of_lift
