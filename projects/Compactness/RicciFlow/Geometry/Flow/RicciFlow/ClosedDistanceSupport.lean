/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Distance.RicciMetricGerm
import RicciFlow.Geometry.Metric.Family.DistanceContinuity
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion

/-!
# Distance upper support on a closed Ricci-flow time slab

Metric coefficients extend smoothly, but the flow equation is asserted only on
the original nontrivial slab. Within-interval derivative uniqueness transfers
the equation to the extension at both endpoints. The resulting support is for
the original metrics and is valid from within the slab.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
/-- Smooth metric coefficients extend across the slab endpoints and retain the Ricci
equation at every point of the slab; no equation outside the slab is asserted. -/
theorem exists_metric_germ_ricci_equation_Icc
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ → SmoothRiemannianMetric I M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : ℝ × M => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
        (Ioo (a-ε) (b+ε) ×ˢ univ) ∧
      (∀ t ∈ Icc a b, G t = S.base.metric t) ∧
      ∀ t ∈ Icc a b, ∀ p (v : TangentSpace I p),
        deriv (fun s => (G s).inner p v v) t = -2 * ricciTensor (G t) p v v := by
  obtain ⟨ε,hε,G,hG,hEq⟩ := exists_contMDiffOn_metric_family_extension a b hab.le
    S.base.metric hg
  refine ⟨ε,hε,G,hG,hEq,?_⟩
  let DG := RealTimeInterval.openInterval (a-ε) (b+ε) a ⟨by linarith,by linarith⟩
  have hGS : MetricFamilySmoothOn DG G := metricFamilySmoothOn_of_contMDiffOn DG G hG
  intro t ht p v
  have hGt : t ∈ DG.regular := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hd := (hGS.hasDerivAt_inner hGt p v v).differentiableAt
  have hw := (metricPDE_Icc S hS hslab hreg t ht p v v).congr
    (f₁ := fun s => (G s).inner p v v) (fun s hs => by rw [hEq s hs]) (by rw [hEq t ht])
  have he := hw.derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [hd.derivWithin (uniqueDiffOn_Icc hab t ht)] at he
  simpa only [hEq t ht] using he
end DifferentialGeometry.PDE.RicciFlow


namespace DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [NeZero (Module.finrank ℝ E)]
theorem exists_joint_distance_upper_support_Icc_of_ricci_le_on_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ht : t ∈ Icc a b)
    {R K : ℝ}
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s ∈ Icc a b,
        (riemannianEDistOf (I := I) (S.base.metric s) O y).toReal ≤ ρ s y) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (ρ t) y) x ∧
      (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (ρ t) x)
        (gradientFun (I := I) (S.base.metric t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) (ρ t) x := by
  obtain ⟨ε,hε,G,hG,hEq,hPDE⟩ := exists_metric_germ_ricci_equation_Icc S hS hab hslab hreg hg
  have hGt : t ∈ Ioo (a-ε) (b+ε) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨ρ,hjoint,hρx,hnonneg,hupper,htime,hsmooth,hspace,hgrad,hnorm,hbound⟩ :=
    Geometry.Riemannian.MetricFamily.exists_joint_distance_upper_support_of_ricci_le_on_ball
      G isOpen_Ioo hG hGt (hPDE t ht) (RiemannianMetricComplete.of_compact (G t))
      O hR hK (by simpa only [hEq t ht] using hRic) x
      (by simpa only [hEq t ht] using hx)
  refine ⟨ρ,hjoint,?_,hnonneg,?_,htime,hsmooth,hspace,?_,?_,?_⟩
  · simpa only [hEq t ht] using hρx
  · filter_upwards [hupper] with y hy s hs
    have hi := hy s
    rw [hEq s hs] at hi
    exact ENNReal.toReal_le_of_le_ofReal (hnonneg s y) hi
  · simpa only [hEq t ht] using hgrad
  · simpa only [hEq t ht] using hnorm
  · simpa only [hEq t ht] using hbound

theorem exists_distance_upper_support_Icc_of_ricci_le_on_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ht : t ∈ Icc a b)
    {R K : ℝ}
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (S.base.metric t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (S.base.metric t) y v v ≤
        K * (S.base.metric t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = (riemannianEDistOf (I := I) (S.base.metric t) O x).toReal ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s ∈ Icc a b,
        (riemannianEDistOf (I := I) (S.base.metric s) O y).toReal ≤ ρ s y) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (ρ t) y) x ∧
      (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (ρ t) x)
        (gradientFun (I := I) (S.base.metric t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) (ρ t) x := by
  obtain ⟨ρ, _, hrest⟩ := exists_joint_distance_upper_support_Icc_of_ricci_le_on_ball
    S hS hab hslab hreg hg ht O hR hK hRic x hx
  exact ⟨ρ, hrest⟩
end DifferentialGeometry.PDE.RicciFlow
