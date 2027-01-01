/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ParameterSlice
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Exponential.BranchEnergy
import DifferentialGeometry.Geometry.Exponential.Variation.EndpointShape

/-!
# Squared-distance calculus from an actual exponential graph

A genuine retained-base exponential graph and its radial distance identity give
the eikonal law and diagonal Hessian of actual squared distance. The fixed-slice
inverse branch reuses the shared parameter-slice producer, and its energy
identity is constructed privately. Compatibility
with a Riemannian norm is installed only for the selected complete metric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


section MetricBranch
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The extracted slice supplies the pinned inverse-branch API. Metric compatibility
is required only for this selected time, and radial distance proves actual energy equality. -/
private theorem exists_fixed_slice_branch_energy
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (hEnorm : IsMetricNorm (g t)) (p : M)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd))) :
    ∃ B : ExponentialInverseBranch (g t) hEnorm p,
      B.hom.source = {v | (t, (⟨p, v⟩ : TangentBundle I M)) ∈ Φ.source} ∧
      B.dom = {y | (t, p, y) ∈ Φ.target} ∧
      ∀ y ∈ B.dom, branchEnergy (g t) B y =
        (1 / 2 : ℝ) * (riemannianEDistOf (g t) p y).toReal ^ 2 := by
  obtain ⟨Ψ, hsrc, htgt, hΨ⟩ := exists_expMap_slice_diffeomorph_of_parameter_graph g Φ hF t p
  let B : ExponentialInverseBranch (g t) hEnorm p :=
    { hom := Ψ
      hom_eq := by
        intro v _
        change expMapIntrinsic (g t) hEnorm p
          ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm v) = Ψ.toFun v
        rw [hΨ, expMap_eq_expMapIntrinsic (g t) hEnorm]
        rfl }
  refine ⟨B, hsrc, htgt, ?_⟩
  intro y hy
  let u : TangentSpace I p := (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (B.inv y)
  have hu : (t, (⟨p, u⟩ : TangentBundle I M)) ∈ Φ.source := by
    have h := B.hom.map_target hy
    change B.inv y ∈ Ψ.source at h
    rw [hsrc] at h
    exact h
  have hexp : expMap (g t) p u = y := by
    rw [expMap_eq_expMapIntrinsic (g t) hEnorm]
    exact B.right_inv hy
  have hdist := hd (t, (⟨p, u⟩ : TangentBundle I M)) hu
  change riemannianEDistOf (g t) p (expMap (g t) p u) =
    ENNReal.ofReal (Real.sqrt ((g t).inner p u u)) at hdist
  rw [hexp] at hdist
  change (1 / 2 : ℝ) * (g t).inner p u u = _
  rw [hdist, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (metric_inner_self_nonneg (g t) p u)]

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

/-- Exact actual squared-distance identities obtained from the pinned branch-energy
laws once the genuine branch and energy equality have been constructed. -/
private theorem branch_energy_distance_identities
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hEnorm p)
    (hE : ∀ y ∈ B.dom, branchEnergy g B y =
      (1 / 2 : ℝ) * (riemannianEDistOf g p y).toReal ^ 2)
    (hzero : (0 : E) ∈ B.hom.source) :
    (∀ y ∈ B.dom, g.inner y
      (gradientFun g (fun z => (riemannianEDistOf g p z).toReal ^ 2) y)
      (gradientFun g (fun z => (riemannianEDistOf g p z).toReal ^ 2) y) =
        4 * (riemannianEDistOf g p y).toReal ^ 2) ∧
    (∀ Y Z : TangentSpace I p,
      hessFun g (fun z => (riemannianEDistOf g p z).toReal ^ 2) p Y Z =
        2 * g.inner p Y Z) := by
  let d₂ : M → ℝ := fun z => (riemannianEDistOf g p z).toReal ^ 2
  have heq : ∀ y ∈ B.dom, d₂ =ᶠ[𝓝 y] (2 : ℝ) • branchEnergy g B := by
    intro y hy
    filter_upwards [B.hom.open_target.mem_nhds hy] with z hz
    change d₂ z = 2 * branchEnergy g B z
    rw [hE z hz]
    dsimp only [d₂]
    ring
  constructor
  · intro y hy
    have hmd := (branchEnergy_deriv B hy).mdifferentiableAt
    have hg : gradientFun g d₂ y = (2 : ℝ) • gradientFun g (branchEnergy g B) y := by
      have hc : gradientFun g d₂ y = gradientFun g ((2 : ℝ) • branchEnergy g B) y := by
        unfold gradientFun
        apply congrArg (fun A : TangentSpace I y →ₗ[ℝ] ℝ => metricSharp g y A)
        apply LinearMap.ext
        intro v
        change mvfderiv I d₂ y v = mvfderiv I ((2 : ℝ) • branchEnergy g B) y v
        rw [mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv, (heq y hy).mfderiv_eq]
        rfl
      exact hc.trans (gradientFun_const_smul g 2 hmd)
    change g.inner y (gradientFun g d₂ y) (gradientFun g d₂ y) = 4 * d₂ y
    rw [hg, gInner_smul_self, branchEnergy_eikonal B hy, hE y hy]
    dsimp only [d₂]
    ring
  · have hp : p ∈ B.dom := by
      have h := B.hom.map_source hzero
      have hc := B.hom_eq hzero
      change expMapIntrinsic g hEnorm p 0 = B.hom 0 at hc
      rw [expMapIntrinsic_zero] at hc
      rwa [← hc] at h
    intro Y Z
    change hessFun g d₂ p Y Z = _
    rw [hessFun_congr g (heq p hp), hessFun_smul]
    change 2 * hessFun g (branchEnergy g B) p Y Z = _
    rw [branchEnergy_hess_zero g hEnorm p B hzero]

end MetricBranch

section ExplicitMetric
open DifferentialGeometry.Geometry.Operator
variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual eikonal and diagonal Hessian on a fixed slice of the constructed family
normal map. All metric instances are installed privately for the selected time. -/
theorem distance_sq_gradient_hessian_of_expMap_parameter_graph
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (p : M)
    (hcomplete : RiemannianMetricComplete (g t))
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hzero : (t, (⟨p, (0 : E)⟩ : TangentBundle I M)) ∈ Φ.source) :
    (∀ y : M, (t, p, y) ∈ Φ.target → (g t).inner y
      (gradientFun (g t) (fun z => (riemannianEDistOf (g t) p z).toReal ^ 2) y)
      (gradientFun (g t) (fun z => (riemannianEDistOf (g t) p z).toReal ^ 2) y) =
        4 * (riemannianEDistOf (g t) p y).toReal ^ 2) ∧
    (∀ Y Z : TangentSpace I p,
      hessFun (g t) (fun z => (riemannianEDistOf (g t) p z).toReal ^ 2) p Y Z =
        2 * (g t).inner p Y Z) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨(g t).inner, (g t).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (g t) :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (g t) x v
  obtain ⟨B, hsrc, hdom, hE⟩ := exists_fixed_slice_branch_energy g t hEnorm p Φ hF hd
  have hz : (0 : E) ∈ B.hom.source := by rw [hsrc]; exact hzero
  obtain ⟨heik, hhess⟩ := branch_energy_distance_identities (g t) hEnorm p B hE hz
  refine ⟨?_, hhess⟩
  intro y hy
  exact heik y (by rw [hdom]; exact hy)

end ExplicitMetric

section ExplicitRadial
open DifferentialGeometry.Geometry.Operator
variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- At a fixed metric time and pole, the actual radial exponential curve acts on
an actual differentiable scalar function by one half the squared-distance gradient.
The squared-distance identity is derived from the actual normal graph. -/
theorem hasDerivAt_comp_expMap_smul_of_parameter_graph
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (p : M)
    (hcomplete : RiemannianMetricComplete (g t))
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (u : TangentSpace I p)
    (hu : (t, (⟨p, u⟩ : TangentBundle I M)) ∈ Φ.source)
    (f : M → ℝ) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (expMap (g t) p u)) :
    HasDerivAt (fun a : ℝ => f (expMap (g t) p (a • u)))
      ((1 / 2 : ℝ) * (g t).inner (expMap (g t) p u)
        (gradientFun (g t) (fun z => (riemannianEDistOf (g t) p z).toReal ^ 2)
          (expMap (g t) p u))
        (gradientFun (g t) f (expMap (g t) p u))) 1 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨(g t).inner, (g t).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (g t) :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (g t) x v
  obtain ⟨B, hsrc, _, hE⟩ := exists_fixed_slice_branch_energy g t hEnorm p Φ hF hd
  have hu' : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ B.hom.source := by
    rw [tangentSpaceModelContinuousLinearEquiv_apply, hsrc]
    exact hu
  let x := expMapIntrinsic (g t) hEnorm p u
  let S : M → ℝ := fun z => (riemannianEDistOf (g t) p z).toReal ^ 2
  have hx : x ∈ B.dom := by
    rw [show x = B.hom (tangentSpaceModelContinuousLinearEquiv (I := I) p u) from
      B.hom_eq hu']
    exact B.hom.map_source hu'
  have heq : S =ᶠ[𝓝 x] (2 : ℝ) • branchEnergy (g t) B := by
    filter_upwards [B.hom.open_target.mem_nhds hx] with z hz
    change S z = 2 * branchEnergy (g t) B z
    rw [hE z hz]
    dsimp only [S]
    ring
  have hgrad : gradientFun (g t) S x =
      (2 : ℝ) • gradientFun (g t) (branchEnergy (g t) B) x := by
    have hc : gradientFun (g t) S x =
        gradientFun (g t) ((2 : ℝ) • branchEnergy (g t) B) x := by
      unfold gradientFun
      apply congrArg (fun A : TangentSpace I x →ₗ[ℝ] ℝ => metricSharp (g t) x A)
      apply LinearMap.ext
      intro v
      change mvfderiv I S x v = mvfderiv I ((2 : ℝ) • branchEnergy (g t) B) x v
      rw [mvfderiv_real_eq_mfderiv, mvfderiv_real_eq_mfderiv, heq.mfderiv_eq]
      rfl
    exact hc.trans (gradientFun_const_smul (g t) 2 (branchEnergy_deriv B hx).mdifferentiableAt)
  have hfi : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
    simpa only [x, expMap_eq_expMapIntrinsic (g t) hEnorm] using hf
  have hderiv := hasDerivAt_comp_intrinsicGeodesic B hu' hfi
  have hresult : HasDerivAt (fun a : ℝ => f (intrinsicGeodesic (g t) hEnorm p u a))
      ((1 / 2 : ℝ) * (g t).inner x (gradientFun (g t) S x) (gradientFun (g t) f x)) 1 := by
    apply hderiv.congr_deriv
    change (g t).inner x (gradientFun (g t) f x)
      (gradientFun (g t) (branchEnergy (g t) B) x) = _
    rw [hgrad, map_smul, smul_apply, smul_eq_mul,
      (g t).symm x (gradientFun (g t) (branchEnergy (g t) B) x) (gradientFun (g t) f x)]
    ring
  convert hresult using 1
  · funext a
    rw [expMap_eq_expMapIntrinsic (g t) hEnorm, expMapIntrinsic_def, intrinsicGeodesic_smul]
  · rw [expMap_eq_expMapIntrinsic (g t) hEnorm]

end ExplicitRadial

end DifferentialGeometry.Geometry.Riemannian.Exponential
