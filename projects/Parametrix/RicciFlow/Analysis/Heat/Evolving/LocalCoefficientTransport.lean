/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalCoefficientRecursion
import RicciFlow.Geometry.Metric.Family.NormalFrameInverse

/-!
# Actual intrinsic transport equations for the literal local recursion

The normal graph and frame identify coordinate dilation with the actual
intrinsic radial derivative. The equations are derived for the recursively
defined functions, without supplying any coefficient solution as an input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem frame_smul
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (p : ℝ × M) (v : E) (a : ℝ) :
    orthonormalFrameVector b e p (a • v) = a • orthonormalFrameVector b e p v := by
  simp only [orthonormalFrameVector, inner_smul_right, Finset.smul_sum, smul_smul]

omit [T2Space (TangentBundle I M)] in
private theorem actual_radial_derivative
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
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have hu0 : u = 0 := @Subsingleton.elim E _ _ _
    have hg : gradientFun (g t) f (expMap (g t) p u) = 0 := @Subsingleton.elim E _ _ _
    simp only [hg, map_zero, mul_zero, hu0, smul_zero]
    exact hasDerivAt_const 1 _
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    exact hasDerivAt_comp_expMap_smul_of_parameter_graph g t p hcomplete Φ hF hd u hu f hf

/-- The literal local recursion satisfies the intrinsic transport equations on its
original normal domain. All scalar equations are conclusions of actual geometry. -/
theorem localCoefficient_transport_equations
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {A V : Set (ℝ × M)} (hA : IsOpen A) (hAV : A ⊆ V) (hVJ : ∀ p ∈ V, p.1 ∈ J)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (horth : ∀ p ∈ A, ∀ i j, (g p.1).inner p.2 (e i p) (e j p) = if i = j then 1 else 0)
    {r : ℝ} (hr : 0 < r)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) Φ.target)
    (Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞)
    (hsrc' : Ψ.source = A ×ˢ Metric.ball 0 r)
    (hY : Ψ.toFun = (fun q : (ℝ × M) × E =>
      (q.1.1, q.1.2, expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2)))) :
    (∀ q ∈ Ψ.target, coefficientTransportOperator g 0 (localCoefficient g Q Ψ 0) q = 0) ∧
    (∀ k : ℕ, ∀ q ∈ Ψ.target,
      coefficientTransportOperator g (k + 1) (localCoefficient g Q Ψ (k + 1)) q =
        -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) q) := by
  have hsrcF (p : ℝ × M) (hp : p ∈ A) (v : E) (hv : v ∈ Metric.ball 0 r) :
      (p.1, (⟨p.2, orthonormalFrameVector b e p v⟩ : TangentBundle I M)) ∈ Φ.source := by
    rw [hsrc]
    refine ⟨hAV hp, ?_⟩
    change Real.sqrt ((g p.1).inner p.2 (orthonormalFrameVector b e p v)
      (orthonormalFrameVector b e p v)) < r
    rw [orthonormalFrameVector_inner b e g p (horth p hp), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hYs (p : ℝ × M) (v : E) : Ψ (p, v) =
      (p.1, p.2, expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) := by
    change Ψ.toFun (p, v) = _
    rw [hY]
  have hsub : Ψ.target ⊆ Φ.target := by
    intro q hq
    let p := (Ψ.invFun q).1
    let v := (Ψ.invFun q).2
    have hz : (p, v) ∈ Ψ.source := Ψ.map_target hq
    rw [hsrc'] at hz
    have hm := Φ.map_source (hsrcF p hz.1 v hz.2)
    rw [hF] at hm
    change (p.1, p.2, expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) ∈ Φ.target at hm
    rw [← hYs] at hm
    have hh : Ψ (p, v) = q := Ψ.right_inv hq
    rwa [hh] at hm
  have hTJ : ∀ q ∈ Ψ.target, q.1 ∈ J := by
    intro q hq
    have hz := Ψ.map_target hq
    rw [hsrc'] at hz
    have hh : Ψ (Ψ.invFun q) = q := Ψ.right_inv hq
    rw [hYs] at hh
    have ht := congrArg Prod.fst hh
    rw [← ht]
    exact hVJ _ (hAV hz.1)
  have hsmooth (k : ℕ) := contMDiffOn_localCoefficient g hJ hg Q hQ Ψ hA hr hsrc' hTJ
    (hS.mono hsub) k
  let B : (ℝ × M) → E → ℝ := fun p v => geometricTransportCoefficient g (Ψ (p, v))
  have hmap : MapsTo Ψ (A ×ˢ Metric.ball 0 r) Ψ.target := by
    rw [← hsrc']; exact fun _ h => Ψ.map_source h
  have hYsmd : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ Ψ (A ×ˢ Metric.ball 0 r) := by
    rw [← hsrc']; exact Ψ.contMDiffOn_toFun
  have hBs : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry B) (A ×ˢ Metric.ball 0 r) :=
    (contMDiffOn_geometricTransportCoefficient g hJ hg Ψ.open_target hTJ
      (hS.mono hsub)).comp hYsmd hmap
  have hBslice (p : ℝ × M) (hp : p ∈ A) : ContDiffOn ℝ 1 (B p) (Metric.ball 0 r) := by
    have hm : ContMDiffOn 𝓘(ℝ, E) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) ∞
        (fun v : E => (p, v)) (Metric.ball 0 r) := contMDiffOn_const.prodMk contMDiffOn_id
    exact ((hBs.comp hm (fun _ hv => ⟨hp, hv⟩)).contDiffOn).of_le (by simp)
  have hBzero (p : ℝ × M) (hp : p ∈ A) : B p 0 = 0 := by
    have hzero : orthonormalFrameVector b e p (0 : E) = 0 := by
      simp only [orthonormalFrameVector, inner_zero_right, zero_smul, Finset.sum_const_zero]
    change geometricTransportCoefficient g (Ψ (p, 0)) = 0
    rw [hYs, hzero, expMap_zero]
    apply geometricTransportCoefficient_center g p.1 p.2 (hcomplete _ (hVJ p (hAV hp)))
      Φ hF hd _ hS
    rw [hsrc]
    refine ⟨hAV hp, ?_⟩
    change Real.sqrt ((g p.1).inner p.2 0 0) < r
    simpa only [map_zero, Real.sqrt_zero] using hr
  have hstar : StarConvex ℝ (0 : E) (Metric.ball 0 r) :=
    (convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)
  have hcurve (k : ℕ) (p : ℝ × M) (hp : p ∈ A) (v : E) (hv : v ∈ Metric.ball 0 r) :
      HasDerivAt (fun a : ℝ => localCoefficient g Q Ψ k (Ψ (p, a • v)))
        (normalRadialDerivative (g p.1) p.2
          (fun x => localCoefficient g Q Ψ k (p.1, p.2, x))
          (expMap (g p.1) p.2 (orthonormalFrameVector b e p v))) 1 := by
    have hq := hmap (x := (p, v)) ⟨hp, hv⟩
    rw [hYs] at hq
    have hs := (hsmooth k).contMDiffAt (Ψ.open_target.mem_nhds hq)
    have hi : ContMDiffAt I (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
        (fun x : M => (p.1, p.2, x))
        (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) :=
      contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
    have hf := (hs.comp (f := fun x : M => (p.1, p.2, x))
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) hi).mdifferentiableAt (by simp)
    have hrad := actual_radial_derivative g p.1 p.2
      (hcomplete _ (hVJ p (hAV hp))) Φ hF hd
      (orthonormalFrameVector b e p v) (hsrcF p hp v hv)
      (fun x => localCoefficient g Q Ψ k (p.1, p.2, x)) hf
    convert hrad using 1
    · funext a
      rw [hYs, frame_smul]
    · rfl
  have hpull0 (p : ℝ × M) (hp : p ∈ A) (v : E) (hv : v ∈ Metric.ball 0 r) :
      localCoefficient g Q Ψ 0 (Ψ (p, v)) = RadialTransport.integratingFactor (B p) v := by
    have hleft : Ψ.invFun (Ψ (p, v)) = (p, v) := Ψ.left_inv (by rw [hsrc']; exact ⟨hp, hv⟩)
    simp only [localCoefficient, hleft, B]
  have hpulls (k : ℕ) (p : ℝ × M) (hp : p ∈ A) (v : E) (hv : v ∈ Metric.ball 0 r) :
      localCoefficient g Q Ψ (k + 1) (Ψ (p, v)) =
        RadialTransport.solution k (B p)
          (fun w => -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) (Ψ (p, w))) v := by
    have hleft : Ψ.invFun (Ψ (p, v)) = (p, v) := Ψ.left_inv (by rw [hsrc']; exact ⟨hp, hv⟩)
    simp only [localCoefficient, hleft, B]
  constructor
  · intro q hq
    let z := Ψ.invFun q
    have hz : z ∈ A ×ˢ Metric.ball 0 r := by rw [← hsrc']; exact Ψ.map_target hq
    have hqeq : Ψ (z.1, z.2) = q := Ψ.right_inv hq
    have h := RadialTransport.hasDerivAt_integratingFactor_smul Metric.isOpen_ball hstar
      (hBslice z.1 hz.1) (hBzero z.1 hz.1) hz.2
    have heq : (fun a : ℝ => RadialTransport.integratingFactor (B z.1) (a • z.2)) =ᶠ[𝓝 1]
        (fun a : ℝ => localCoefficient g Q Ψ 0 (Ψ (z.1, a • z.2))) := by
      have hc : Continuous (fun a : ℝ => a • z.2) := continuous_id.smul continuous_const
      have hm : {a : ℝ | a • z.2 ∈ Metric.ball (0 : E) r} ∈ 𝓝 1 :=
        (Metric.isOpen_ball.preimage hc).mem_nhds (by
          change (1 : ℝ) • z.2 ∈ Metric.ball 0 r
          simpa only [one_smul] using hz.2)
      filter_upwards [hm] with a ha
      exact (hpull0 z.1 hz.1 (a • z.2) ha).symm
    have hh := (h.congr_of_eventuallyEq heq.symm).unique (hcurve 0 z.1 hz.1 z.2 hz.2)
    rw [← hpull0 z.1 hz.1 z.2 hz.2] at hh
    have hresult : coefficientTransportOperator g 0 (localCoefficient g Q Ψ 0)
        (Ψ (z.1, z.2)) = 0 := by
      rw [coefficientTransportOperator, hYs]
      dsimp only [B] at hh
      rw [hYs] at hh
      simp only [Nat.cast_zero, add_zero]
      linarith
    rwa [hqeq] at hresult
  · intro k q hq
    let z := Ψ.invFun q
    have hz : z ∈ A ×ˢ Metric.ball 0 r := by rw [← hsrc']; exact Ψ.map_target hq
    have hqeq : Ψ (z.1, z.2) = q := Ψ.right_inv hq
    let F : E → ℝ := fun w => -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) (Ψ (z.1, w))
    have hFs : ContinuousOn F (Metric.ball 0 r) := by
      have hm : ContMDiffOn 𝓘(ℝ, E) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) ∞
          (fun v : E => (z.1, v)) (Metric.ball 0 r) := contMDiffOn_const.prodMk contMDiffOn_id
      have hh := ((contMDiffOn_coefficientHeatOperator g hJ hg Q hQ Ψ.open_target hTJ
        (hsmooth k)).neg).comp (hYsmd.comp hm (fun _ hv => ⟨hz.1, hv⟩))
          (fun _ hv => hmap ⟨hz.1, hv⟩)
      exact hh.continuousOn
    have h := RadialTransport.hasDerivAt_solution_smul k Metric.isOpen_ball hstar
      (hBslice z.1 hz.1) hFs (hBzero z.1 hz.1) hz.2
    have heq : (fun a : ℝ => RadialTransport.solution k (B z.1) F (a • z.2)) =ᶠ[𝓝 1]
        (fun a : ℝ => localCoefficient g Q Ψ (k + 1) (Ψ (z.1, a • z.2))) := by
      have hc : Continuous (fun a : ℝ => a • z.2) := continuous_id.smul continuous_const
      have hm : {a : ℝ | a • z.2 ∈ Metric.ball (0 : E) r} ∈ 𝓝 1 :=
        (Metric.isOpen_ball.preimage hc).mem_nhds (by
          change (1 : ℝ) • z.2 ∈ Metric.ball 0 r
          simpa only [one_smul] using hz.2)
      filter_upwards [hm] with a ha
      exact (hpulls k z.1 hz.1 (a • z.2) ha).symm
    have hh := (h.congr_of_eventuallyEq heq.symm).unique (hcurve (k + 1) z.1 hz.1 z.2 hz.2)
    rw [← hpulls k z.1 hz.1 z.2 hz.2] at hh
    have hresult : coefficientTransportOperator g (k + 1) (localCoefficient g Q Ψ (k + 1))
        (Ψ (z.1, z.2)) = -coefficientHeatOperator g Q (localCoefficient g Q Ψ k)
          (Ψ (z.1, z.2)) := by
      rw [coefficientTransportOperator, hYs]
      dsimp only [B, F] at hh
      rw [hYs] at hh
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    rwa [hqeq] at hresult

/-- Construct a local coefficient family inside one specified actual normal graph.
Retaining this graph and its radius lets downstream gluing use a single common
geometric domain; the frame and scalar solutions are still constructed here. -/
theorem exists_localCoefficient_patch_of_normal_graph
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {V : Set (ℝ × M)} (hV : IsOpen V) (hVJ : V ⊆ J ×ˢ univ)
    {r : ℝ} (hr : 0 < r)
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hsrc : Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r})
    (htgt : Φ.target = {q | (q.1, q.2.1) ∈ V ∧
      q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r})
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) Φ.target)
    (p₀ : ℝ × M) (hp₀ : p₀ ∈ V) :
      ∃ A : Set (ℝ × M), IsOpen A ∧ p₀ ∈ A ∧ A ⊆ V ∧
      ∃ Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
        (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞,
        Ψ.source = A ×ˢ Metric.ball 0 r ∧
        Ψ.target = {q | (q.1, q.2.1) ∈ A ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r} ∧
        (∀ k : ℕ, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
          (localCoefficient g Q Ψ k) Ψ.target) ∧
        (∀ q, 0 < localCoefficient g Q Ψ 0 q) ∧
        (∀ p ∈ A, (p.1, p.2, p.2) ∈ Ψ.target ∧
          localCoefficient g Q Ψ 0 (p.1, p.2, p.2) = 1 ∧
          ∀ k : ℕ, localCoefficient g Q Ψ (k + 1) (p.1, p.2, p.2) =
            -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) (p.1, p.2, p.2) /
              (k + 1 : ℝ)) ∧
        (∀ q ∈ Ψ.target, coefficientTransportOperator g 0 (localCoefficient g Q Ψ 0) q = 0) ∧
        (∀ k : ℕ, ∀ q ∈ Ψ.target,
          coefficientTransportOperator g (k + 1) (localCoefficient g Q Ψ (k + 1)) q =
            -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) q) := by
  have hgV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) V := hg.mono hVJ
  obtain ⟨A, hA, hpA, hAV, e, he, horth⟩ :=
    exists_contMDiffOn_metric_family_orthonormal_frame
      (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯)
      (fun p => g p.1) hV hgV p₀ hp₀
  obtain ⟨Ψ, hsrc', htgt', hY, _, _, hz⟩ :=
    exists_joint_normal_frame_diffeomorph_with_distance
      b g hA hAV (hgV.mono hAV) e he horth r hr Φ hsrc hF htgt hd
  have hsub : Ψ.target ⊆ Φ.target := by
    rw [htgt', htgt]
    exact fun _ h => ⟨hAV h.1, h.2⟩
  have hTJ : ∀ q ∈ Ψ.target, q.1 ∈ J := by
    intro q hq
    rw [htgt'] at hq
    exact (hVJ (hAV hq.1)).1
  have htransport := localCoefficient_transport_equations g hJ hg hcomplete Q hQ
    hA hAV (fun p hp => (hVJ hp).1) b e horth hr Φ hsrc hF hd hS Ψ hsrc' hY
  refine ⟨A, hA, hpA, hAV, Ψ, hsrc', htgt', ?_, ?_, ?_, htransport⟩
  · intro k
    exact contMDiffOn_localCoefficient g hJ hg Q hQ Ψ hA hr hsrc' hTJ (hS.mono hsub) k
  · exact localCoefficient_zero_pos g Q Ψ
  · intro p hp
    have hc : (p.1, p.2, p.2) ∈ Ψ.target := by
      rw [htgt']
      refine ⟨hp, ?_⟩
      change riemannianEDistOf (g p.1) p.2 p.2 < ENNReal.ofReal r
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hr
    exact ⟨hc, localCoefficient_zero_center g Q Ψ p (hz p hp),
      localCoefficient_succ_center g Q Ψ p hc (hz p hp)⟩

/-- Actual local coefficients near a compact set of time-pole pairs. A common radius
is chosen before the base point and every coefficient order. The graph, frame,
inverse and scalar transport solutions are all constructed from the metric family. -/
theorem exists_localCoefficient_family [NeZero (Module.finrank ℝ E)]
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p₀ ∈ C,
      ∃ A : Set (ℝ × M), IsOpen A ∧ p₀ ∈ A ∧ A ⊆ J ×ˢ univ ∧
      ∃ Ψ : PartialDiffeomorph ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))
        (𝓘(ℝ, ℝ).prod (I.prod I)) ((ℝ × M) × E) (ℝ × (M × M)) ∞,
        Ψ.source = A ×ˢ Metric.ball 0 r ∧
        Ψ.target = {q | (q.1, q.2.1) ∈ A ∧ q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 r} ∧
        (∀ k : ℕ, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
          (localCoefficient g Q Ψ k) Ψ.target) ∧
        (∀ q, 0 < localCoefficient g Q Ψ 0 q) ∧
        (∀ p ∈ A, (p.1, p.2, p.2) ∈ Ψ.target ∧
          localCoefficient g Q Ψ 0 (p.1, p.2, p.2) = 1 ∧
          ∀ k : ℕ, localCoefficient g Q Ψ (k + 1) (p.1, p.2, p.2) =
            -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) (p.1, p.2, p.2) /
              (k + 1 : ℝ)) ∧
        (∀ q ∈ Ψ.target, coefficientTransportOperator g 0 (localCoefficient g Q Ψ 0) q = 0) ∧
        (∀ k : ℕ, ∀ q ∈ Ψ.target,
          coefficientTransportOperator g (k + 1) (localCoefficient g Q Ψ (k + 1)) q =
            -coefficientHeatOperator g Q (localCoefficient g Q Ψ k) q) := by
  obtain ⟨V, hV, hCV, hVJ, r, hr, Φ, hsrc, htgt, _, _, hd, hS, hF⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ hcomplete hg hC hCJ
      isOpen_univ (fun _ _ => mem_univ _)
  refine ⟨r, hr, ?_⟩
  intro p₀ hp₀
  obtain ⟨A, hA, hpA, hAV, Ψ, hΨ⟩ := exists_localCoefficient_patch_of_normal_graph
    b g hJ hg hcomplete Q hQ hV hVJ hr Φ hsrc htgt hF hd hS p₀ (hCV hp₀)
  exact ⟨A, hA, hpA, hAV.trans hVJ, Ψ, hΨ⟩

end HeatParametrix
