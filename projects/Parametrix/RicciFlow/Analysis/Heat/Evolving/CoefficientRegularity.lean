/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParametrixCoefficients
import RicciFlow.Geometry.Operator.Laplacian.FamilyRegularity
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import RicciFlow.Geometry.Exponential.DistanceCalculus

/-!
# Regularity of the actual geometric transport coefficient and heat forcing

All derivatives are those of the actual scalar functions and metric family.
Time differentiation holds the pole and observation point fixed. The original
open domain is retained, with no extension of a local amplitude required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem time_derivative_smooth {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => deriv (fun r => f (r, q.2.1, q.2.2)) q.1) D := by
  intro q hq
  have h := ((hf.contMDiffAt (hD.mem_nhds hq)).fderiv_fst (m := ∞) (by simp)).clm_apply
    (contMDiffAt_const (c := (1 : ℝ)))
  exact h.contMDiffWithinAt

private theorem coefficient_laplacian_smooth
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J)
    {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) =>
        laplacian (LeviCivita (g q.1)) (g q.1) (fun x => f (q.1, q.2.1, x)) q.2.2) D := by
  let F : (ℝ × M) × M → ℝ × (M × M) := fun q => (q.1.1, q.1.2, q.2)
  let G : ℝ × (M × M) → (ℝ × M) × M := fun q => ((q.1, q.2.1), q.2.2)
  have hF : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I)
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ F :=
    contMDiff_fst.fst.prodMk (contMDiff_fst.snd.prodMk contMDiff_snd)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I))
      ((𝓘(ℝ, ℝ).prod I).prod I) ∞ G :=
    (contMDiff_fst.prodMk contMDiff_snd.fst).prodMk contMDiff_snd.snd
  let D' := F ⁻¹' D
  have hD' : IsOpen D' := hD.preimage hF.continuous
  have hu : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun (p : ℝ × M) x => f (p.1, p.2, x))) D' :=
    hf.comp hF.contMDiffOn (fun _ hq => hq)
  have h : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × M =>
        laplacian (LeviCivita (g q.1.1)) (g q.1.1) (fun x => f (q.1.1, q.1.2, x)) q.2) D' :=
    contMDiffOn_laplacian_timePole (I := I) (M := M) g hJ hg (D := D') hD'
      (fun q hq => hDJ (F q) hq) (u := fun p x => f (p.1, p.2, x)) hu
  have hmaps : MapsTo G D D' := fun _ hq => hq
  simpa only [Function.comp_def, F, G] using h.comp hG.contMDiffOn hmaps

/-- The actual heat operator preserves joint smoothness on the original open domain. -/
theorem contMDiffOn_coefficientHeatOperator
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J)
    {f : ℝ × (M × M) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ f D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (coefficientHeatOperator g Q f) D := by
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I)) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × (M × M) => (q.1, q.2.2)) :=
    contMDiff_fst.prodMk contMDiff_snd.snd
  have hq := hQ.comp hmap.contMDiffOn (fun q hq => ⟨hDJ q hq, mem_univ _⟩)
  exact ((time_derivative_smooth hD hf).sub (coefficient_laplacian_smooth g hJ hg hD hDJ hf)).add
    (hq.mul hf)

/-- The actual B coefficient is jointly smooth wherever the actual squared distance is smooth. -/
theorem contMDiffOn_geometricTransportCoefficient
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (geometricTransportCoefficient g) D := by
  have h := (((coefficient_laplacian_smooth g hJ hg hD hDJ hS).sub
    (time_derivative_smooth hD hS)).sub (contMDiffOn_const (c := 2 * (Module.finrank ℝ E : ℝ)))).mul
      (contMDiffOn_const (c := (4 : ℝ)⁻¹))
  exact h


private theorem laplacian_of_hessian_eq_metric
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U)
    (c : ℝ) (hh : ∀ v w : TangentSpace I x, hessFun g f x v w = c * g.inner x v w) :
    laplacian (LeviCivita g) g f x = c * (Module.finrank ℝ E : ℝ) := by
  have he : hessTensorAt g f x = c • metricTensor0S g x := by
    ext V
    have hv : vec2 (V 0) (V 1) = V := by
      ext i
      fin_cases i <;> simp [vec2]
    rw [← hv, hessTensorAt_apply]
    change hessFun g f x (V 0) (V 1) = c * g.inner x (V 0) (V 1)
    exact hh _ _
  rw [lap_eq_hess_on g hU hf hx, he, metricTracePair0SAt_smul, metricTracePair0SAt_metric]

/-- The actual transport coefficient vanishes at the normal center, also in dimension zero. -/
theorem geometricTransportCoefficient_center [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (p : M)
    (hcomplete : RiemannianMetricComplete (g t))
    (Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞)
    (hF : Φ.toFun = (fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)))
    (hd : ∀ q ∈ Φ.source, riemannianEDistOf (g q.1) q.2.proj
      (expMap (g q.1) q.2.proj q.2.snd) =
        ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd)))
    (hzero : (t, (⟨p, (0 : E)⟩ : TangentBundle I M)) ∈ Φ.source)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
      Φ.target) : geometricTransportCoefficient g (t, p, p) = 0 := by
  have htime : (fun r => (riemannianEDistOf (g r) p p).toReal ^ 2) = fun _ : ℝ => 0 := by
    funext r
    simp only [riemannianEDistOf_self, ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0)]
  have hLap : laplacian (LeviCivita (g t)) (g t)
      (fun x => (riemannianEDistOf (g t) p x).toReal ^ 2) p =
      2 * (Module.finrank ℝ E : ℝ) := by
    by_cases hn : Module.finrank ℝ E = 0
    · let : Subsingleton E := Module.finrank_zero_iff.mp hn
      let : Subsingleton (TangentSpace I p) := inferInstanceAs (Subsingleton E)
      rw [hn, Nat.cast_zero, mul_zero, laplacian_eq, divergence_eq]
      rw [Subsingleton.elim ((LeviCivita (g t))
        (gradientFun (g t) (fun x => (riemannianEDistOf (g t) p x).toReal ^ 2)) p).toLinearMap 0]
      exact map_zero _
    · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
      have hh := (distance_sq_gradient_hessian_of_expMap_parameter_graph
        g t p hcomplete Φ hF hd hzero).2
      have hc := Φ.map_source hzero
      rw [hF] at hc
      change (t, p, expMap (g t) p 0) ∈ Φ.target at hc
      rw [expMap_zero] at hc
      have hU : IsOpen {x : M | (t, p, x) ∈ Φ.target} :=
        Φ.open_target.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun x => (riemannianEDistOf (g t) p x).toReal ^ 2)
          {x : M | (t, p, x) ∈ Φ.target} :=
        hS.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
          (fun _ hx => hx)
      exact laplacian_of_hessian_eq_metric (I := I) (g t) hU hs hc 2 hh
  dsimp only [geometricTransportCoefficient]
  rw [htime, deriv_const, hLap]
  ring

end HeatParametrix
