import IndexTheory.Analysis.JointRadialHeatCoefficientCutoff
import IndexTheory.Geometry.BundleHeatCoefficientBranchAgreement
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityComposition
import DifferentialGeometry.Geometry.Exponential.NormalChartCompatibility

/-! # Centre agreement of the joint radial heat coefficients

The joint coefficient package of `IndexTheory.Analysis.JointRadialHeatCoefficient`
expresses the two-form heat coefficients of every centre `p` near a base point
in one tangent trivialization `e`, one two-form trivialization `f` and one
diagonal inverse branch `B` of the exponential map. This module identifies the
germ at `p` of these supplied-coordinate coefficients with the actual radial
coefficients `radialHeatCoefficientSection g p n (f.symmL ℝ p a)` of the centre
`p`, for every model covector `a` and every order `n`.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance modelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance modelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance modelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private abbrev actualCov (g : SmoothRiemannianMetric I M) := (LeviCivita g).alternating 2
private abbrev actualPotential (g : SmoothRiemannianMetric I M) :=
  metricTwoFormCurvaturePotential g

/-- The supplied-coordinate two-form coefficients, with the model-norm fibre
instances used by `radialHeatCoefficientSection`. -/
private abbrev coefE (g : SmoothRiemannianMetric I M) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) : ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) Φ Ψ J T a k

/-- One step of the supplied-coordinate recursion, with the model-norm fibre instances. -/
private def stepE (g : SmoothRiemannianMetric I M) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (σ : ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (q : M) :
    TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  (Real.sqrt (J (Ψ q)))⁻¹ • T q
    (DifferentialGeometry.Integral.radialIntegral k (fun v => Real.sqrt (J v) • (T (Φ v)).symm
      (rawBundleConnLap g ((LeviCivita g).alternating 2) σ (Φ v) -
        metricTwoFormCurvaturePotential g (Φ v) (σ (Φ v)))) (Ψ q))

private def zeroE (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (q : M) : TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  (Real.sqrt (J (Ψ q)))⁻¹ • T q a

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] in
private theorem coefE_zero (g : SmoothRiemannianMetric I M) (Φ : E → M) (Ψ : M → E)
    (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (q : M) :
    coefE g Φ Ψ J T a 0 q = zeroE Ψ J T a q := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] in
private theorem coefE_succ (g : SmoothRiemannianMetric I M) (Φ : E → M) (Ψ : M → E)
    (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (q : M) :
    coefE g Φ Ψ J T a (k + 1) q = stepE g Φ Ψ J T (coefE g Φ Ψ J T a k) k q := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] in
private theorem coefE_comp_linearEquiv (g : SmoothRiemannianMetric I M) (Φ : E → M)
    (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (L : E ≃ₗ[ℝ] E) (k : ℕ) :
    coefE g (Φ ∘ L) (L.symm ∘ Ψ) (J ∘ L) T a k = coefE g Φ Ψ J T a k :=
  bundleHeatCoefficientInCoordinates_comp_linearEquiv g _ _ Φ Ψ J T a L k

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] in
private theorem coefE_change_initial_frame (g : SmoothRiemannianMetric I M) (Φ : E → M)
    (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (L : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    coefE g Φ Ψ J (fun q => L.trans (T q)) a k = coefE g Φ Ψ J T (L a) k :=
  bundleHeatCoefficientInCoordinates_change_initial_frame g _ _ Φ Ψ J T L a k

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem coefE_diagonalBranch_eventuallyEq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    {p : M} (hpe : p ∈ e.baseSet) (hpf : p ∈ f.baseSet)
    (hp0 : (0 : E) ∈ (B.fixed p).hom.source)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (hT : ∀ᶠ q in 𝓝 p, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
      T q a = radialTransportAlternatingSection g p (f.symmL ℝ p a) q)
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    ∀ᶠ q in 𝓝 p,
      coefE g
        (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
        (fun q => (e (B.inv (p, q))).2)
        (fun v => paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) v /
          paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
        T a n q =
      radialHeatCoefficientSection g p n (f.symmL ℝ p a) q := by
  let L : E ≃L[ℝ] E := (e.continuousLinearEquivAt ℝ p hpe).symm
  let Φ : E → M := (B.fixed p).hom
  let Ψ : M → E := (B.fixed p).inv
  let J : E → ℝ := fun v => paramDensity g Φ v / paramDensity g Φ 0
  let ψ : M → E := fun q => (e (B.inv (p, q))).2
  have hΦ : (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) = Φ ∘ L := by
    funext v
    exact congrArg (expMapIntrinsic g hEnorm p)
      ((congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hpe) v).symm)
  have hΦdiff (v : E) : MDifferentiableAt 𝓘(ℝ, E) I Φ v :=
    (intrinsicFiber_smooth g hEnorm p).contMDiffAt.mdifferentiableAt (by simp)
  have hJ : (fun v => paramDensity g (Φ ∘ L) v / paramDensity g (Φ ∘ L) 0) = J ∘ L := by
    funext v
    exact paramDensity_ratio_comp_continuousLinearEquiv g L (hΦdiff _) (hΦdiff 0)
  have hΦzero : Φ 0 = p := expMapIntrinsic_zero g hEnorm p
  have hpdom : p ∈ (B.fixed p).dom := by
    have h := (B.fixed p).hom.map_source hp0
    change Φ 0 ∈ (B.fixed p).dom at h
    rwa [hΦzero] at h
  have hψ : ψ =ᶠ[𝓝 p] L.symm ∘ Ψ := by
    filter_upwards [(B.fixed p).hom.open_target.mem_nhds hpdom] with q hq
    have htotal : B.inv (p, q) =
        (⟨p, show TangentSpace I p from (B.inv (p, q)).snd⟩ : TangentBundle I M) := by
      apply TotalSpace.ext (B.proj_eq hq)
      exact heq_of_eq rfl
    change (e (B.inv (p, q))).2 = L.symm (Ψ q)
    rw [htotal, e.apply_eq_prod_continuousLinearEquivAt ℝ p hpe]
    rfl
  -- the three coordinate germs
  have hΦg : (Φ : E → M) =ᶠ[𝓝 (0 : E)] expMap g p := by
    filter_upwards [(B.fixed p).eventuallyEq_expMapDiffeo_zero hp0,
      Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos g p)] with v hv hvr
    change (B.fixed p).hom v = expMap g p v
    rw [hv]
    exact expMapDiffeo_apply_eq g p (mem_expMapDiffeo_source_of_norm_lt_radius g p
      (by simpa using hvr))
  have hΨg : (L ∘ ψ) =ᶠ[𝓝 p] normalChartAt g p := by
    filter_upwards [hψ, (B.fixed p).inv_eventuallyEq_normalChartAt_centre hp0] with q hq hc
    change L (ψ q) = normalChartAt g p q
    rw [hq]
    change L (L.symm (Ψ q)) = normalChartAt g p q
    rw [L.apply_symm_apply]
    exact hc
  have hJg : J =ᶠ[𝓝 (0 : E)] normalJacobian g p :=
    (B.fixed p).paramDensity_ratio_eventuallyEq_normalJacobian_zero hp0
  -- linear change of the coordinate space
  have h1 : coefE g
        (Φ ∘ L) ψ (J ∘ L) T a n =
      coefE g
        Φ (L ∘ ψ) J T a n := by
    have h := coefE_comp_linearEquiv g Φ (L ∘ ψ) J T a L.toLinearEquiv n
    have hψeq : (L.toLinearEquiv.symm ∘ (L ∘ ψ)) = ψ :=
      funext fun q => L.symm_apply_apply (ψ q)
    rw [hψeq] at h
    exact h
  -- change of the model fibre
  let Lf : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (f.continuousLinearEquivAt ℝ p hpf).symm
  let T' : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) :=
    fun q => Lf.symm.trans (T q)
  have hLf : ∀ b : E [⋀^Fin 2]→L[ℝ] ℝ, f.symmL ℝ p b = Lf b := fun b =>
    (congrFun (f.symm_continuousLinearEquivAt_eq (R := ℝ) hpf) b).symm
  have hTT' : (fun q => Lf.trans (T' q)) = T := by
    funext q
    apply ContinuousLinearEquiv.ext
    funext b
    exact congrArg (T q) (Lf.symm_apply_apply b)
  have h2 : coefE g
        Φ (L ∘ ψ) J T a n =
      coefE g
        Φ (L ∘ ψ) J T' (Lf a) n := by
    have h := coefE_change_initial_frame g Φ (L ∘ ψ) J T' Lf a n
    rw [hTT'] at h
    exact h
  have hT' : ∀ᶠ q in 𝓝 p, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      T' q b = radialTransportAlternatingSection g p b q := by
    filter_upwards [hT] with q hq
    intro b
    change T q (Lf.symm b) = radialTransportAlternatingSection g p b q
    rw [hq (Lf.symm b), hLf (Lf.symm b)]
    exact congrArg (fun x => radialTransportAlternatingSection g p x q) (Lf.apply_symm_apply b)
  have hrad := bundleHeatCoefficientInCoordinates_eventuallyEq_radialHeatCoefficient g p T'
    Φ (L ∘ ψ) J hΦg hΨg hJg hT' (Lf a) n
  have hfun : coefE g
        (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
        (fun q => (e (B.inv (p, q))).2)
        (fun v => paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) v /
          paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
        T a n =
      coefE g
        Φ (L ∘ ψ) J T' (Lf a) n := by
    rw [hΦ, hJ]
    exact h1.trans h2
  filter_upwards [hrad] with q hq
  rw [congrFun hfun q, hLf a]
  exact hq


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem zero_eq_zeroE (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (q : M) :
    (Real.sqrt (J (Ψ q)))⁻¹ • T q a = zeroE Ψ J T a q := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem step_eq_stepE
    (g : SmoothRiemannianMetric I M) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (σ : ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) (q : M) :
    (Real.sqrt (J (Ψ q)))⁻¹ • T q
      (DifferentialGeometry.Integral.radialIntegral k (fun v => Real.sqrt (J v) •
        (T (Φ v)).symm (rawBundleConnLap g (actualCov g) σ (Φ v) -
          actualPotential g (Φ v) (σ (Φ v)))) (Ψ q)) = stepE g Φ Ψ J T σ k q := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The coefficient recursion does not depend on which norm is used on the
two-form fibres: the Riemannian fibre norm and the model norm give the same
sections. -/
private theorem coef_eq_coefE
    (g : SmoothRiemannianMetric I M) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    bundleHeatCoefficientInCoordinates (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
      g (actualCov g) (actualPotential g) Φ Ψ J T a k = coefE g Φ Ψ J T a k := by
  induction k with
  | zero =>
    funext q
    rw [bundleHeatCoefficientInCoordinates, coefE_zero]
    exact zero_eq_zeroE Ψ J T a q
  | succ k ih =>
    funext q
    rw [bundleHeatCoefficientInCoordinates, ih, coefE_succ]
    exact step_eq_stepE g Φ Ψ J T (coefE g Φ Ψ J T a k) k q

/-- Centre agreement: the supplied-coordinate two-form heat coefficients built
from a diagonal inverse branch, a tangent trivialization and a frame with the
radial-transport germ agree near the centre with the actual radial heat
coefficients of that centre. -/
theorem bundleHeatCoefficientInCoordinates_diagonalBranch_eventuallyEq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    {p : M} (hpe : p ∈ e.baseSet) (hpf : p ∈ f.baseSet)
    (hp0 : (0 : E) ∈ (B.fixed p).hom.source)
    (T : ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (hT : ∀ᶠ q in 𝓝 p, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
      T q a = radialTransportAlternatingSection g p (f.symmL ℝ p a) q)
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    ∀ᶠ q in 𝓝 p,
      bundleHeatCoefficientInCoordinates (F := E [⋀^Fin 2]→L[ℝ] ℝ)
        (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
        g (actualCov g) (actualPotential g)
        (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
        (fun q => (e (B.inv (p, q))).2)
        (fun v => paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) v /
          paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
        T a n q =
      radialHeatCoefficientSection g p n (f.symmL ℝ p a) q := by
  rw [coef_eq_coefE]
  exact coefE_diagonalBranch_eventuallyEq g hEnorm B e f hpe hpf hp0 T hT a n

end IndexTheory
