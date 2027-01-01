module

public import GenericTypeI.Entropy.BamCor37
public import GenericTypeI.Entropy.HeatConjPairing
public import GenericTypeI.Entropy.ForwardHeatGalerkin
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Product
public import DifferentialGeometry.Geometry.Operator.Product
public import DifferentialGeometry.Geometry.Measure.ProductMetric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Product
public import DifferentialGeometry.Geometry.Operator.Laplacian.LocalOrthonormalTrace
public import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
public import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
public import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
public import DifferentialGeometry.Geometry.Comparison.Variation.RicciIntegral
public import DifferentialGeometry.Geometry.Exponential.Inverse.Branch
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity
public import DifferentialGeometry.Geometry.Exponential.Variation.Smoothness
public import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison
public import DifferentialGeometry.Geometry.Metric.ChartMeasure
public import DifferentialGeometry.Geometry.Metric.CurveEnergy
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral
public import DifferentialGeometry.Geometry.Comparison.Variation.IndexFormFrame
public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointGerms
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Parameter
public import DifferentialGeometry.Geometry.Metric.Family.Comparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.DistanceContinuity
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossBall
public import GenericTypeI.Entropy.BamCor38

/-!
# Unconditional Proof of Bamler's Corollary 3.7

This file discharges `BamEntropyCor3_7Statement` unconditionally in
`GenericTypeI.PendingPreview.bamEntropy_cor3_7_proved` using only standard Lean axioms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI.PendingPreview

open MeasureTheory Set Filter Bundle Manifold
open scoped ENNReal Topology Manifold ContDiff BigOperators

open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure

section ProductLaplacianSplitSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma self_mem_chartLeviCivitaGoodSet' (p : M) :
    p ∈ chartLeviCivitaGoodSet (I := I) p := by
  rw [mem_chartLeviCivitaGoodSet_iff]
  refine ⟨mem_extChartAt_source (I := I) p, ?_, ?_⟩
  · simpa only [TangentBundle.trivializationAt_baseSet] using mem_chart_source H p
  · rw [(isOpen_extChartAt_target (I := I) p).interior_eq]
    exact (extChartAt I p).map_source (mem_extChartAt_source (I := I) p)

omit [I.Boundaryless] [T2Space M] in
private lemma chartChristoffelContraction_zero_left
    (g : SmoothRiemannianMetric I M) (α : M) (y : E) :
    chartChristoffelContraction (I := I) g α 0 0 y = 0 := by
  simp [chartChristoffelContraction_def]

private lemma hasGeodesicEquationAt_prod_fst
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {γ : ℝ → M} (y₀ : N) {t : ℝ}
    (hgeo : HasGeodesicEquationAt (I := I) g γ t) :
    HasGeodesicEquationAt (I := I.prod J) (g.prod h) (fun s => (γ s, y₀)) t := by
  rcases hgeo with ⟨hcont, v, a, hv, hnhds, ha, heq⟩
  have hext : ∀ r, extChartAt (I.prod J) (γ t, y₀) (γ r, y₀) =
      ((extChartAt I (γ t) (γ r), extChartAt J y₀ y₀) : ModelProd E F) := fun _ => rfl
  refine ⟨hcont.prodMk continuousAt_const, (v, (0 : F)), (a, (0 : F)), ?_, ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun r => (chartLocalCurve (I := I) γ t r, extChartAt J y₀ y₀))
        (v, (0 : F)) t := hv.prodMk (hasDerivAt_const t (extChartAt J y₀ y₀))
    exact hd
  · filter_upwards [hnhds] with s hs
    have hds : HasDerivAt (chartLocalCurve (I := I.prod J) (fun r => (γ r, y₀)) t)
        ((deriv (chartLocalCurve (I := I) γ t) s, (0 : F)) : ModelProd E F) s := by
      exact hs.prodMk (hasDerivAt_const s (extChartAt J y₀ y₀))
    simpa only [hds.deriv] using hds
  · have hev : (fun s => deriv (chartLocalCurve (I := I.prod J) (fun r => (γ r, y₀)) t) s) =ᶠ[𝓝 t]
        (fun s => ((deriv (chartLocalCurve (I := I) γ t) s, (0 : F)) : ModelProd E F)) := by
      filter_upwards [hnhds] with s hs
      have hds : HasDerivAt (chartLocalCurve (I := I.prod J) (fun r => (γ r, y₀)) t)
          ((deriv (chartLocalCurve (I := I) γ t) s, (0 : F)) : ModelProd E F) s := by
        exact hs.prodMk (hasDerivAt_const s (extChartAt J y₀ y₀))
      exact hds.deriv
    exact (ha.prodMk (hasDerivAt_const t (0 : F))).congr_of_eventuallyEq hev
  · have hcc := chartChristoffelContraction_prod (I := I) (J := J) g h (γ t, y₀)
      (q := (γ t, y₀)) (self_mem_chartLeviCivitaGoodSet' (I := I) (γ t))
      (self_mem_chartLeviCivitaGoodSet' (I := J) y₀) (v, (0 : F)) (v, (0 : F))
    rw [hcc, chartChristoffelContraction_zero_left]
    exact Prod.ext heq (by simp)

private lemma hasGeodesicEquationAt_prod_snd
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x₀ : M) {η : ℝ → N} {t : ℝ}
    (hgeo : HasGeodesicEquationAt (I := J) h η t) :
    HasGeodesicEquationAt (I := I.prod J) (g.prod h) (fun s => (x₀, η s)) t := by
  rcases hgeo with ⟨hcont, v, a, hv, hnhds, ha, heq⟩
  refine ⟨continuousAt_const.prodMk hcont, ((0 : E), v), ((0 : E), a), ?_, ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun r => (extChartAt I x₀ x₀, chartLocalCurve (I := J) η t r))
        ((0 : E), v) t := (hasDerivAt_const t (extChartAt I x₀ x₀)).prodMk hv
    exact hd
  · filter_upwards [hnhds] with s hs
    have hds : HasDerivAt (chartLocalCurve (I := I.prod J) (fun r => (x₀, η r)) t)
        (((0 : E), deriv (chartLocalCurve (I := J) η t) s) : ModelProd E F) s :=
      (hasDerivAt_const s (extChartAt I x₀ x₀)).prodMk hs
    simpa only [hds.deriv] using hds
  · have hev : (fun s => deriv (chartLocalCurve (I := I.prod J) (fun r => (x₀, η r)) t) s) =ᶠ[𝓝 t]
        (fun s => (((0 : E), deriv (chartLocalCurve (I := J) η t) s) : ModelProd E F)) := by
      filter_upwards [hnhds] with s hs
      have hds : HasDerivAt (chartLocalCurve (I := I.prod J) (fun r => (x₀, η r)) t)
          (((0 : E), deriv (chartLocalCurve (I := J) η t) s) : ModelProd E F) s :=
        (hasDerivAt_const s (extChartAt I x₀ x₀)).prodMk hs
      exact hds.deriv
    exact ((hasDerivAt_const t (0 : E)).prodMk ha).congr_of_eventuallyEq hev
  · have hcc := chartChristoffelContraction_prod (I := I) (J := J) g h (x₀, η t)
      (q := (x₀, η t)) (self_mem_chartLeviCivitaGoodSet' (I := I) x₀)
      (self_mem_chartLeviCivitaGoodSet' (I := J) (η t)) ((0 : E), v) ((0 : E), v)
    rw [hcc, chartChristoffelContraction_zero_left]
    exact Prod.ext (by simp) heq

omit [I.Boundaryless] [J.Boundaryless] in
private lemma hessFun_prod_congr_fst
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M × N → ℝ} {a b : M} {y₀ : N}
    {v : TangentSpace I a} {w : TangentSpace I b}
    (hab : a = b) (hvw : HEq v w) :
    hessFun (I := I.prod J) (g.prod h) f (a, y₀) (v, (0 : TangentSpace J y₀))
        (v, (0 : TangentSpace J y₀)) =
      hessFun (I := I.prod J) (g.prod h) f (b, y₀) (w, (0 : TangentSpace J y₀))
        (w, (0 : TangentSpace J y₀)) := by
  cases hab
  cases hvw
  rfl

omit [I.Boundaryless] [J.Boundaryless] in
private lemma hessFun_prod_congr_snd
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M × N → ℝ} {x₀ : M} {a b : N}
    {v : TangentSpace J a} {w : TangentSpace J b}
    (hab : a = b) (hvw : HEq v w) :
    hessFun (I := I.prod J) (g.prod h) f (x₀, a) ((0 : TangentSpace I x₀), v)
        ((0 : TangentSpace I x₀), v) =
      hessFun (I := I.prod J) (g.prod h) f (x₀, b) ((0 : TangentSpace I x₀), w)
        ((0 : TangentSpace I x₀), w) := by
  cases hab
  cases hvw
  rfl

omit [I.Boundaryless] [T2Space M] in
private lemma hessFun_congr_point
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {a b : M}
    {v : TangentSpace I a} {w : TangentSpace I b}
    (hab : a = b) (hvw : HEq v w) :
    hessFun (I := I) g f a v v = hessFun (I := I) g f b w w := by
  cases hab
  cases hvw
  rfl

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private lemma heq_mfderiv_zero_of_eq
    {γ : ℝ → M} {x₀ : M} (_hγ0 : γ 0 = x₀) {v : TangentSpace I x₀}
    (hmf : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = v) :
    HEq (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) v :=
  heq_of_eq hmf

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private lemma hessFun_prod_fst
    [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M × N → ℝ} {U : Set (M × N)} (hU : IsOpen U)
    (hf : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ f U)
    {x : M × N} (hx : x ∈ U) (v : TangentSpace I x.1) :
    hessFun (I := I.prod J) (g.prod h) f x (v, (0 : TangentSpace J x.2))
        (v, (0 : TangentSpace J x.2)) =
      hessFun (I := I) g (fun y => f (y, x.2)) x.1 v v := by
  let : EMetricSpace M := inducedEMetricSpace (I := I) g
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let data := inducedMetricSpace_riemannian (I := I) (M := M) g
  let : IsRiemannianManifold I M := data.1
  let hEnorm : IsMetricNorm (I := I) g := data.2.1
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) := data.2.2
  let : CompleteSpace M :=
    @completeSpace_of_isComplete_univ M (inferInstance)
      (@IsCompact.isComplete M (inferInstance) Set.univ isCompact_univ)
  let γ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x.1 v
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff g hEnorm x.1 v
  have hγ_geo : IsGeodesic (I := I) g γ := intrinsicGeodesic_isGeodesic g hEnorm x.1 v
  have hγ0 : γ 0 = x.1 := intrinsicGeodesic_zero g hEnorm x.1 v
  have hγv : HEq (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) v :=
    heq_mfderiv_zero_of_eq hγ0 (intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm x.1 v)
  let σ : ℝ → M × N := fun s => (γ s, x.2)
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ σ := hγ_smooth.prodMk contMDiff_const
  have hσ_geo : HasGeodesicEquationAt (I := I.prod J) (g.prod h) σ 0 :=
    hasGeodesicEquationAt_prod_fst g h x.2 (hγ_geo 0)
  have hσ0 : σ 0 = x := by simp [σ, hγ0]
  have hσv : mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ) =
      ((mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ), (0 : TangentSpace J x.2)) :
        TangentSpace (I.prod J) (σ 0)) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun _ : ℝ => x.2) 0 := mdifferentiableAt_const
    rw [mfderiv_prodMk hmd hc]
    simp only [mfderiv_const]
    rfl
  let U₁ : Set M := (fun y => (y, x.2)) ⁻¹' U
  have hU₁ : IsOpen U₁ := hU.preimage (continuous_id.prodMk continuous_const)
  have hf₁ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => f (y, x.2)) U₁ :=
    hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hy => hy)
  have hx₁ : x.1 ∈ U₁ := by simpa [U₁] using hx
  have hleft := deriv2_geo_on_at (I := I.prod J) (g.prod h) hU hf hσ_smooth hσ_geo
    (by simpa [hσ0] using hx)
  have hright := deriv2_geo_on_at (I := I) g hU₁ hf₁ hγ_smooth (hγ_geo 0)
    (by simpa [hγ0] using hx₁)
  have hLcongr : hessFun (I := I.prod J) (g.prod h) f (σ 0)
      (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ)) =
      hessFun (I := I.prod J) (g.prod h) f x (v, (0 : TangentSpace J x.2))
        (v, (0 : TangentSpace J x.2)) := by
    rw [hσv]
    exact (hessFun_prod_congr_fst g h hγ0 hγv).trans (by rw [Prod.eta])
  have hRcongr : hessFun (I := I) g (fun y => f (y, x.2)) (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
      hessFun (I := I) g (fun y => f (y, x.2)) x.1 v v :=
    hessFun_congr_point g hγ0 hγv
  calc
    hessFun (I := I.prod J) (g.prod h) f x (v, (0 : TangentSpace J x.2))
        (v, (0 : TangentSpace J x.2))
      = hessFun (I := I.prod J) (g.prod h) f (σ 0)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ)) := hLcongr.symm
    _ = deriv^[2] (f ∘ σ) 0 := hleft.symm
    _ = deriv^[2] ((fun y => f (y, x.2)) ∘ γ) 0 := rfl
    _ = hessFun (I := I) g (fun y => f (y, x.2)) (γ 0)
          (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) := hright
    _ = hessFun (I := I) g (fun y => f (y, x.2)) x.1 v v := hRcongr

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private lemma hessFun_prod_snd
    [NeZero (Module.finrank ℝ F)] [ConnectedSpace N] [SigmaCompactSpace N] [CompactSpace N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M × N → ℝ} {U : Set (M × N)} (hU : IsOpen U)
    (hf : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ f U)
    {x : M × N} (hx : x ∈ U) (w : TangentSpace J x.2) :
    hessFun (I := I.prod J) (g.prod h) f x ((0 : TangentSpace I x.1), w)
        ((0 : TangentSpace I x.1), w) =
      hessFun (I := J) h (fun z => f (x.1, z)) x.2 w w := by
  let : EMetricSpace N := inducedEMetricSpace (I := J) h
  let : RiemannianBundle (fun z : N => TangentSpace J z) := ⟨h.toRiemannianMetric⟩
  let data := inducedMetricSpace_riemannian (I := J) (M := N) h
  let : IsRiemannianManifold J N := data.1
  let hEnorm : IsMetricNorm (I := J) h := data.2.1
  let : IsContinuousRiemannianBundle F (fun z : N => TangentSpace J z) := data.2.2
  let : CompleteSpace N :=
    @completeSpace_of_isComplete_univ N (inferInstance)
      (@IsCompact.isComplete N (inferInstance) Set.univ isCompact_univ)
  let η : ℝ → N := intrinsicGeodesic (I := J) h hEnorm x.2 w
  have hη_smooth : ContMDiff 𝓘(ℝ, ℝ) J ∞ η := intrinsicGeodesic_contMDiff h hEnorm x.2 w
  have hη_geo : IsGeodesic (I := J) h η := intrinsicGeodesic_isGeodesic h hEnorm x.2 w
  have hη0 : η 0 = x.2 := intrinsicGeodesic_zero h hEnorm x.2 w
  have hηw : HEq (mfderiv 𝓘(ℝ, ℝ) J η 0 (1 : ℝ)) w :=
    heq_mfderiv_zero_of_eq hη0 (intrinsicGeodesic_mfderiv_zero (I := J) h hEnorm x.2 w)
  let σ : ℝ → M × N := fun s => (x.1, η s)
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) (I.prod J) ∞ σ := contMDiff_const.prodMk hη_smooth
  have hσ_geo : HasGeodesicEquationAt (I := I.prod J) (g.prod h) σ 0 :=
    hasGeodesicEquationAt_prod_snd g h x.1 (hη_geo 0)
  have hσ0 : σ 0 = x := by simp [σ, hη0]
  have hσw : mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ) =
      (((0 : TangentSpace I x.1), mfderiv 𝓘(ℝ, ℝ) J η 0 (1 : ℝ)) :
        TangentSpace (I.prod J) (σ 0)) := by
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun _ : ℝ => x.1) 0 := mdifferentiableAt_const
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) J η 0 := hη_smooth.contMDiffAt.mdifferentiableAt (by simp)
    rw [mfderiv_prodMk hc hmd]
    simp only [mfderiv_const]
    rfl
  let U₂ : Set N := (fun z => (x.1, z)) ⁻¹' U
  have hU₂ : IsOpen U₂ := hU.preimage (continuous_const.prodMk continuous_id)
  have hf₂ : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun z => f (x.1, z)) U₂ :=
    hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hz => hz)
  have hx₂ : x.2 ∈ U₂ := by simpa [U₂] using hx
  have hleft := deriv2_geo_on_at (I := I.prod J) (g.prod h) hU hf hσ_smooth hσ_geo
    (by simpa [hσ0] using hx)
  have hright := deriv2_geo_on_at (I := J) h hU₂ hf₂ hη_smooth (hη_geo 0)
    (by simpa [hη0] using hx₂)
  have hLcongr : hessFun (I := I.prod J) (g.prod h) f (σ 0)
      (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ)) =
      hessFun (I := I.prod J) (g.prod h) f x ((0 : TangentSpace I x.1), w)
        ((0 : TangentSpace I x.1), w) := by
    rw [hσw]
    exact (hessFun_prod_congr_snd g h hη0 hηw).trans (by rw [Prod.eta])
  have hRcongr : hessFun (I := J) h (fun z => f (x.1, z)) (η 0)
      (mfderiv 𝓘(ℝ, ℝ) J η 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) J η 0 (1 : ℝ)) =
      hessFun (I := J) h (fun z => f (x.1, z)) x.2 w w :=
    hessFun_congr_point h hη0 hηw
  calc
    hessFun (I := I.prod J) (g.prod h) f x ((0 : TangentSpace I x.1), w)
        ((0 : TangentSpace I x.1), w)
      = hessFun (I := I.prod J) (g.prod h) f (σ 0)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) (I.prod J) σ 0 (1 : ℝ)) := hLcongr.symm
    _ = deriv^[2] (f ∘ σ) 0 := hleft.symm
    _ = deriv^[2] ((fun z => f (x.1, z)) ∘ η) 0 := rfl
    _ = hessFun (I := J) h (fun z => f (x.1, z)) (η 0)
          (mfderiv 𝓘(ℝ, ℝ) J η 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) J η 0 (1 : ℝ)) := hright
    _ = hessFun (I := J) h (fun z => f (x.1, z)) x.2 w w := hRcongr

private theorem laplacian_prod_eq_add_of_contMDiffOn
    [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M]
    [NeZero (Module.finrank ℝ F)] [ConnectedSpace N] [SigmaCompactSpace N] [CompactSpace N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M × N → ℝ} {U : Set (M × N)} (hU : IsOpen U)
    (hf : ContMDiffOn (I.prod J) 𝓘(ℝ, ℝ) ∞ f U) {x : M × N} (hx : x ∈ U) :
    Operator.laplacian (I := I.prod J)
        (Connection.leviCivitaConnection (I := I.prod J) (g.prod h)) (g.prod h) f x =
      Operator.laplacian (I := I) (Connection.leviCivitaConnection (I := I) g) g
          (fun y => f (y, x.2)) x.1 +
        Operator.laplacian (I := J) (Connection.leviCivitaConnection (I := J) h) h
          (fun z => f (x.1, z)) x.2 := by
  classical
  obtain ⟨b₁, hb₁⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g x.1
  obtain ⟨b₂, hb₂⟩ := Tensor0SBundle.exists_orthonormal_basis (I := J) h x.2
  have hb₁' : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x.1 (b₁ i) (b₁ j) = if i = j then (1 : ℝ) else 0 := fun i j => hb₁ i j
  have hb₂' : ∀ i j : Fin (Module.finrank ℝ F),
      h.inner x.2 (b₂ i) (b₂ j) = if i = j then (1 : ℝ) else 0 := fun i j => hb₂ i j
  let P₁ : Fin (Module.finrank ℝ E) → TangentSpace I x.1 := fun i => b₁ i
  let P₂ : Fin (Module.finrank ℝ F) → TangentSpace J x.2 := fun j => b₂ j
  have hdim : Module.finrank ℝ (E × F) = Module.finrank ℝ E + Module.finrank ℝ F :=
    Module.finrank_prod
  let P₀ : Fin (Module.finrank ℝ E + Module.finrank ℝ F) → TangentSpace (I.prod J) x :=
    Fin.addCases (fun i => (P₁ i, (0 : TangentSpace J x.2)))
      (fun j => ((0 : TangentSpace I x.1), P₂ j))
  let P : Fin (Module.finrank ℝ (E × F)) → TangentSpace (I.prod J) x :=
    fun k => P₀ (Fin.cast hdim k)
  have hP₀_left : ∀ ia : Fin (Module.finrank ℝ E),
      P₀ (Fin.castAdd (Module.finrank ℝ F) ia) = (P₁ ia, (0 : TangentSpace J x.2)) :=
    fun ia => Fin.addCases_left ia
  have hP₀_right : ∀ ib : Fin (Module.finrank ℝ F),
      P₀ (Fin.natAdd (Module.finrank ℝ E) ib) = ((0 : TangentSpace I x.1), P₂ ib) :=
    fun ib => Fin.addCases_right ib
  have hP : ∀ i j, (g.prod h).inner x (P i) (P j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hij : (i = j) ↔ (Fin.cast hdim i = Fin.cast hdim j) := (Fin.cast_inj hdim).symm
    dsimp only [P]
    rw [if_congr hij rfl rfl]
    refine Fin.addCases (fun ia => ?_) (fun ib => ?_) (Fin.cast hdim i) <;>
      refine Fin.addCases (fun ja => ?_) (fun jb => ?_) (Fin.cast hdim j)
    · rw [hP₀_left, hP₀_left]
      exact (SmoothRiemannianMetric.prod_inner g h x
        ((P₁ ia : E), (0 : F)) ((P₁ ja : E), (0 : F))).trans (by
        change g.inner x.1 (P₁ ia) (P₁ ja) + h.inner x.2 0 0 = _
        rw [map_zero, add_zero, if_congr Fin.castAdd_inj rfl rfl]
        exact hb₁' ia ja)
    · rw [hP₀_left, hP₀_right]
      exact (SmoothRiemannianMetric.prod_inner g h x
        ((P₁ ia : E), (0 : F)) ((0 : E), (P₂ jb : F))).trans (by
        change g.inner x.1 (P₁ ia) 0 + h.inner x.2 0 (P₂ jb) = _
        rw [(g.inner x.1 (P₁ ia)).map_zero, map_zero, zero_apply, add_zero, ite_eq_right]
        intro hEq
        exfalso
        have hval := congrArg Fin.val hEq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega)
    · rw [hP₀_right, hP₀_left]
      exact (SmoothRiemannianMetric.prod_inner g h x
        ((0 : E), (P₂ ib : F)) ((P₁ ja : E), (0 : F))).trans (by
        change g.inner x.1 0 (P₁ ja) + h.inner x.2 (P₂ ib) 0 = _
        rw [map_zero, zero_apply, (h.inner x.2 (P₂ ib)).map_zero, zero_add, ite_eq_right]
        intro hEq
        exfalso
        have hval := congrArg Fin.val hEq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega)
    · rw [hP₀_right, hP₀_right]
      exact (SmoothRiemannianMetric.prod_inner g h x
        ((0 : E), (P₂ ib : F)) ((0 : E), (P₂ jb : F))).trans (by
        change g.inner x.1 0 0 + h.inner x.2 (P₂ ib) (P₂ jb) = _
        simp only [map_zero, zero_add, Fin.natAdd_inj]
        exact hb₂' ib jb)
  let U₁ : Set M := (fun y => (y, x.2)) ⁻¹' U
  let U₂ : Set N := (fun z => (x.1, z)) ⁻¹' U
  have hU₁ : IsOpen U₁ := hU.preimage (continuous_id.prodMk continuous_const)
  have hU₂ : IsOpen U₂ := hU.preimage (continuous_const.prodMk continuous_id)
  have hf₁ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => f (y, x.2)) U₁ :=
    hf.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hy => hy)
  have hf₂ : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun z => f (x.1, z)) U₂ :=
    hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hz => hz)
  rw [laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal (g.prod h) hU hf hx P hP,
    laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal g hU₁ hf₁ hx P₁ hb₁',
    laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal h hU₂ hf₂ hx P₂ hb₂']
  have hsum : (∑ k : Fin (Module.finrank ℝ (E × F)),
      hessFun (I := I.prod J) (g.prod h) f x (P k) (P k)) =
      ∑ k : Fin (Module.finrank ℝ E + Module.finrank ℝ F),
        hessFun (I := I.prod J) (g.prod h) f x (P₀ k) (P₀ k) :=
    Fintype.sum_equiv (finCongr hdim) _ _ (fun _ => rfl)
  rw [hsum, Fin.sum_univ_add]
  let hleftMap := fun i : Fin (Module.finrank ℝ E) => P₀ (Fin.castAdd (Module.finrank ℝ F) i)
  have hleftEq : ∀ i, hleftMap i = (P₁ i, (0 : TangentSpace J x.2)) := fun i =>
    Fin.addCases_left i
  have hleft : (∑ i : Fin (Module.finrank ℝ E),
      hessFun (I := I.prod J) (g.prod h) f x (P₀ (Fin.castAdd (Module.finrank ℝ F) i))
        (P₀ (Fin.castAdd (Module.finrank ℝ F) i))) =
      ∑ i : Fin (Module.finrank ℝ E),
        hessFun (I := I) g (fun y => f (y, x.2)) x.1 (P₁ i) (P₁ i) :=
    Finset.sum_congr rfl fun i _ => by
      change hessFun (I := I.prod J) (g.prod h) f x (hleftMap i) (hleftMap i) = _
      rw [hleftEq i]
      exact hessFun_prod_fst g h hU hf hx (P₁ i)
  let hrightMap := fun j : Fin (Module.finrank ℝ F) => P₀ (Fin.natAdd (Module.finrank ℝ E) j)
  have hrightEq : ∀ j, hrightMap j = ((0 : TangentSpace I x.1), P₂ j) := fun j =>
    Fin.addCases_right j
  have hright : (∑ j : Fin (Module.finrank ℝ F),
      hessFun (I := I.prod J) (g.prod h) f x (P₀ (Fin.natAdd (Module.finrank ℝ E) j))
        (P₀ (Fin.natAdd (Module.finrank ℝ E) j))) =
      ∑ j : Fin (Module.finrank ℝ F),
        hessFun (I := J) h (fun z => f (x.1, z)) x.2 (P₂ j) (P₂ j) :=
    Finset.sum_congr rfl fun j _ => by
      change hessFun (I := I.prod J) (g.prod h) f x (hrightMap j) (hrightMap j) = _
      rw [hrightEq j]
      exact hessFun_prod_snd g h hU hf hx (P₂ j)
  rw [hleft, hright]

end ProductLaplacianSplitSection

section BarrierSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma four_mul_finrank_le_bamlerHn (n : ℕ) (hn : 1 ≤ n) :
    4 * (n : ℝ) ≤ bamlerHn n := by
  unfold bamlerHn
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) : DifferentiableAt ℝ (deriv f) 0 := by
  have hdiff_fd : DifferentiableAt ℝ (fun s => fderiv ℝ f s 1) 0 :=
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ))
  have heq : (fun s => fderiv ℝ f s 1) = deriv f := by
    funext s
    exact fderiv_apply_one_eq_deriv
  rwa [heq] at hdiff_fd

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma two_mul_sq_second_deriv_at_zero {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 0) :
    deriv^[2] (fun s => f s ^ 2) 0 = 2 * (deriv f 0) ^ 2 := by
  have hd : (fun s => deriv (fun r => f r ^ 2) s) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => 2 * f s * deriv f s) := by
    filter_upwards [hf.eventually (by simp)] with s hs
    have h1 : DifferentiableAt ℝ f s := hs.differentiableAt (by norm_num)
    exact ((h1.hasDerivAt.pow 2).congr_deriv (by ring)).deriv
  have h1 : HasDerivAt f (deriv f 0) 0 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    (differentiableAt_deriv_of_contDiffAt_two hf).hasDerivAt
  have hd2 : HasDerivAt (fun s => 2 * f s * deriv f s)
      (2 * deriv f 0 * deriv f 0 + 2 * f 0 * deriv (deriv f) 0) 0 :=
    (h1.const_mul 2).mul h2
  change deriv (deriv (fun s => f s ^ 2)) 0 = _
  rw [Filter.EventuallyEq.deriv_eq hd, hd2.deriv, hf0]
  ring

omit [I.Boundaryless] in
private lemma continuousOn_metric_chart_symm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    (x₀ : M) :
    let e := trivializationAt E (TangentSpace I) x₀
    let φ := extChartAt I x₀
    ContinuousOn
      (fun q : (ℝ × E) × E =>
        (S.base.metric q.1.1).inner (φ.symm q.1.2)
          (e.symmL ℝ (φ.symm q.1.2) q.2)
          (e.symmL ℝ (φ.symm q.1.2) q.2))
      ((D.regular ×ˢ φ.target) ×ˢ Set.univ) := by
  intro e φ
  rw [continuousOn_iff_continuous_domRestrict]
  let P := ↥((D.regular ×ˢ φ.target) ×ˢ (Set.univ : Set E))
  have hbase_mem : ∀ q : P, φ.symm q.1.1.2 ∈ e.baseSet := fun q => by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [φ, extChartAt_source] using φ.map_target q.2.1.2
  have htime : Continuous (fun q : P => q.1.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have hcoord : ContinuousOn (fun q : P => q.1.1.2) Set.univ :=
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
  have hbase : Continuous (fun q : P => φ.symm q.1.1.2) := by
    rw [← continuousOn_univ]
    exact (continuousOn_extChartAt_symm x₀).comp hcoord (fun q _ => q.2.1.2)
  have hvec : Continuous (fun q : P =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
        (φ.symm q.1.1.2) (e.symmL ℝ (φ.symm q.1.1.2) q.1.2)) := by
    have htriv : ContinuousOn (fun p : M × E =>
        (⟨p.1, e.symmL ℝ p.1 p.2⟩ : TangentBundle I M)) ((chartAt H x₀).source ×ˢ Set.univ) := by
      have h := e.continuousOn_symm
      rw [TangentBundle.trivializationAt_baseSet] at h
      refine h.congr fun p hp => ?_
      rw [Trivialization.symmL_apply _ (by rw [TangentBundle.trivializationAt_baseSet]; exact hp.1)]
    have hpair : Continuous (fun q : P => (φ.symm q.1.1.2, q.1.2)) :=
      hbase.prodMk (continuous_snd.comp continuous_subtype_val)
    exact htriv.comp_continuous hpair (fun q => by
      refine ⟨?_, Set.mem_univ _⟩
      have hs := hbase_mem q
      rwa [TangentBundle.trivializationAt_baseSet] at hs)
  have heval := hS.smoothMetric.metricTensor_cont.eval_continuous
    (P := P) (τ := fun (q : P) => q.1.1.1) (b := fun (q : P) => φ.symm q.1.1.2)
    htime (fun q => D.regular_subset q.2.1.1) hbase
    (v := fun _i (q : P) => e.symmL ℝ (φ.symm q.1.1.2) q.1.2) (fun _i => hvec)
  refine heval.congr (fun q => ?_)
  rw [Tensor0SBundle.metricTensorField_apply]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma exists_diag_K (n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 < K ∧ 4 * (n : ℝ) * K ^ 6 < bamlerHn n + δ / 2 := by
  let δ₁ : ℝ := min (1 / 2 : ℝ) ((δ / 2) / (28 * (n : ℝ) + 7))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (div_pos (half_pos hδ) (by positivity))
  have hδ₁_le : δ₁ ≤ 1 / 2 := min_le_left _ _
  let K : ℝ := Real.sqrt (1 + δ₁)
  have hK_gt : 1 < K := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hK_sq : K ^ 2 = 1 + δ₁ := Real.sq_sqrt (by linarith)
  have hsq : δ₁ ^ 2 ≤ δ₁ := by nlinarith
  have hcb : δ₁ ^ 3 ≤ δ₁ := by nlinarith
  have hcube : (1 + δ₁) ^ 3 ≤ 1 + 7 * δ₁ := by
    calc
      (1 + δ₁) ^ 3 = 1 + 3 * δ₁ + 3 * δ₁ ^ 2 + δ₁ ^ 3 := by ring
      _ ≤ 1 + 3 * δ₁ + 3 * δ₁ + δ₁ := by linarith
      _ = 1 + 7 * δ₁ := by ring
  have hK6 : K ^ 6 ≤ 1 + 7 * δ₁ := by
    calc
      K ^ 6 = (K ^ 2) ^ 3 := by ring
      _ = (1 + δ₁) ^ 3 := by rw [hK_sq]
      _ ≤ 1 + 7 * δ₁ := hcube
  have hδ₁_frac : 28 * (n : ℝ) * δ₁ < δ / 2 := by
    have h1 : δ₁ ≤ (δ / 2) / (28 * (n : ℝ) + 7) := min_le_right _ _
    have hden : 0 < 28 * (n : ℝ) + 7 := by positivity
    have h2 : δ₁ * (28 * (n : ℝ) + 7) ≤ δ / 2 := (le_div_iff₀ hden).mp h1
    nlinarith
  have hn4 : 4 * (n : ℝ) ≤ bamlerHn n := four_mul_finrank_le_bamlerHn n hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  refine ⟨K, hK_gt, ?_⟩
  calc
    4 * (n : ℝ) * K ^ 6 ≤ 4 * (n : ℝ) * (1 + 7 * δ₁) := by nlinarith
    _ = 4 * (n : ℝ) + 28 * (n : ℝ) * δ₁ := by ring
    _ < 4 * (n : ℝ) + δ / 2 := by linarith
    _ ≤ bamlerHn n + δ / 2 := by linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma metric_inner_nonneg (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [NormedSpace ℝ E] in
private lemma tube_open_Iio {T_reg : Set ℝ} (hT : IsOpen T_reg) {t₀ : ℝ} (ht₀ : t₀ ∈ T_reg)
    {T_z : Set E} (hTz : IsOpen T_z) {z₀ : E} (hz₀ : z₀ ∈ T_z)
    {Sunit : Set E} (hS : IsCompact Sunit)
    (G : (ℝ × E) × E → ℝ) (hG : ContinuousOn G ((T_reg ×ˢ T_z) ×ˢ Set.univ))
    {M : ℝ} (hM : ∀ v ∈ Sunit, G ((t₀, z₀), v) < M) :
    ∃ U_t ∈ 𝓝 t₀, ∃ r > 0, Metric.ball z₀ r ⊆ T_z ∧
      ∀ t ∈ U_t, ∀ z ∈ Metric.ball z₀ r, ∀ v ∈ Sunit, G ((t, z), v) < M := by
  have hV_open : IsOpen (((T_reg ×ˢ T_z) ×ˢ (Set.univ : Set E)) ∩ G ⁻¹' Set.Iio M) :=
    hG.isOpen_inter_preimage ((hT.prod hTz).prod isOpen_univ) isOpen_Iio
  have hV_sub : ({(t₀, z₀)} : Set (ℝ × E)) ×ˢ Sunit ⊆
      (((T_reg ×ˢ T_z) ×ˢ (Set.univ : Set E)) ∩ G ⁻¹' Set.Iio M) := by
    rintro ⟨⟨t, z⟩, v⟩ ⟨htz, hv⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq] at htz
    rw [htz.1, htz.2]
    exact ⟨⟨⟨ht₀, hz₀⟩, Set.mem_univ _⟩, hM v hv⟩
  obtain ⟨W, T_s, hW_open, _hTs, hW_sub, hKTs, hWTs⟩ :=
    generalized_tube_lemma isCompact_singleton hS hV_open hV_sub
  obtain ⟨U_t, hUt, U_z, hUz, hUZ⟩ := mem_nhds_prod_iff.mp
    (hW_open.mem_nhds (hW_sub (Set.mem_singleton _)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hUz (hTz.mem_nhds hz₀))
  refine ⟨U_t, hUt, r, hr_pos, fun _ hz => (hr_sub hz).2, ?_⟩
  intro t ht z hz v hv
  exact (hWTs ⟨hUZ (Set.mk_mem_prod ht (hr_sub hz).1), hKTs hv⟩).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [NormedSpace ℝ E] in
private lemma tube_open_Ioi {T_reg : Set ℝ} (hT : IsOpen T_reg) {t₀ : ℝ} (ht₀ : t₀ ∈ T_reg)
    {Sunit : Set E} (hS : IsCompact Sunit)
    (G₀ : ℝ × E → ℝ) (hG₀ : ContinuousOn G₀ (T_reg ×ˢ Set.univ))
    {c : ℝ} (hc : ∀ v ∈ Sunit, c < G₀ (t₀, v)) :
    ∃ T₂ ∈ 𝓝 t₀, ∀ t ∈ T₂, ∀ v ∈ Sunit, c < G₀ (t, v) := by
  have hV₀_open : IsOpen ((T_reg ×ˢ (Set.univ : Set E)) ∩ G₀ ⁻¹' Set.Ioi c) :=
    hG₀.isOpen_inter_preimage (hT.prod isOpen_univ) isOpen_Ioi
  have hV₀_sub : ({t₀} : Set ℝ) ×ˢ Sunit ⊆
      ((T_reg ×ˢ (Set.univ : Set E)) ∩ G₀ ⁻¹' Set.Ioi c) := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Set.mem_singleton_iff] at ht
    dsimp only at ht hv
    subst t
    exact ⟨⟨ht₀, Set.mem_univ _⟩, hc v hv⟩
  obtain ⟨W₀, T_s, hW₀_open, _hTs, hW₀_sub, hKTs, hWTs⟩ :=
    generalized_tube_lemma isCompact_singleton hS hV₀_open hV₀_sub
  refine ⟨W₀, hW₀_open.mem_nhds (hW₀_sub (Set.mem_singleton t₀)), ?_⟩
  intro t ht v hv
  exact (hWTs ⟨ht, hKTs hv⟩).2

private lemma diag_metric_upper_tube
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) (x₀ : M) {K : ℝ} (hK_gt : 1 < K) :
    let g₀ := S.base.metric t₀
    let e := trivializationAt E (TangentSpace I) x₀
    let φ := extChartAt I x₀
    ∃ (T₁ : Set ℝ) (r : ℝ), T₁ ∈ 𝓝 t₀ ∧ 0 < r ∧ Metric.ball (φ x₀) r ⊆ φ.target ∧
      ∀ t ∈ T₁, ∀ z ∈ Metric.ball (φ x₀) r, ∀ v : E,
        (S.base.metric t).inner (φ.symm z) (e.symmL ℝ (φ.symm z) v)
            (e.symmL ℝ (φ.symm z) v) ≤
          K ^ 2 * g₀.inner x₀ (e.symmL ℝ x₀ v) (e.symmL ℝ x₀ v) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨α_t, β_t, ht_Ioo, hwin_t⟩ := D.exists_Icc_regular ht₀
  let T_reg : Set ℝ := Set.Ioo α_t β_t
  have hT_reg_open : IsOpen T_reg := isOpen_Ioo
  have hT_reg_sub : T_reg ⊆ D.regular := fun _ ht => hwin_t ⟨ht.1.le, ht.2.le⟩
  have ht₀_T : t₀ ∈ T_reg := ht_Ioo
  let g₀ : SmoothRiemannianMetric I M := S.base.metric t₀
  let e := trivializationAt E (TangentSpace I) x₀
  let φ := extChartAt I x₀
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := metricChartEuclideanEquiv g₀ x₀
  let Sunit : Set E := A ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hSunit_compact : IsCompact Sunit :=
    A.toHomeomorph.isCompact_preimage.mpr (isCompact_sphere _ _)
  let G : (ℝ × E) × E → ℝ := fun q =>
    (S.base.metric q.1.1).inner (φ.symm q.1.2)
      (e.symmL ℝ (φ.symm q.1.2) q.2) (e.symmL ℝ (φ.symm q.1.2) q.2)
  have hG_cont : ContinuousOn G ((T_reg ×ˢ φ.target) ×ˢ Set.univ) :=
    (continuousOn_metric_chart_symm S hS x₀).mono
      (Set.prod_mono (Set.prod_mono hT_reg_sub Subset.rfl) Subset.rfl)
  have hM : ∀ v ∈ Sunit, G ((t₀, φ x₀), v) < K ^ 2 := by
    intro v hv
    have hnorm1 : ‖A v‖ = 1 := by simpa [Sunit, Metric.mem_sphere, dist_zero_right] using hv
    have hGeq : G ((t₀, φ x₀), v) = 1 := by
      dsimp only [G]
      rw [φ.left_inv (mem_extChartAt_source (I := I) x₀)]
      have hnA := metricChartEuclideanEquiv_norm g₀ x₀ v
      rw [← Real.sq_sqrt (metric_inner_nonneg g₀ x₀ (e.symmL ℝ x₀ v)), ← hnA]
      change ‖A v‖ ^ 2 = 1
      rw [hnorm1, one_pow]
    rw [hGeq]
    nlinarith [hK_gt]
  obtain ⟨U_t, hUt, r, hr_pos, hr_sub, htube⟩ :=
    tube_open_Iio hT_reg_open ht₀_T (isOpen_extChartAt_target (I := I) x₀)
      ((extChartAt I x₀).map_source (mem_extChartAt_source (I := I) x₀))
      hSunit_compact G hG_cont hM
  refine ⟨U_t, r, hUt, hr_pos, hr_sub, ?_⟩
  intro t ht z hz v
  by_cases hv0 : A v = 0
  · have hv : v = 0 := A.injective (hv0.trans (map_zero A).symm)
    subst v
    simp only [map_zero, mul_zero, le_refl]
  · let c : ℝ := ‖A v‖
    have hc : 0 < c := norm_pos_iff.mpr hv0
    let u : E := c⁻¹ • v
    have hu : u ∈ Sunit := by
      simp only [Sunit, Set.mem_preimage, Metric.mem_sphere, dist_zero_right, u, map_smul,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      exact inv_mul_cancel₀ hc.ne'
    have hGu : G ((t, z), u) ≤ K ^ 2 := (htube t ht z hz u hu).le
    have hg₀u : g₀.inner x₀ (e.symmL ℝ x₀ u) (e.symmL ℝ x₀ u) = 1 := by
      have hnA := metricChartEuclideanEquiv_norm g₀ x₀ u
      have hnorm1 : ‖A u‖ = 1 := by simpa [Sunit, Metric.mem_sphere, dist_zero_right] using hu
      rw [← Real.sq_sqrt (metric_inner_nonneg g₀ x₀ (e.symmL ℝ x₀ u)), ← hnA]
      change ‖A u‖ ^ 2 = 1
      rw [hnorm1, one_pow]
    have hvu : v = c • u := by simp [u, smul_smul, hc.ne']
    have h1s : (S.base.metric t).inner (φ.symm z) (e.symmL ℝ (φ.symm z) v)
        (e.symmL ℝ (φ.symm z) v) = c * (c * G ((t, z), u)) := by
      rw [hvu]
      simp [G]
    have h2s : g₀.inner x₀ (e.symmL ℝ x₀ v) (e.symmL ℝ x₀ v) = c * (c * 1) := by
      rw [hvu]
      simp [hg₀u]
    rw [h1s, h2s]
    calc
      c * (c * G ((t, z), u)) ≤ c * (c * K ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGu hc.le) hc.le
      _ = K ^ 2 * (c * (c * 1)) := by ring

omit [I.Boundaryless] in
private lemma diag_metric_lower_tube
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) (x₀ : M) {K : ℝ} (hK_gt : 1 < K) :
    let g₀ := S.base.metric t₀
    let e := trivializationAt E (TangentSpace I) x₀
    ∃ T₂ : Set ℝ, T₂ ∈ 𝓝 t₀ ∧ ∀ t ∈ T₂, ∀ v : E,
      g₀.inner x₀ (e.symmL ℝ x₀ v) (e.symmL ℝ x₀ v) ≤
        K ^ 2 * (S.base.metric t).inner x₀ (e.symmL ℝ x₀ v) (e.symmL ℝ x₀ v) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨α_t, β_t, ht_Ioo, hwin_t⟩ := D.exists_Icc_regular ht₀
  let T_reg : Set ℝ := Set.Ioo α_t β_t
  have hT_reg_open : IsOpen T_reg := isOpen_Ioo
  have hT_reg_sub : T_reg ⊆ D.regular := fun _ ht => hwin_t ⟨ht.1.le, ht.2.le⟩
  have ht₀_T : t₀ ∈ T_reg := ht_Ioo
  let g₀ : SmoothRiemannianMetric I M := S.base.metric t₀
  let e := trivializationAt E (TangentSpace I) x₀
  let φ := extChartAt I x₀
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := metricChartEuclideanEquiv g₀ x₀
  let Sunit : Set E := A ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hSunit_compact : IsCompact Sunit :=
    A.toHomeomorph.isCompact_preimage.mpr (isCompact_sphere _ _)
  let G₀ : ℝ × E → ℝ := fun q =>
    (S.base.metric q.1).inner x₀ (e.symmL ℝ x₀ q.2) (e.symmL ℝ x₀ q.2)
  have hG₀_cont : ContinuousOn G₀ (T_reg ×ˢ Set.univ) := by
    have hG_cont : ContinuousOn (fun q : (ℝ × E) × E =>
        (S.base.metric q.1.1).inner (φ.symm q.1.2)
          (e.symmL ℝ (φ.symm q.1.2) q.2) (e.symmL ℝ (φ.symm q.1.2) q.2))
        ((T_reg ×ˢ φ.target) ×ˢ Set.univ) :=
      (continuousOn_metric_chart_symm S hS x₀).mono
        (Set.prod_mono (Set.prod_mono hT_reg_sub Subset.rfl) Subset.rfl)
    have hcomp : ContinuousOn (fun q : ℝ × E =>
        (S.base.metric q.1).inner (φ.symm (φ x₀))
          (e.symmL ℝ (φ.symm (φ x₀)) q.2) (e.symmL ℝ (φ.symm (φ x₀)) q.2))
        (T_reg ×ˢ Set.univ) :=
      hG_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        (fun q hq =>
          ⟨⟨hq.1, (extChartAt I x₀).map_source (mem_extChartAt_source (I := I) x₀)⟩,
            Set.mem_univ _⟩)
    refine hcomp.congr (fun q _ => ?_)
    dsimp only [G₀]
    rw [φ.left_inv (mem_extChartAt_source (I := I) x₀)]
  have hc : ∀ v ∈ Sunit, 1 / K ^ 2 < G₀ (t₀, v) := by
    intro v hv
    have hnorm1 : ‖A v‖ = 1 := by simpa [Sunit, Metric.mem_sphere, dist_zero_right] using hv
    have hGeq : G₀ (t₀, v) = 1 := by
      dsimp only [G₀]
      have hnA := metricChartEuclideanEquiv_norm g₀ x₀ v
      rw [← Real.sq_sqrt (metric_inner_nonneg g₀ x₀ (e.symmL ℝ x₀ v)), ← hnA]
      change ‖A v‖ ^ 2 = 1
      rw [hnorm1, one_pow]
    rw [hGeq, div_lt_one (by positivity)]
    nlinarith [hK_gt]
  obtain ⟨T₂, hT₂, htube⟩ := tube_open_Ioi hT_reg_open ht₀_T hSunit_compact G₀ hG₀_cont hc
  refine ⟨T₂, hT₂, ?_⟩
  intro t ht v
  by_cases hv0 : A v = 0
  · have hv : v = 0 := A.injective (hv0.trans (map_zero A).symm)
    subst v
    simp only [map_zero, mul_zero, le_refl]
  · let c : ℝ := ‖A v‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hv0
    let u : E := c⁻¹ • v
    have hu : u ∈ Sunit := by
      simp only [Sunit, Set.mem_preimage, Metric.mem_sphere, dist_zero_right, u, map_smul,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      exact inv_mul_cancel₀ hc_pos.ne'
    have hGu : 1 / K ^ 2 ≤ G₀ (t, u) := (htube t ht u hu).le
    have hKu : 1 ≤ K ^ 2 * G₀ (t, u) := by
      have hden : (0 : ℝ) < K ^ 2 := by positivity
      simpa [mul_comm] using (div_le_iff₀ hden).mp hGu
    have hg₀u : g₀.inner x₀ (e.symmL ℝ x₀ u) (e.symmL ℝ x₀ u) = 1 := by
      have hnA := metricChartEuclideanEquiv_norm g₀ x₀ u
      have hnorm1 : ‖A u‖ = 1 := by simpa [Sunit, Metric.mem_sphere, dist_zero_right] using hu
      rw [← Real.sq_sqrt (metric_inner_nonneg g₀ x₀ (e.symmL ℝ x₀ u)), ← hnA]
      change ‖A u‖ ^ 2 = 1
      rw [hnorm1, one_pow]
    have hvu : v = c • u := by simp [u, smul_smul, hc_pos.ne']
    have h1s : g₀.inner x₀ (e.symmL ℝ x₀ v) (e.symmL ℝ x₀ v) = c * (c * 1) := by
      rw [hvu]
      simp [hg₀u]
    have h2s : (S.base.metric t).inner x₀ (e.symmL ℝ x₀ v) (e.symmL ℝ x₀ v) =
        c * (c * G₀ (t, u)) := by
      rw [hvu]
      simp [G₀]
    rw [h1s, h2s]
    calc
      c * (c * 1) = c * (1 * c) := by ring
      _ ≤ c * (K ^ 2 * G₀ (t, u) * c) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKu hc_pos.le) hc_pos.le
      _ = K ^ 2 * (c * (c * G₀ (t, u))) := by ring

private lemma exists_diag_dist_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) (x₀ : M) {K : ℝ} (hK_gt : 1 < K) :
    let g₀ := S.base.metric t₀
    let φ := extChartAt I x₀
    let A := metricChartEuclideanEquiv g₀ x₀
    ∃ (T : Set ℝ) (U : Set M), T ∈ 𝓝 t₀ ∧ U ∈ 𝓝 x₀ ∧
      ∀ t ∈ T, ∀ x ∈ U, ∀ y ∈ U,
        (riemannianEDistOf (I := I) (S.base.metric t) x y).toReal ^ 2 ≤
          K ^ 6 * ∑ i : Fin (Module.finrank ℝ E), (A (φ x) i - A (φ y) i) ^ 2 := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt
  let g₀ : SmoothRiemannianMetric I M := S.base.metric t₀
  let e := trivializationAt E (TangentSpace I) x₀
  let φ := extChartAt I x₀
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := metricChartEuclideanEquiv g₀ x₀
  obtain ⟨T₁, r, hT₁, hr_pos, hr_sub, h_upper_all⟩ :=
    diag_metric_upper_tube S hS ht₀ x₀ hK_gt
  obtain ⟨T₂, hT₂, h_lower_all⟩ :=
    diag_metric_lower_tube S hS ht₀ x₀ hK_gt
  have hU_nhds : φ ⁻¹' Metric.ball (φ x₀) r ∩ (chartAt H x₀).source ∈ 𝓝 x₀ := by
    have hφ_cont : ContinuousAt φ x₀ :=
      (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).continuousOn.continuousAt
        (by simpa [φ, extChartAt_source] using chart_source_mem_nhds H x₀)
    have hpre : φ ⁻¹' Metric.ball (φ x₀) r ∈ 𝓝 x₀ :=
      hφ_cont.preimage_mem_nhds (Metric.ball_mem_nhds (φ x₀) hr_pos)
    exact inter_mem hpre (chart_source_mem_nhds H x₀)
  refine ⟨T₁ ∩ T₂, φ ⁻¹' Metric.ball (φ x₀) r ∩ (chartAt H x₀).source,
    inter_mem hT₁ hT₂, hU_nhds, ?_⟩
  intro t ht x hx y hy
  have hseg : segment ℝ (φ x) (φ y) ⊆ φ.target :=
    ((convex_ball (φ x₀) r).segment_subset hx.1 hy.1).trans hr_sub
  have hx_src : x ∈ φ.source := by simpa only [φ, extChartAt_source] using hx.2
  have hy_src : y ∈ φ.source := by simpa only [φ, extChartAt_source] using hy.2
  have h_inner_seg : ∀ z ∈ segment ℝ (φ x) (φ y), ∀ v : TangentSpace I x₀,
      let q := φ.symm z
      Real.sqrt ((S.base.metric t).inner q
        (e.symmL ℝ q (e.continuousLinearMapAt ℝ x₀ v))
        (e.symmL ℝ q (e.continuousLinearMapAt ℝ x₀ v))) ≤
        K ^ 2 * Real.sqrt ((S.base.metric t).inner x₀ v v) := by
    intro z hz v
    let vE : E := e.continuousLinearMapAt ℝ x₀ v
    have hz_ball : z ∈ Metric.ball (φ x₀) r := (convex_ball (φ x₀) r).segment_subset hx.1 hy.1 hz
    have h1 := h_upper_all t ht.1 z hz_ball vE
    have h2 := h_lower_all t ht.2 vE
    have hv_eq : e.symmL ℝ x₀ vE = v :=
      e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' x₀) v
    rw [hv_eq] at h2
    have h3 : (S.base.metric t).inner (φ.symm z) (e.symmL ℝ (φ.symm z) vE)
        (e.symmL ℝ (φ.symm z) vE) ≤
        (K ^ 2) ^ 2 * (S.base.metric t).inner x₀ v v := by
      have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
      calc
        (S.base.metric t).inner (φ.symm z) (e.symmL ℝ (φ.symm z) vE)
            (e.symmL ℝ (φ.symm z) vE)
          ≤ K ^ 2 * g₀.inner x₀ (e.symmL ℝ x₀ vE) (e.symmL ℝ x₀ vE) := h1
        _ = K ^ 2 * g₀.inner x₀ v v := by rw [hv_eq]
        _ ≤ K ^ 2 * (K ^ 2 * (S.base.metric t).inner x₀ v v) :=
            mul_le_mul_of_nonneg_left (by simpa [hv_eq] using h2) hK2
        _ = (K ^ 2) ^ 2 * (S.base.metric t).inner x₀ v v := by ring
    calc
      Real.sqrt ((S.base.metric t).inner (φ.symm z) (e.symmL ℝ (φ.symm z) vE)
          (e.symmL ℝ (φ.symm z) vE))
        ≤ Real.sqrt ((K ^ 2) ^ 2 * (S.base.metric t).inner x₀ v v) := Real.sqrt_le_sqrt h3
      _ = K ^ 2 * Real.sqrt ((S.base.metric t).inner x₀ v v) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg K)]
  have h_edist := riemannianEDistOf_symm_chart_le_of_segment
    (S.base.metric t) x₀ (sq_nonneg K) hseg h_inner_seg
  rw [φ.left_inv hx_src, φ.left_inv hy_src] at h_edist
  let wE : E := φ y - φ x
  let w : TangentSpace I x₀ := e.symmL ℝ x₀ wE
  have h_sqrt_t : Real.sqrt ((S.base.metric t).inner x₀ w w) ≤
      K * Real.sqrt (g₀.inner x₀ w w) := by
    have h1 : (S.base.metric t).inner x₀ w w ≤ K ^ 2 * g₀.inner x₀ w w := by
      have h_u := h_upper_all t ht.1 (φ x₀) (Metric.mem_ball_self hr_pos) wE
      change (S.base.metric t).inner ((extChartAt I x₀).symm (extChartAt I x₀ x₀))
          (e.symmL ℝ ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) wE)
          (e.symmL ℝ ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) wE) ≤
        K ^ 2 * g₀.inner x₀ (e.symmL ℝ x₀ wE) (e.symmL ℝ x₀ wE) at h_u
      rwa [(extChartAt I x₀).left_inv (mem_extChartAt_source (I := I) x₀)] at h_u
    calc
      Real.sqrt ((S.base.metric t).inner x₀ w w)
        ≤ Real.sqrt (K ^ 2 * g₀.inner x₀ w w) := Real.sqrt_le_sqrt h1
      _ = K * Real.sqrt (g₀.inner x₀ w w) := by
        rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_pos.le]
  have h_edist2 : riemannianEDistOf (I := I) (S.base.metric t) x y ≤
      ENNReal.ofReal (K ^ 3 * ‖A wE‖) := by
    have hw_norm : Real.sqrt (g₀.inner x₀ w w) = ‖A wE‖ :=
      (metricChartEuclideanEquiv_norm g₀ x₀ wE).symm
    have h_mul : K ^ 2 * Real.sqrt ((S.base.metric t).inner x₀ w w) ≤ K ^ 3 * ‖A wE‖ := by
      rw [← hw_norm]
      calc
        K ^ 2 * Real.sqrt ((S.base.metric t).inner x₀ w w)
          ≤ K ^ 2 * (K * Real.sqrt (g₀.inner x₀ w w)) :=
            mul_le_mul_of_nonneg_left h_sqrt_t (sq_nonneg K)
        _ = K ^ 3 * Real.sqrt (g₀.inner x₀ w w) := by ring
    calc
      riemannianEDistOf (I := I) (S.base.metric t) x y
        ≤ ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (Real.sqrt ((S.base.metric t).inner x₀ w w)) :=
          h_edist
      _ = ENNReal.ofReal (K ^ 2 * Real.sqrt ((S.base.metric t).inner x₀ w w)) :=
          (ENNReal.ofReal_mul (sq_nonneg K)).symm
      _ ≤ ENNReal.ofReal (K ^ 3 * ‖A wE‖) := ENNReal.ofReal_le_ofReal h_mul
  have h_real : (riemannianEDistOf (I := I) (S.base.metric t) x y).toReal ≤ K ^ 3 * ‖A wE‖ := by
    have hfin : riemannianEDistOf (I := I) (S.base.metric t) x y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_edist2
    have hr := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 h_edist2
    rwa [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hK_pos.le 3) (norm_nonneg _))] at hr
  have h_sq : (riemannianEDistOf (I := I) (S.base.metric t) x y).toReal ^ 2 ≤
      (K ^ 3 * ‖A wE‖) ^ 2 :=
    (sq_le_sq₀ ENNReal.toReal_nonneg
      (mul_nonneg (pow_nonneg hK_pos.le 3) (norm_nonneg _))).2 h_real
  have hnorm_sum : ‖A wE‖ ^ 2 = ∑ i : Fin n, (A (φ x) i - A (φ y) i) ^ 2 := by
    have hAw : A wE = A (φ y) - A (φ x) := by simp [wE, map_sub]
    rw [hAw, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring
  calc
    (riemannianEDistOf (I := I) (S.base.metric t) x y).toReal ^ 2
      ≤ (K ^ 3 * ‖A wE‖) ^ 2 := h_sq
    _ = K ^ 6 * ‖A wE‖ ^ 2 := by ring
    _ = K ^ 6 * ∑ i : Fin n, (A (φ x) i - A (φ y) i) ^ 2 := by rw [hnorm_sum]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma hasDerivAt_extChartAt_comp {x₀ : M} {γ : ℝ → M}
    (hγ0 : γ 0 = x₀) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    HasDerivAt (extChartAt I x₀ ∘ γ) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) 0 := by
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := hγ.contMDiffAt.mdifferentiableAt (by simp)
  have hφ_mf : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x₀) (γ 0) (ContinuousLinearMap.id ℝ E) := by
    have h := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x₀)).hasMFDerivAt
    rw [mfderiv_extChartAt_self (I := I) (x := x₀)] at h
    rwa [hγ0]
  have h1 := hφ_mf.comp 0 hγ_md.hasMFDerivAt
  have h1f : HasFDerivAt (extChartAt I x₀ ∘ γ)
      ((ContinuousLinearMap.id ℝ E).comp (mfderiv 𝓘(ℝ, ℝ) I γ 0)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp h1
  exact h1f.hasDerivAt.congr_deriv rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private lemma exists_distSq_upper_barrier_diag
    [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) (x₀ : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℝ → M × M → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × (M × M) => b q.1 q.2) ∧
      (∀ᶠ q : ℝ × (M × M) in 𝓝 (t₀, (x₀, x₀)),
        (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2 ≤ b q.1 q.2) ∧
      b t₀ (x₀, x₀) = 0 ∧
      HasDerivAt (fun t => b t (x₀, x₀)) 0 t₀ ∧
      laplacianAt (I := I.prod I) (flowG (S.prod S)) t₀ (b t₀) (x₀, x₀) <
        bamlerHn (Module.finrank ℝ E) + δ / 2 := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨K, hK_gt, hK6_bound⟩ := exists_diag_K n hn_pos hδ
  obtain ⟨T_nb, U_nb, hT_nb, hU_nb, h_dist_bound⟩ := exists_diag_dist_bound S hS ht₀ x₀ hK_gt
  let g₀ : SmoothRiemannianMetric I M := S.base.metric t₀
  let e := trivializationAt E (TangentSpace I) x₀
  let φ := extChartAt I x₀
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := metricChartEuclideanEquiv g₀ x₀
  let ψ : Fin n → M → ℝ := fun i z => A (φ z) i - A (φ x₀) i
  let b_loc : M × M → ℝ := fun p => K ^ 6 * ∑ i : Fin n, (ψ i p.1 - ψ i p.2) ^ 2
  let U₀ : Set M := (chartAt H x₀).source
  have hU₀ : IsOpen U₀ := (chartAt H x₀).open_source
  have hx₀U₀ : x₀ ∈ U₀ := mem_chart_source H x₀
  have hψ_smooth : ∀ i : Fin n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (ψ i) U₀ := fun i => by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ U₀ := contMDiffOn_extChartAt
    have hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ A := A.contDiff.contMDiff
    have hpi : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞
        (fun v : EuclideanSpace ℝ (Fin n) => v i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contMDiff
    exact ((hpi.comp hA).comp_contMDiffOn hφ).sub contMDiffOn_const
  have hb_loc_smooth : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ b_loc (U₀ ×ˢ U₀) := by
    refine contMDiffOn_const.mul ?_
    have hterm : ∀ i : Fin n, ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : M × M => (ψ i p.1 - ψ i p.2) ^ 2) (U₀ ×ˢ U₀) := fun i =>
      (((hψ_smooth i).comp contMDiffOn_fst (fun _ hp => hp.1)).sub
        ((hψ_smooth i).comp contMDiffOn_snd (fun _ hp => hp.2))).pow 2
    suffices hs : ∀ s : Finset (Fin n), ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : M × M => ∑ i ∈ s, (ψ i p.1 - ψ i p.2) ^ 2) (U₀ ×ˢ U₀) from hs Finset.univ
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using (contMDiffOn_const : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun _ : M × M => (0 : ℝ)) (U₀ ×ˢ U₀))
    · intro a s ha ih
      have hsum := (hterm a).add ih
      refine hsum.congr (fun p _ => ?_)
      simp only [Finset.sum_insert ha, Pi.add_apply]
  obtain ⟨b₀, hb₀_smooth, hb₀_germ⟩ :=
    exists_smooth_germ (I := I.prod I) (hU₀.prod hU₀)
      (Set.mk_mem_prod hx₀U₀ hx₀U₀) hb_loc_smooth
  refine ⟨fun _ p => b₀ p, hb₀_smooth.comp contMDiff_snd, ?_, ?_, hasDerivAt_const t₀ _, ?_⟩
  · have hq_nhds : T_nb ×ˢ (U_nb ×ˢ U_nb) ∈ 𝓝 (t₀, (x₀, x₀)) :=
      prod_mem_nhds hT_nb (prod_mem_nhds hU_nb hU_nb)
    filter_upwards [hq_nhds, continuous_snd.continuousAt.eventually hb₀_germ] with q hq hgerm
    rw [hgerm]
    have hdist := h_dist_bound q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2
    refine hdist.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [ψ]
    ring
  · dsimp only
    rw [hb₀_germ.eq_of_nhds]
    simp [b_loc]
  · -- Compute Δ_{(g₀ ⊕ g₀)} b₀ (x₀, x₀) = 4 * n * K^6
    let : EMetricSpace M := inducedEMetricSpace (I := I) g₀
    let : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
    let data := inducedMetricSpace_riemannian (I := I) (M := M) g₀
    let : IsRiemannianManifold I M := data.1
    let hEnorm : IsMetricNorm (I := I) g₀ := data.2.1
    let : IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z) := data.2.2
    let : CompleteSpace M :=
      @completeSpace_of_isComplete_univ M (inferInstance)
        (@IsCompact.isComplete M (inferInstance) Set.univ isCompact_univ)
    let P : Fin n → TangentSpace I x₀ :=
      fun j => metricEuclideanFrame g₀ x₀ (EuclideanSpace.single j 1)
    have hP : ∀ j k, g₀.inner x₀ (P j) (P k) = if j = k then (1 : ℝ) else 0 := by
      intro j k
      dsimp only [P]
      rw [metricEuclideanFrame_inner]
      simpa only [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite j k
    have hsplit : laplacianAt (I := I.prod I) (flowG (S.prod S)) t₀ b₀ (x₀, x₀) =
        laplacian (I := I) (leviCivitaConnection (I := I) g₀) g₀ (fun y => b₀ (y, x₀)) x₀ +
          laplacian (I := I) (leviCivitaConnection (I := I) g₀) g₀ (fun z => b₀ (x₀, z)) x₀ := by
      change laplacian (I := I.prod I) (leviCivitaConnection (I := I.prod I) (g₀.prod g₀))
          (g₀.prod g₀) b₀ (x₀, x₀) = _
      exact laplacian_prod_eq_add_of_contMDiffOn g₀ g₀ isOpen_univ hb₀_smooth.contMDiffOn
        (Set.mem_univ _)
    have hderiv_ψ : ∀ j i : Fin n,
        let γ := intrinsicGeodesic (I := I) g₀ hEnorm x₀ (P j)
        deriv (ψ i ∘ γ) 0 = if i = j then (1 : ℝ) else 0 := by
      intro j i γ
      have hγ0 : γ 0 = x₀ := intrinsicGeodesic_zero g₀ hEnorm x₀ (P j)
      have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff g₀ hEnorm x₀ (P j)
      have hγ_mf : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = (P j : E) :=
        eq_of_heq (heq_mfderiv_zero_of_eq hγ0
          (intrinsicGeodesic_mfderiv_zero (I := I) g₀ hEnorm x₀ (P j)))
      let L : E →L[ℝ] ℝ :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (A : E →L[ℝ] _)
      have hψ_comp : HasDerivAt (ψ i ∘ γ) (L (P j : E)) 0 := by
        have hφγ : HasDerivAt (φ ∘ γ) (P j : E) 0 := by
          simpa only [hγ_mf] using hasDerivAt_extChartAt_comp hγ0 hγ_smooth
        have hL0 : HasDerivAt (fun s => L ((φ ∘ γ) s) - A (φ x₀) i)
            ((L.comp (ContinuousLinearMap.toSpanSingleton ℝ (P j : E))) 1) 0 :=
          (L.hasFDerivAt.comp 0 hφγ.hasFDerivAt).hasDerivAt.sub_const (A (φ x₀) i)
        have hL : HasDerivAt (fun s => L ((φ ∘ γ) s) - A (φ x₀) i) (L (P j : E)) 0 :=
          hL0.congr_deriv (by
            change L ((ContinuousLinearMap.toSpanSingleton ℝ (P j : E)) 1) = L (P j : E)
            rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul])
        exact hL
      rw [hψ_comp.deriv]
      have he_id : ∀ w : E, e.continuousLinearMapAt ℝ x₀ w = w := by
        intro w
        have hsymm_self : e.symmL ℝ x₀ w = w := by
          dsimp only [e]
          rw [TangentBundle.symmL_trivializationAt (mem_chart_source H x₀),
            mfderivWithin_range_extChartAt_symm]
          rfl
        have hclm := e.continuousLinearMapAt_symmL (R := ℝ)
          (FiberBundle.mem_baseSet_trivializationAt' x₀) w
        simpa only [hsymm_self] using hclm
      have hAP : A (P j : E) = EuclideanSpace.single j 1 := by
        have hsymm := metricChartEuclideanEquiv_symm_apply g₀ x₀ (EuclideanSpace.single j 1)
        have h1 : A ((e.continuousLinearMapAt ℝ x₀) (P j)) = EuclideanSpace.single j 1 := by
          dsimp only [P]
          rw [← hsymm, A.apply_symm_apply]
        have heP := he_id (P j : E)
        change e.continuousLinearMapAt ℝ x₀ (P j) = P j at heP
        rwa [heP] at h1
      change (A (P j : E)) i = if i = j then (1 : ℝ) else 0
      rw [hAP]
      simp [eq_comm]
    have hlap_slice : ∀ (b_sl : M → ℝ),
        (b_sl =ᶠ[𝓝 x₀] (fun z => K ^ 6 * ∑ i : Fin n, (ψ i z) ^ 2)) →
        ContMDiff I 𝓘(ℝ, ℝ) ∞ b_sl →
        laplacian (I := I) (leviCivitaConnection (I := I) g₀) g₀ b_sl x₀ = 2 * (n : ℝ) * K ^ 6 := by
      intro b_sl hgerm hb_sl
      rw [laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal g₀ isOpen_univ hb_sl.contMDiffOn
        (Set.mem_univ x₀) P hP]
      have hterm : ∀ j : Fin n,
          hessFun (I := I) g₀ b_sl x₀ (P j) (P j) = 2 * K ^ 6 := by
        intro j
        let γ := intrinsicGeodesic (I := I) g₀ hEnorm x₀ (P j)
        have hγ0 : γ 0 = x₀ := intrinsicGeodesic_zero g₀ hEnorm x₀ (P j)
        have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff g₀ hEnorm x₀ (P j)
        have hγ_geo : IsGeodesic (I := I) g₀ γ := intrinsicGeodesic_isGeodesic g₀ hEnorm x₀ (P j)
        have hγv : HEq (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (P j) :=
          heq_mfderiv_zero_of_eq hγ0 (intrinsicGeodesic_mfderiv_zero (I := I) g₀ hEnorm x₀ (P j))
        have h2 := deriv2_comp_geo (I := I) g₀ hb_sl hγ_smooth hγ_geo 0
        have hcongr := hessFun_congr_point g₀ (f := b_sl) hγ0 hγv
        have hev : (b_sl ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
            (fun s => K ^ 6 * ∑ i : Fin n, (ψ i (γ s)) ^ 2) := by
          have htend : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x₀) :=
            hγ0 ▸ hγ_smooth.continuous.continuousAt.tendsto
          exact htend.eventually hgerm
        have hψ_c2 : ∀ i : Fin n, ContDiffAt ℝ 2 (ψ i ∘ γ) 0 := fun i => by
          have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (ψ i ∘ γ) 0 := by
            have hγU : γ 0 ∈ U₀ := by rw [hγ0]; exact hx₀U₀
            exact ((hψ_smooth i).contMDiffAt (hU₀.mem_nhds hγU)).comp 0 hγ_smooth.contMDiffAt
          exact (contMDiffAt_iff_contDiffAt.mp hc).of_le (by norm_num)
        have hsum_d2 : deriv^[2] (fun s => K ^ 6 * ∑ i : Fin n, (ψ i (γ s)) ^ 2) 0 =
            K ^ 6 * ∑ i : Fin n, deriv^[2] (fun s => (ψ i (γ s)) ^ 2) 0 := by
          have hfin : ∀ i : Fin n, ContDiffAt ℝ 2 (fun s => (ψ i (γ s)) ^ 2) 0 :=
            fun i => (hψ_c2 i).pow 2
          have hd1 : (fun s => deriv (fun r => K ^ 6 * ∑ i : Fin n, (ψ i (γ r)) ^ 2) s) =ᶠ[𝓝 0]
              (fun s => K ^ 6 * ∑ i : Fin n, deriv (fun r => (ψ i (γ r)) ^ 2) s) := by
            filter_upwards [Filter.eventually_all.mpr fun i =>
                (hfin i).eventually (by simp)] with s hs
            have hdiff_i : ∀ i : Fin n, DifferentiableAt ℝ (fun r => (ψ i (γ r)) ^ 2) s :=
              fun i => (hs i).differentiableAt (by norm_num)
            have hsumd := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n)))
              (A := fun i r => (ψ i (γ r)) ^ 2)
              (A' := fun i => deriv (fun r => (ψ i (γ r)) ^ 2) s)
              (fun i _ => (hdiff_i i).hasDerivAt)
            have hsumd' : HasDerivAt (fun r => K ^ 6 * ∑ i : Fin n, (ψ i (γ r)) ^ 2)
                (K ^ 6 * ∑ i : Fin n, deriv (fun r => (ψ i (γ r)) ^ 2) s) s := by
              simpa only [Finset.sum_apply] using hsumd.const_mul (K ^ 6)
            exact hsumd'.deriv
          have hdiff2 : ∀ i : Fin n, DifferentiableAt ℝ (deriv (fun r => (ψ i (γ r)) ^ 2)) 0 :=
            fun i => differentiableAt_deriv_of_contDiffAt_two (hfin i)
          change deriv (deriv (fun s => K ^ 6 * ∑ i : Fin n, (ψ i (γ s)) ^ 2)) 0 = _
          rw [Filter.EventuallyEq.deriv_eq hd1]
          have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n)))
            (A := fun i s => deriv (fun r => (ψ i (γ r)) ^ 2) s)
            (A' := fun i => deriv^[2] (fun s => (ψ i (γ s)) ^ 2) 0)
            (fun i _ => (hdiff2 i).hasDerivAt)
          have hs' : HasDerivAt (fun s => K ^ 6 * ∑ i : Fin n, deriv (fun r => (ψ i (γ r)) ^ 2) s)
              (K ^ 6 * ∑ i : Fin n, deriv^[2] (fun s => (ψ i (γ s)) ^ 2) 0) 0 := by
            simpa only [Finset.sum_apply] using hs.const_mul (K ^ 6)
          exact hs'.deriv
        have hψ0 : ∀ i : Fin n, (ψ i ∘ γ) 0 = 0 := fun i => by
          change A (φ (γ 0)) i - A (φ x₀) i = 0
          rw [hγ0, sub_self]
        calc
          hessFun (I := I) g₀ b_sl x₀ (P j) (P j)
            = hessFun (I := I) g₀ b_sl (γ 0)
                (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) := hcongr.symm
          _ = deriv^[2] (b_sl ∘ γ) 0 := h2.symm
          _ = deriv^[2] (fun s => K ^ 6 * ∑ i : Fin n, (ψ i (γ s)) ^ 2) 0 :=
              Filter.EventuallyEq.deriv_eq hev.deriv
          _ = K ^ 6 * ∑ i : Fin n, deriv^[2] (fun s => (ψ i (γ s)) ^ 2) 0 := hsum_d2
          _ = K ^ 6 * ∑ i : Fin n, 2 * (deriv (ψ i ∘ γ) 0) ^ 2 := by
              congr 1
              exact Finset.sum_congr rfl fun i _ =>
                two_mul_sq_second_deriv_at_zero (hψ_c2 i) (hψ0 i)
          _ = K ^ 6 * ∑ i : Fin n, 2 * (if i = j then (1 : ℝ) else 0) ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hderiv_ψ j i]
          _ = K ^ 6 * 2 := by simp
          _ = 2 * K ^ 6 := by ring
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
      ring
    have hleft_lap : laplacian (I := I) (leviCivitaConnection (I := I) g₀) g₀
        (fun y => b₀ (y, x₀)) x₀ = 2 * (n : ℝ) * K ^ 6 := by
      refine hlap_slice (fun y => b₀ (y, x₀)) ?_
        (hb₀_smooth.comp (contMDiff_id.prodMk contMDiff_const))
      have hev := (continuous_id.prodMk continuous_const).continuousAt.eventually hb₀_germ
      filter_upwards [hev] with y hy
      simp only [id_eq] at hy
      rw [hy]
      dsimp only [b_loc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [ψ]
      simp only [sub_self]
      ring
    have hright_lap : laplacian (I := I) (leviCivitaConnection (I := I) g₀) g₀
        (fun z => b₀ (x₀, z)) x₀ = 2 * (n : ℝ) * K ^ 6 := by
      refine hlap_slice (fun z => b₀ (x₀, z)) ?_
        (hb₀_smooth.comp (contMDiff_const.prodMk contMDiff_id))
      have hev := (continuous_const.prodMk continuous_id).continuousAt.eventually hb₀_germ
      filter_upwards [hev] with z hz
      simp only [id_eq] at hz
      rw [hz]
      dsimp only [b_loc]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [ψ]
      simp only [sub_self]
      ring
    rw [hsplit, hleft_lap, hright_lap]
    linarith [hK6_bound]

end BarrierSection

section OffDiagBarrierSection

universe uE₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma param_fderiv_contDiffOn_open
    {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {U : Set E₀} (hU : IsOpen U) {f : E₀ → ℝ → F₀}
    (hf : ContDiffOn ℝ ∞ (fun p : E₀ × ℝ => f p.1 p.2) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞
      (fun p : E₀ × ℝ => fderiv ℝ (fun y : E₀ => f y p.2) p.1) (U ×ˢ Set.univ) := by
  have hfd : ContDiffOn ℝ ∞
      (fun p : E₀ × ℝ => fderiv ℝ (fun q : E₀ × ℝ => f q.1 q.2) p) (U ×ˢ Set.univ) :=
    hf.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)
  let precomp : ((E₀ × ℝ) →L[ℝ] F₀) →L[ℝ] (E₀ →L[ℝ] F₀) :=
    { toLinearMap :=
        { toFun := fun L => L.comp (ContinuousLinearMap.inl ℝ E₀ ℝ)
          map_add' := fun L₁ L₂ => by ext x; simp
          map_smul' := fun c L => by ext x; simp }
      cont := by fun_prop }
  have hcomp := precomp.contDiff.comp_contDiffOn hfd
  refine hcomp.congr fun p hp => ?_
  have hdiff : DifferentiableAt ℝ (fun q : E₀ × ℝ => f q.1 q.2) p :=
    (hf.differentiableOn (by simp)).differentiableAt ((hU.prod isOpen_univ).mem_nhds hp)
  have hinl : HasFDerivAt (fun y : E₀ => (y, p.2)) (ContinuousLinearMap.inl ℝ E₀ ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  exact (hdiff.hasFDerivAt.comp p.1 hinl).fderiv

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma contDiffOn_paramIntervalIntegral_open
    {E₀ : Type uE₀}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {U : Set E₀} (hU : IsOpen U) (a b : ℝ) (f : E₀ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun p : E₀ × ℝ => f p.1 p.2) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (fun z : E₀ => ∫ s in a..b, f z s) U := by
  have hall : ∀ (m : ℕ) (F' : Type uE₀)
      [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
      (H : E₀ → ℝ → F'),
      ContDiffOn ℝ ∞ (fun p : E₀ × ℝ => H p.1 p.2) (U ×ˢ Set.univ) →
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun z : E₀ => ∫ s in a..b, H z s) U := by
    intro m
    induction m with
    | zero =>
      intro F' _ _ _ H hH
      change ContDiffOn ℝ (0 : WithTop ℕ∞) (fun z : E₀ => ∫ s in a..b, H z s) U
      rw [contDiffOn_zero]
      intro z hz
      exact (DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt
        H U hU a b Set.univ isOpen_univ (Set.subset_univ _) z hz
        (hH.of_le (by simp))).continuousAt.continuousWithinAt
    | succ m ih =>
      intro F' _ _ _ H hH
      change ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (fun z : E₀ => ∫ s in a..b, H z s) U
      rw [contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
      refine ⟨fun z hz => (DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt
        H U hU a b Set.univ isOpen_univ (Set.subset_univ _) z hz
        (hH.of_le (by simp))).differentiableAt.differentiableWithinAt,
        fun hmω => (WithTop.natCast_ne_top (α := ℕ∞) m hmω).elim, ?_⟩
      have hpar := param_fderiv_contDiffOn_open hU hH
      have hIH := ih (E₀ →L[ℝ] F')
        (fun y s => fderiv ℝ (fun z : E₀ => H z s) y) hpar
      refine hIH.congr fun z hz => ?_
      have hder := DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt
        H U hU a b Set.univ isOpen_univ (Set.subset_univ _) z hz (hH.of_le (by simp))
      rw [fderivWithin_eq_fderiv (hU.uniqueDiffOn z hz) hder.differentiableAt, hder.fderiv]
  rw [contDiffOn_iff_forall_nat_le]
  intro m _hm
  let upCLM : ℝ →L[ℝ] ULift.{uE₀, 0} ℝ :=
    { toLinearMap :=
        { toFun := ULift.up
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_uliftUp }
  let downCLM : ULift.{uE₀, 0} ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := ULift.down
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_uliftDown }
  let gLift : E₀ → ℝ → ULift.{uE₀, 0} ℝ := fun z s => ⟨f z s⟩
  have hgLift : ContDiffOn ℝ ∞ (fun p : E₀ × ℝ => gLift p.1 p.2) (U ×ˢ Set.univ) :=
    upCLM.contDiff.comp_contDiffOn hf
  have hU_int := hall m (ULift.{uE₀, 0} ℝ) gLift hgLift
  have hcomp := downCLM.contDiff.comp_contDiffOn hU_int
  refine hcomp.congr fun z hz => ?_
  have hint_lift : IntervalIntegrable (gLift z) MeasureTheory.volume a b :=
    (hgLift.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s _ => ⟨hz, Set.mem_univ _⟩)).intervalIntegrable
  change ∫ s in a..b, f z s = downCLM (∫ s in a..b, gLift z s)
  rw [← downCLM.intervalIntegral_comp_comm hint_lift]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma contMDiffOn_curveSpeedSq
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    (g : SmoothRiemannianMetric I M) {U : Set P} (hU : IsOpen U) (Φ : P → ℝ → M)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, ℝ)) I ∞ (fun q : P × ℝ => Φ q.1 q.2) (U ×ˢ Set.univ)) :
    ContMDiffOn (IP.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : P × ℝ => g.inner (Φ q.1 q.2)
        (mfderiv 𝓘(ℝ, ℝ) I (Φ q.1) q.2 (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (Φ q.1) q.2 (1 : ℝ)))
      (U ×ˢ Set.univ) := by
  intro q₀ hq₀
  have hΦ₀ : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) I ∞ (Function.uncurry Φ) q₀ :=
    hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq₀)
  have hv : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : P × ℝ => (⟨Φ q.1 q.2, mfderiv 𝓘(ℝ, ℝ) I (Φ q.1) q.2 (1 : ℝ)⟩ :
        TangentBundle I M)) q₀ :=
    hΦ₀.partial_mfderiv_apply
      (by rw [contMDiffAt_totalSpace]; exact ⟨contMDiffAt_snd, by simpa using contMDiffAt_const⟩)
      le_rfl
  have hg := g.contMDiff.contMDiffAt.comp q₀ hΦ₀
  have hinner : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : P × ℝ => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (Φ q.1 q.2)
        (g.inner (Φ q.1 q.2)
          (mfderiv 𝓘(ℝ, ℝ) I (Φ q.1) q.2 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I (Φ q.1) q.2 (1 : ℝ)))) q₀ :=
    hg.clm_bundle_apply₂ hv hv
  exact ((contMDiffAt_totalSpace.mp hinner).2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by simp)).contMDiffWithinAt

omit [I.Boundaryless] in
private lemma metric_curve_continuousOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {α β d : ℝ} (ht_sub : Set.Icc α β ⊆ D.regular)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContinuousOn
      (fun p : ℝ × ℝ => (S.base.metric p.1).inner (γ p.2)
        (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ)))
      (Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) := by
  have hvLift : Continuous (fun s : ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
        (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) := by
    have h :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift
        (I := I) (M := M) (γ := γ) (n := 1) (by simp) (hγ.of_le (by simp))
    simpa only [tangentMap] using h
  rw [continuousOn_iff_continuous_domRestrict]
  have htime : Continuous (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) => (q : ℝ × ℝ).1) :=
    continuous_fst.comp continuous_subtype_val
  have hparam : Continuous (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) => (q : ℝ × ℝ).2) :=
    continuous_snd.comp continuous_subtype_val
  have hbase : Continuous (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) => γ ((q : ℝ × ℝ).2)) :=
    hγ.continuous.comp hparam
  have hvec : ∀ _i : Fin 2, Continuous
      (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) =>
        TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
          (γ ((q : ℝ × ℝ).2)) (mfderiv 𝓘(ℝ, ℝ) I γ ((q : ℝ × ℝ).2) (1 : ℝ))) :=
    fun _i => hvLift.comp hparam
  have heval := hS.smoothMetric.metricTensor_cont.eval_continuous
    (P := ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d))
    (τ := fun q => (q : ℝ × ℝ).1) (b := fun q => γ ((q : ℝ × ℝ).2))
    htime (fun q => D.regular_subset (ht_sub q.2.1)) hbase
    (v := fun _i q => mfderiv 𝓘(ℝ, ℝ) I γ ((q : ℝ × ℝ).2) (1 : ℝ)) hvec
  refine heval.congr fun q => ?_
  rw [Tensor0SBundle.metricTensorField_apply]
  rfl

private lemma ricci_curve_continuousOn
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {α β d : ℝ} (ht_sub : Set.Icc α β ⊆ D.regular)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContinuousOn
      (fun p : ℝ × ℝ => ricciTensor (I := I) (S.base.metric p.1) (γ p.2)
        (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ p.2 (1 : ℝ)))
      (Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) := by
  let v : ∀ s : ℝ, TangentSpace I (γ s) := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
  have hvLift : Continuous (fun s : ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ s) (v s)) := by
    have h :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift
        (I := I) (M := M) (γ := γ) (n := 1) (by simp) (hγ.of_le (by simp))
    simpa only [v, tangentMap] using h
  have hRic_raw : ContinuousOn
      (fun p : ℝ × ℝ => (S.ricci p.1) (γ p.2) (fun _ : Fin 2 => v p.2))
      (Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have htime : Continuous (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) => (q : ℝ × ℝ).1) :=
      continuous_fst.comp continuous_subtype_val
    have hparam : Continuous (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) => (q : ℝ × ℝ).2) :=
      continuous_snd.comp continuous_subtype_val
    have hbase : Continuous
        (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) => γ ((q : ℝ × ℝ).2)) :=
      hγ.continuous.comp hparam
    have hvec : ∀ _i : Fin 2, Continuous
        (fun q : ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d) =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace I y)
            (γ ((q : ℝ × ℝ).2)) (v ((q : ℝ × ℝ).2))) :=
      fun _i => hvLift.comp hparam
    exact hS.ricciCont.eval_continuous
      (P := ↥(Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d))
      (τ := fun q => (q : ℝ × ℝ).1) (b := fun q => γ ((q : ℝ × ℝ).2))
      htime (fun q => D.regular_subset (ht_sub q.2.1)) hbase
      (v := fun _i q => v ((q : ℝ × ℝ).2)) hvec
  refine hRic_raw.congr fun p _ => ?_
  change ricciTensor (I := I) (S.base.metric p.1) (γ p.2) (v p.2) (v p.2) =
    (S.ricci p.1) (γ p.2) (fun _ : Fin 2 => v p.2)
  have hvec : vec2 (I := I) (v p.2) (v p.2) = fun _ : Fin 2 => v p.2 := by
    ext i; fin_cases i <;> rfl
  have h1 : metricRicciAt (I := I) (S.base.metric p.1) (γ p.2)
      (vec2 (I := I) (v p.2) (v p.2)) =
      (S.ricci p.1) (γ p.2) (fun _ : Fin 2 => v p.2) := by
    simp only [SolutionOn.ricci, SolutionFamily.ricci]
    exact congrArg (metricRicciAt (I := I) (S.base.metric p.1) (γ p.2)) hvec
  exact (metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric p.1)
    (γ p.2) (v p.2) (v p.2)).symm.trans h1

private lemma ricci_curve_continuousOn_const
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) {d : ℝ} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContinuousOn
      (fun s : ℝ => ricciTensor (I := I) (S.base.metric t₀) (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
      (Set.Icc 0 d) := by
  let v : ∀ s : ℝ, TangentSpace I (γ s) := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
  have hvLift : Continuous (fun s : ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ s) (v s)) := by
    have h :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift
        (I := I) (M := M) (γ := γ) (n := 1) (by simp) (hγ.of_le (by simp))
    simpa only [v, tangentMap] using h
  have hRic_raw : ContinuousOn
      (fun s : ℝ => (S.ricci t₀) (γ s) (fun _ : Fin 2 => v s)) (Set.Icc 0 d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hparam : Continuous (fun q : ↥(Set.Icc (0 : ℝ) d) => (q : ℝ)) := continuous_subtype_val
    have hbase : Continuous (fun q : ↥(Set.Icc (0 : ℝ) d) => γ (q : ℝ)) :=
      hγ.continuous.comp hparam
    have hvec : ∀ _i : Fin 2, Continuous
        (fun q : ↥(Set.Icc (0 : ℝ) d) =>
          TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ (q : ℝ)) (v (q : ℝ))) :=
      fun _i => hvLift.comp hparam
    exact hS.ricciCont.eval_continuous (P := ↥(Set.Icc (0 : ℝ) d))
      (τ := fun _ => t₀) (b := fun q => γ (q : ℝ)) continuous_const
      (fun _ => D.regular_subset ht₀) hbase (v := fun _i q => v (q : ℝ)) hvec
  refine hRic_raw.congr fun s _ => ?_
  change ricciTensor (I := I) (S.base.metric t₀) (γ s) (v s) (v s) =
    (S.ricci t₀) (γ s) (fun _ : Fin 2 => v s)
  have hvec : vec2 (I := I) (v s) (v s) = fun _ : Fin 2 => v s := by
    ext i; fin_cases i <;> rfl
  have h1 : metricRicciAt (I := I) (S.base.metric t₀) (γ s) (vec2 (I := I) (v s) (v s)) =
      (S.ricci t₀) (γ s) (fun _ : Fin 2 => v s) := by
    simp only [SolutionOn.ricci, SolutionFamily.ricci]
    exact congrArg (metricRicciAt (I := I) (S.base.metric t₀) (γ s)) hvec
  exact (metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric t₀)
    (γ s) (v s) (v s)).symm.trans h1

private lemma metricDerivAt_ricciTensor
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) (X Y : TangentSpace I x) :
    HasDerivAt (fun s : ℝ => (S.base.metric s).inner x X Y)
      ((-2 : ℝ) * ricciTensor (I := I) (S.base.metric t) x X Y) t := by
  have hm := metricDerivAt (I := I) S hS ⟨t, ht⟩ x X Y
  have hbr := metricRicciAt_apply_eq_ricciTensor (I := I) (S.base.metric t) x X Y
  refine hm.congr_deriv ?_
  dsimp only [SolutionOn.ricciAt, SolutionFamily.ricciAt]
  congr 1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma hasDerivAt_integral_of_continuousOn
    (F F' : ℝ → ℝ → ℝ) {α β t₀ d : ℝ} (ht₀ : t₀ ∈ Set.Ioo α β) (hd : 0 < d)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Set.Icc α β ×ˢ Set.Icc (0 : ℝ) d))
    (hpoint : ∀ s ∈ Set.Ioo α β, ∀ u ∈ Set.Icc (0 : ℝ) d, HasDerivAt (fun r => F r u) (F' s u) s) :
    HasDerivAt (fun t' : ℝ => ∫ s in (0 : ℝ)..d, F t' s) (∫ s in (0 : ℝ)..d, F' t₀ s) t₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_slice : ∀ s ∈ Set.Icc α β, ContinuousOn (F s) (Set.Icc 0 d) := fun s hs =>
    hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨hs, hu⟩)
  have hF'_slice : ContinuousOn (F' t₀) (Set.Icc 0 d) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu => ⟨⟨ht₀.1.le, ht₀.2.le⟩, hu⟩)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := d) (F := F) (F' := F') (x₀ := t₀)
    (bound := fun _ => C) (s := Set.Ioo α β) (Ioo_mem_nhds ht₀.1 ht₀.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun s hs => by
      rw [Set.uIoc_of_le hd.le]
      exact ((hF_slice s ⟨hs.1.le, hs.2.le⟩).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hF_slice t₀ ⟨ht₀.1.le, ht₀.2.le⟩).intervalIntegrable_of_Icc hd.le)
    (by
      rw [Set.uIoc_of_le hd.le]
      exact (hF'_slice.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall fun u hu (s : ℝ) (hs : s ∈ Set.Ioo α β) => by
      rw [Set.uIoc_of_le hd.le] at hu
      exact hC (s, u) ⟨Set.Ioo_subset_Icc_self hs, ⟨hu.1.le, hu.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u hu (s : ℝ) (hs : s ∈ Set.Ioo α β) => by
      rw [Set.uIoc_of_le hd.le] at hu
      exact hpoint s hs u ⟨hu.1.le, hu.2⟩)).2

private lemma offdiag_curve_energy_deriv_time
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) {d : ℝ} (hd : 0 < d)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    HasDerivAt
      (fun t' : ℝ => d * ∫ s in (0 : ℝ)..d, (S.base.metric t').inner (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
      (-2 * d * ∫ s in (0 : ℝ)..d, ricciTensor (I := I) (S.base.metric t₀) (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
      t₀ := by
  obtain ⟨α₀, β₀, ht_Ioo, hwin₀⟩ := D.exists_Icc_regular ht₀
  let ε : ℝ := min ((t₀ - α₀) / 2) ((β₀ - t₀) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr ht_Ioo.1)) (half_pos (sub_pos.mpr ht_Ioo.2))
  let α : ℝ := t₀ - ε
  let β : ℝ := t₀ + ε
  have ht_sub : Set.Icc α β ⊆ D.regular := fun t ht =>
    hwin₀ ⟨by linarith [ht.1, min_le_left ((t₀ - α₀) / 2) ((β₀ - t₀) / 2)],
      by linarith [ht.2, min_le_right ((t₀ - α₀) / 2) ((β₀ - t₀) / 2)]⟩
  have hkey := hasDerivAt_integral_of_continuousOn
    (fun t' s => (S.base.metric t').inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
    (fun t' s => (-2 : ℝ) * ricciTensor (I := I) (S.base.metric t') (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
    (α := α) (β := β) (t₀ := t₀) (d := d)
    ⟨by linarith [hε_pos], by linarith [hε_pos]⟩ hd
    (metric_curve_continuousOn S hS ht_sub hγ (d := d))
    (continuousOn_const.mul (ricci_curve_continuousOn S hS ht_sub hγ))
    (fun s hs u _ => metricDerivAt_ricciTensor S hS (ht_sub ⟨hs.1.le, hs.2.le⟩) (γ u)
      (mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ u (1 : ℝ)))
  have hmul := hkey.const_mul d
  refine hmul.congr_deriv ?_
  have hpull : ∫ s in (0 : ℝ)..d, (-2 : ℝ) * ricciTensor (I := I) (S.base.metric t₀) (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) =
      (-2 : ℝ) * ∫ s in (0 : ℝ)..d,
        ricciTensor (I := I) (S.base.metric t₀) (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) :=
    intervalIntegral.integral_const_mul (-2) _
  rw [hpull]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma exists_perp_expansion
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M) (X : TangentSpace I x)
    (hX : g.inner x X X = 1)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I x)
    (heON : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hePerp : ∀ i, g.inner x (e i) X = 0) (w : TangentSpace I x) :
    w = g.inner x w X • X + ∑ j : Fin (Module.finrank ℝ E - 1), g.inner x w (e j) • e j := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_eq : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hn_pos
  let B' : Fin (n - 1 + 1) → TangentSpace I x := Fin.cases X e
  let B : Fin n → TangentSpace I x := fun i => B' (Fin.cast hn_eq.symm i)
  have hB_ON : ∀ i j : Fin n, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hij : (i = j) ↔ (Fin.cast hn_eq.symm i = Fin.cast hn_eq.symm j) :=
      (Fin.cast_inj hn_eq.symm).symm
    dsimp only [B]
    rw [if_congr hij rfl rfl]
    refine Fin.cases ?_ ?_ (Fin.cast hn_eq.symm i) <;>
      refine Fin.cases ?_ ?_ (Fin.cast hn_eq.symm j)
    · simp [B', hX]
    · intro k
      simp only [B', Fin.cases_zero, Fin.cases_succ, ↓reduceIte, (Fin.succ_ne_zero k).symm]
      rw [g.symm]
      exact hePerp k
    · intro k
      simp only [B', Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
      exact hePerp k
    · intro k l
      simpa [B', Fin.succ_inj] using heON l k
  have hli : LinearIndependent ℝ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : g.inner x (B k) (∑ i : Fin n, c i • B i) = 0 := by
      rw [g.symm, hc]
      simp
    simp only [map_sum, map_smul, smul_eq_mul, hB_ON, mul_ite, mul_one, mul_zero] at h0
    simpa [Finset.sum_ite_eq'] using h0
  have hcard : Module.finrank ℝ (TangentSpace I x) = Fintype.card (Fin n) := by
    change Module.finrank ℝ E = Fintype.card (Fin n)
    simp [n]
  let b : Module.Basis (Fin n) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard.symm
  have hrepr : w = ∑ i : Fin n, b.repr w i • B i := by
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using (b.sum_repr w).symm
  have hcoeff : ∀ k : Fin n, b.repr w k = g.inner x w (B k) := fun k => by
    have h1 := congrArg (fun v => g.inner x (B k) v) hrepr
    simp only [map_sum, map_smul, smul_eq_mul, hB_ON, mul_ite, mul_one, mul_zero] at h1
    have h1' : g.inner x (B k) w = b.repr w k := by
      simpa [Finset.sum_ite_eq'] using h1
    rw [g.symm, h1']
  conv_lhs => rw [hrepr]
  conv_lhs =>
    arg 2
    ext i
    rw [hcoeff i]
  have hsum_eq : (∑ i : Fin n, g.inner x w (B i) • B i) =
      ∑ i : Fin (n - 1 + 1), g.inner x w (B' i) • B' i :=
    Fintype.sum_equiv (finCongr hn_eq.symm) _ _ (fun _ => rfl)
  rw [hsum_eq, Fin.sum_univ_succ]
  simp only [B', Fin.cases_zero, Fin.cases_succ]
  rfl

private lemma longitudinal_indexForm
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {d : ℝ} (_hd : 0 < d)
    (hgeo : IsGeodesic (I := I) g γ)
    (hunit : ∀ s : ℝ, g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = 1)
    (a c : ℝ) :
    indexForm (I := I) g γ 0 d
      (fun s => (a * s + c) • mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))
      (fun s => (a * s + c) • mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = a ^ 2 * d := by
  let V₀ : ∀ s, TangentSpace I (γ s) := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
  let w : ℝ → ℝ := fun s => a * s + c
  have hcov : ∀ s : ℝ, covDerivAlong (I := I) g γ
      (fun t => w t • V₀ t) s = a • V₀ s := fun s => by
    have hγC2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s := hγ.contMDiffAt.of_le (by simp)
    have hVdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ V₀ s) s := by
      unfold chartRepAt
      exact MFDerivAlongCurve.velocity_coord_diff (I := I) γ s hγC2
    have hVcov0 : covDerivAlong (I := I) g γ V₀ s = 0 :=
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
        (I := I) g γ s hγC2 (hgeo s)
    have hw_der : HasDerivAt w a s := by
      convert ((hasDerivAt_id s).const_mul a).add_const c using 1
      · funext t; simp [w]
      · rw [mul_one]
    have hcov_smul := covDerivAlong_smulFun (I := I) g γ w V₀ s hw_der.differentiableAt hVdiff
    rw [hw_der.deriv, hVcov0, smul_zero, add_zero] at hcov_smul
    exact hcov_smul
  rw [indexForm_eq_intervalIntegral]
  have hcongr : ∫ s in (0 : ℝ)..d, indexFormIntegrand (I := I) g γ
      (fun t => w t • V₀ t) (fun t => w t • V₀ t) s = ∫ s in (0 : ℝ)..d, a ^ 2 := by
    refine intervalIntegral.integral_congr fun s _hs => ?_
    dsimp only [indexFormIntegrand]
    rw [hcov s]
    have hskew := riemannOp_metric_skew (I := I) g (γ s) (w s • V₀ s) (V₀ s) (V₀ s) (V₀ s)
    have hsym := g.symm (γ s) (V₀ s)
      (riemannOp (leviCivitaConnection (I := I) g) (γ s) (w s • V₀ s) (V₀ s) (V₀ s))
    rw [hsym] at hskew
    have hriem0 : g.inner (γ s)
        (riemannOp (leviCivitaConnection (I := I) g) (γ s) (w s • V₀ s) (V₀ s) (V₀ s))
        (V₀ s) = 0 := by linarith
    have hriem_w : g.inner (γ s)
        (riemannOp (leviCivitaConnection (I := I) g) (γ s) (w s • V₀ s) (V₀ s) (V₀ s))
        (w s • V₀ s) = 0 := by
      rw [map_smul, smul_eq_mul, hriem0, mul_zero]
    rw [hriem_w, sub_zero]
    have hin : g.inner (γ s) (a • V₀ s) (a • V₀ s) = a ^ 2 := by
      simp [V₀, smul_eq_mul, hunit s, sq]
    exact hin
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

private lemma cos_sin_index_sum
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (_hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {d : ℝ} (hd : 0 < d)
    (hunit : ∀ s : ℝ, g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ)
    (heDiff : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) d,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e j).toFun t) t)
    (hpar : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) d,
      covDerivAlong (I := I) g γ (e j).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) d, ∀ j k,
      g.inner (γ t) ((e j).toFun t) ((e k).toFun t) = if j = k then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) d, ∀ j,
      g.inner (γ t) ((e j).toFun t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0)
    (w₁ w₂ : ℝ → ℝ)
    (hw₁ : w₁ = fun s => Real.cos (Real.pi * s / (2 * d)))
    (hw₂ : w₂ = fun s => Real.sin (Real.pi * s / (2 * d)))
    (hInt₁ : ∀ j : Fin (Module.finrank ℝ E - 1), IntervalIntegrable (fun t =>
      indexFormIntegrand (I := I) g γ
        ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
        ((SectionAlongCurve.smulFun w₁ (e j)).toFun) t) MeasureTheory.volume 0 d)
    (hInt₂ : ∀ j : Fin (Module.finrank ℝ E - 1), IntervalIntegrable (fun t =>
      indexFormIntegrand (I := I) g γ
        ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
        ((SectionAlongCurve.smulFun w₂ (e j)).toFun) t) MeasureTheory.volume 0 d)
    (hRicCont : ContinuousOn (fun s => ricciTensor (I := I) g (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) (Set.Icc 0 d)) :
    (∑ j : Fin (Module.finrank ℝ E - 1),
        (indexForm (I := I) g γ 0 d
          ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
          ((SectionAlongCurve.smulFun w₁ (e j)).toFun) +
        indexForm (I := I) g γ 0 d
          ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
          ((SectionAlongCurve.smulFun w₂ (e j)).toFun))) =
      ((Module.finrank ℝ E : ℝ) - 1) * Real.pi ^ 2 / (4 * d) -
        ∫ s in (0 : ℝ)..d, ricciTensor (I := I) g (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) := by
  let uPrime : ℝ → E := fun t => (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E)
  have huPrime : ∀ t ∈ Set.Icc (0 : ℝ) d,
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : E) = uPrime t := fun _ _ => rfl
  have hU : ∀ t ∈ Set.Icc (0 : ℝ) d, g.inner (γ t) (uPrime t) (uPrime t) = 1 :=
    fun t _ => hunit t
  have hw₁_c1 : ContDiffOn ℝ 1 w₁ (Set.Icc 0 d) := by
    rw [hw₁]
    exact (Real.contDiff_cos.comp
      ((contDiff_const.mul contDiff_id).div_const (2 * d))).contDiffOn
  have hw₂_c1 : ContDiffOn ℝ 1 w₂ (Set.Icc 0 d) := by
    rw [hw₂]
    exact (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).div_const (2 * d))).contDiffOn
  have hs₁ := sum_index_form_weighted_frame_eq_integral (I := I) g hd uPrime huPrime hU
    e heDiff hpar hON hPerp hw₁_c1 hInt₁
  have hs₂ := sum_index_form_weighted_frame_eq_integral (I := I) g hd uPrime huPrime hU
    e heDiff hpar hON hPerp hw₂_c1 hInt₂
  rw [Finset.sum_add_distrib, hs₁, hs₂]
  have hcont_w1 : ContinuousOn (fun s => (Module.finrank ℝ E - 1 : ℝ) * (deriv w₁ s) ^ 2 -
      w₁ s ^ 2 * ricciTensor (I := I) g (γ s) (uPrime s) (uPrime s)) (Set.Icc 0 d) := by
    have hd1 : ∀ s, deriv w₁ s =
        -(Real.pi / (2 * d)) * Real.sin (Real.pi * s / (2 * d)) := fun s => by
      rw [hw₁]
      have hlin : HasDerivAt (fun r => Real.pi * r / (2 * d)) (Real.pi / (2 * d)) s := by
        simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const (2 * d)
      exact (hlin.cos.congr_deriv (by ring)).deriv
    have hc1 : ContinuousOn (fun s =>
        (Module.finrank ℝ E - 1 : ℝ) *
          (-(Real.pi / (2 * d)) * Real.sin (Real.pi * s / (2 * d))) ^ 2 -
        w₁ s ^ 2 * ricciTensor (I := I) g (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
        (Set.Icc 0 d) :=
      (continuousOn_const.mul ((continuousOn_const.mul (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const (2 * d))).continuousOn).pow 2)).sub
        (((hw₁_c1.continuousOn).pow 2).mul hRicCont)
    refine hc1.congr fun s _ => ?_
    dsimp only
    rw [hd1 s]
  have hcont_w2 : ContinuousOn (fun s => (Module.finrank ℝ E - 1 : ℝ) * (deriv w₂ s) ^ 2 -
      w₂ s ^ 2 * ricciTensor (I := I) g (γ s) (uPrime s) (uPrime s)) (Set.Icc 0 d) := by
    have hd2 : ∀ s, deriv w₂ s =
        (Real.pi / (2 * d)) * Real.cos (Real.pi * s / (2 * d)) := fun s => by
      rw [hw₂]
      have hlin : HasDerivAt (fun r => Real.pi * r / (2 * d)) (Real.pi / (2 * d)) s := by
        simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const (2 * d)
      exact (hlin.sin.congr_deriv (by ring)).deriv
    have hc2 : ContinuousOn (fun s =>
        (Module.finrank ℝ E - 1 : ℝ) *
          ((Real.pi / (2 * d)) * Real.cos (Real.pi * s / (2 * d))) ^ 2 -
        w₂ s ^ 2 * ricciTensor (I := I) g (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))
        (Set.Icc 0 d) :=
      (continuousOn_const.mul ((continuousOn_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const (2 * d))).continuousOn).pow 2)).sub
        (((hw₂_c1.continuousOn).pow 2).mul hRicCont)
    refine hc2.congr fun s _ => ?_
    dsimp only
    rw [hd2 s]
  rw [← intervalIntegral.integral_add (hcont_w1.intervalIntegrable_of_Icc hd.le)
    (hcont_w2.intervalIntegrable_of_Icc hd.le)]
  have hintegrand : ∀ s : ℝ,
      ((Module.finrank ℝ E - 1 : ℝ) * (deriv w₁ s) ^ 2 -
          w₁ s ^ 2 * ricciTensor (I := I) g (γ s) (uPrime s) (uPrime s)) +
        ((Module.finrank ℝ E - 1 : ℝ) * (deriv w₂ s) ^ 2 -
          w₂ s ^ 2 * ricciTensor (I := I) g (γ s) (uPrime s) (uPrime s)) =
      ((Module.finrank ℝ E : ℝ) - 1) * (Real.pi / (2 * d)) ^ 2 -
        ricciTensor (I := I) g (γ s) (uPrime s) (uPrime s) := fun s => by
    have hd1 : deriv w₁ s = -(Real.pi / (2 * d)) * Real.sin (Real.pi * s / (2 * d)) := by
      rw [hw₁]
      have hlin : HasDerivAt (fun r => Real.pi * r / (2 * d)) (Real.pi / (2 * d)) s := by
        simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const (2 * d)
      exact (hlin.cos.congr_deriv (by ring)).deriv
    have hd2 : deriv w₂ s = (Real.pi / (2 * d)) * Real.cos (Real.pi * s / (2 * d)) := by
      rw [hw₂]
      have hlin : HasDerivAt (fun r => Real.pi * r / (2 * d)) (Real.pi / (2 * d)) s := by
        simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const (2 * d)
      exact (hlin.sin.congr_deriv (by ring)).deriv
    rw [hd1, hd2, hw₁, hw₂]
    have htrig : Real.sin (Real.pi * s / (2 * d)) ^ 2 + Real.cos (Real.pi * s / (2 * d)) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have htrig' : Real.cos (Real.pi * s / (2 * d)) ^ 2 + Real.sin (Real.pi * s / (2 * d)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    linear_combination ((Module.finrank ℝ E : ℝ) - 1) * (Real.pi / (2 * d)) ^ 2 * htrig -
      ricciTensor (I := I) g (γ s) (uPrime s) (uPrime s) * htrig'
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (hRicCont.intervalIntegrable_of_Icc hd.le), intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  congr 1
  field_simp
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private lemma sectionAlongCurve_finset_sum_contMDiffOn
    {EP HP P ι : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
    {U : Set P} (hU : IsOpen U) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (W : ι → ∀ s : ℝ, TangentSpace I (γ s))
    (hW : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s => (⟨γ s, W j s⟩ : TangentBundle I M)))
    (f : ι → P → ℝ → ℝ)
    (hf : ∀ j, ContMDiffOn (IP.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : P × ℝ => f j q.1 q.2) (U ×ˢ Set.univ))
    (Sfin : Finset ι) :
    ContMDiffOn (IP.prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : P × ℝ =>
        (⟨γ q.2, ∑ j ∈ Sfin, f j q.1 q.2 • W j q.2⟩ : TangentBundle I M))
      (U ×ˢ Set.univ) := by
  classical
  intro q₀ hq₀
  have hbase : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) I ∞ (fun q : P × ℝ => γ q.2) q₀ :=
    hγ.contMDiffAt.comp q₀ contMDiffAt_snd
  refine (contMDiffAt_totalSpace.2 ⟨hbase, ?_⟩).contMDiffWithinAt
  induction Sfin using Finset.induction_on with
  | empty =>
    refine (contMDiffAt_const : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun _ : P × ℝ => (0 : E)) q₀).congr_of_eventuallyEq ?_
    have hmem : γ q₀.2 ∈ (trivializationAt E (TangentSpace I) (γ q₀.2)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' (γ q₀.2)
    filter_upwards [hbase.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ q₀.2)).open_baseSet.mem_nhds hmem)] with q hq
    simp only [Finset.sum_empty]
    let triv := trivializationAt E (TangentSpace I) (γ q₀.2)
    change (triv (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
      (γ q.2) (0 : TangentSpace I (γ q.2)))).2 = (0 : E)
    rw [triv.apply_eq_prod_continuousLinearEquivAt ℝ (γ q.2) hq, map_zero]
  | insert a s ha ih =>
    have hf_at : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : P × ℝ => f a q.1 q.2) q₀ :=
      (hf a).contMDiffAt ((hU.prod isOpen_univ).mem_nhds hq₀)
    have hWa_comp : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) I.tangent ∞
        (fun q : P × ℝ => (⟨γ q.2, W a q.2⟩ : TangentBundle I M)) q₀ :=
      (hW a).contMDiffAt.comp q₀ contMDiffAt_snd
    have hWa := (contMDiffAt_totalSpace
      (f := fun q : P × ℝ => (⟨γ q.2, W a q.2⟩ : TangentBundle I M))).1 hWa_comp
    have hterm : ContMDiffAt (IP.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
        (fun q : P × ℝ => f a q.1 q.2 •
          (trivializationAt E (TangentSpace I) (γ q₀.2)
            (⟨γ q.2, W a q.2⟩ : TangentBundle I M)).2) q₀ :=
      hf_at.smul hWa.2
    refine (hterm.add ih).congr_of_eventuallyEq ?_
    have hm : γ q₀.2 ∈ (trivializationAt E (TangentSpace I) (γ q₀.2)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' (γ q₀.2)
    filter_upwards [hbase.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ q₀.2)).open_baseSet.mem_nhds hm)] with q hq
    let triv := trivializationAt E (TangentSpace I) (γ q₀.2)
    have hsum_eq : (∑ j ∈ insert a s, f j q.1 q.2 • W j q.2) =
        f a q.1 q.2 • W a q.2 + ∑ j ∈ s, f j q.1 q.2 • W j q.2 :=
      Finset.sum_insert ha
    change (triv (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ q.2)
        (∑ j ∈ insert a s, f j q.1 q.2 • W j q.2))).2 =
      f a q.1 q.2 • (triv (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
        (γ q.2) (W a q.2))).2 +
      (triv (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ q.2)
        (∑ j ∈ s, f j q.1 q.2 • W j q.2))).2
    rw [hsum_eq, triv.apply_eq_prod_continuousLinearEquivAt ℝ (γ q.2) hq, map_add, map_smul,
      triv.apply_eq_prod_continuousLinearEquivAt ℝ (γ q.2) hq,
      triv.apply_eq_prod_continuousLinearEquivAt ℝ (γ q.2) hq]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [T2Space M] in
private lemma offdiag_variation_family_aux
    [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    (g₀ : SmoothRiemannianMetric I M)
    [RiemannianBundle (fun z : M => TangentSpace I z)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z)]
    (hEnorm : IsMetricNorm (I := I) g₀)
    (γ : ℝ → M) (d : ℝ) (hd : 0 < d) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hunit : ∀ s, g₀.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) = 1)
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ)
    (he_smooth : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, (e j).toFun t⟩ : TangentBundle I M)))
    (heON : ∀ t ∈ Set.Icc (0 : ℝ) d, ∀ j k,
      g₀.inner (γ t) ((e j).toFun t) ((e k).toFun t) = if j = k then 1 else 0)
    (hePerp : ∀ t ∈ Set.Icc (0 : ℝ) d, ∀ j,
      g₀.inner (γ t) ((e j).toFun t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    ∃ (U_x U_y : Set M) (Φ : M × M → ℝ → M),
      IsOpen U_x ∧ γ 0 ∈ U_x ∧ IsOpen U_y ∧ γ d ∈ U_y ∧
      ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
        (fun q : (M × M) × ℝ => Φ q.1 q.2) ((U_x ×ˢ U_y) ×ˢ Set.univ) ∧
      (∀ x' ∈ U_x, ∀ y' ∈ U_y, Φ (x', y') 0 = x' ∧ Φ (x', y') d = y') ∧
      (∀ s : ℝ, Φ (γ 0, γ d) s = γ s) ∧
      (∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
        Φ (intrinsicGeodesic (I := I) g₀ hEnorm (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) r, γ d) s =
          intrinsicGeodesic (I := I) g₀ hEnorm (γ s)
            (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (r * (1 - s / d))) ∧
      (∀ k : Fin (Module.finrank ℝ E - 1), ∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
        Φ (intrinsicGeodesic (I := I) g₀ hEnorm (γ 0) ((e k).toFun 0) r, γ d) s =
          intrinsicGeodesic (I := I) g₀ hEnorm (γ s)
            ((e k).toFun s) (r * Real.cos (Real.pi * s / (2 * d)))) ∧
      (∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
        Φ (γ 0, intrinsicGeodesic (I := I) g₀ hEnorm (γ d) (mfderiv 𝓘(ℝ, ℝ) I γ d 1) r) s =
          intrinsicGeodesic (I := I) g₀ hEnorm (γ s)
            (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (r * (s / d))) ∧
      (∀ k : Fin (Module.finrank ℝ E - 1), ∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
        Φ (γ 0, intrinsicGeodesic (I := I) g₀ hEnorm (γ d) ((e k).toFun d) r) s =
          intrinsicGeodesic (I := I) g₀ hEnorm (γ s)
            ((e k).toFun s) (r * Real.sin (Real.pi * s / (2 * d)))) := by
  classical
  let x₀ : M := γ 0
  let y₀ : M := γ d
  obtain ⟨Bx, hBx0⟩ := exists_exponentialInverseBranch_zero_mem (I := I) g₀ hEnorm x₀
  obtain ⟨By, hBy0⟩ := exists_exponentialInverseBranch_zero_mem (I := I) g₀ hEnorm y₀
  let X₀ : TangentSpace I x₀ := mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)
  let X₁ : TangentSpace I y₀ := mfderiv 𝓘(ℝ, ℝ) I γ d (1 : ℝ)
  let U₀ : Fin (Module.finrank ℝ E - 1) → TangentSpace I x₀ := fun j => (e j).toFun 0
  let U₁ : Fin (Module.finrank ℝ E - 1) → TangentSpace I y₀ := fun j => (e j).toFun d
  let ex : TangentSpace I x₀ ≃L[ℝ] E := tangentSpaceModelContinuousLinearEquiv (I := I) x₀
  let ey : TangentSpace I y₀ ≃L[ℝ] E := tangentSpaceModelContinuousLinearEquiv (I := I) y₀
  let vx : M → TangentSpace I x₀ := fun x' => ex.symm (Bx.inv x')
  let vy : M → TangentSpace I y₀ := fun y' => ey.symm (By.inv y')
  let a₀ : M → ℝ := fun x' => g₀.inner x₀ (vx x') X₀
  let a : Fin (Module.finrank ℝ E - 1) → M → ℝ := fun j x' => g₀.inner x₀ (vx x') (U₀ j)
  let b₀ : M → ℝ := fun y' => g₀.inner y₀ (vy y') X₁
  let b : Fin (Module.finrank ℝ E - 1) → M → ℝ := fun j y' => g₀.inner y₀ (vy y') (U₁ j)
  let ι := Option (Fin (Module.finrank ℝ E - 1))
  let W_sec : ι → ∀ s : ℝ, TangentSpace I (γ s) := fun o s => match o with
    | none => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
    | some j => (e j).toFun s
  let coeff : ι → M × M → ℝ → ℝ := fun o p s => match o with
    | none => (1 - s / d) * a₀ p.1 + (s / d) * b₀ p.2
    | some j => Real.cos (Real.pi * s / (2 * d)) * a j p.1 +
        Real.sin (Real.pi * s / (2 * d)) * b j p.2
  let V : M × M → ℝ → TangentBundle I M := fun p s =>
    ⟨γ s, ∑ o : ι, coeff o p s • W_sec o s⟩
  let Φ : M × M → ℝ → M := fun p s =>
    expMapIntrinsic (I := I) g₀ hEnorm (V p s).proj (V p s).snd
  have hx₀_dom : x₀ ∈ Bx.dom := by
    have h0 := Bx.hom_eq hBx0
    dsimp only at h0
    rw [map_zero, expMapIntrinsic_zero] at h0
    have hm : Bx.hom.toPartialEquiv 0 ∈ Bx.dom := Bx.hom.map_source hBx0
    rw [← h0] at hm
    exact hm
  have hy₀_dom : y₀ ∈ By.dom := by
    have h0 := By.hom_eq hBy0
    dsimp only at h0
    rw [map_zero, expMapIntrinsic_zero] at h0
    have hm : By.hom.toPartialEquiv 0 ∈ By.dom := By.hom.map_source hBy0
    rw [← h0] at hm
    exact hm
  have hBx_0 : Bx.inv x₀ = 0 := by
    have h0 := Bx.left_inv hBx0
    rw [map_zero, expMapIntrinsic_zero] at h0
    exact h0
  have hBy_0 : By.inv y₀ = 0 := by
    have h0 := By.left_inv hBy0
    rw [map_zero, expMapIntrinsic_zero] at h0
    exact h0
  have hW : ∀ o : ι, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s => (⟨γ s, W_sec o s⟩ : TangentBundle I M)) := fun o => by
    cases o with
    | none =>
      have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
          (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
        intro s₀
        rw [contMDiffAt_totalSpace]
        exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const⟩
      have h2 := (hγ.contMDiff_tangentMap le_rfl).comp h1
      intro s₀
      exact (h2 s₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    | some j => exact he_smooth j
  have ha₀_sm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a₀ Bx.dom := by
    let L : E →L[ℝ] ℝ := (g₀.inner x₀).flip X₀ |>.comp ex.symm.toContinuousLinearMap
    exact L.contDiff.contMDiff.comp_contMDiffOn Bx.inv_contMDiffOn
  have ha_sm : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (a j) Bx.dom := fun j => by
    let L : E →L[ℝ] ℝ := (g₀.inner x₀).flip (U₀ j) |>.comp ex.symm.toContinuousLinearMap
    exact L.contDiff.contMDiff.comp_contMDiffOn Bx.inv_contMDiffOn
  have hb₀_sm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b₀ By.dom := by
    let L : E →L[ℝ] ℝ := (g₀.inner y₀).flip X₁ |>.comp ey.symm.toContinuousLinearMap
    exact L.contDiff.contMDiff.comp_contMDiffOn By.inv_contMDiffOn
  have hb_sm : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (b j) By.dom := fun j => by
    let L : E →L[ℝ] ℝ := (g₀.inner y₀).flip (U₁ j) |>.comp ey.symm.toContinuousLinearMap
    exact L.contDiff.contMDiff.comp_contMDiffOn By.inv_contMDiffOn
  have hcoeff_sm : ∀ o : ι, ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (M × M) × ℝ => coeff o q.1 q.2) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) := fun o => by
    have hp1 : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
        (fun q : (M × M) × ℝ => q.1.1) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
      (contMDiff_fst.comp contMDiff_fst).contMDiffOn
    have hp2 : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
        (fun q : (M × M) × ℝ => q.1.2) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
      (contMDiff_snd.comp contMDiff_fst).contMDiffOn
    have hs : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : (M × M) × ℝ => q.2) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
      contMDiffOn_snd
    cases o with
    | none =>
      have hw1 : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun q : (M × M) × ℝ => 1 - q.2 / d) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
        contMDiffOn_const.sub (hs.div_const d)
      have hw2 : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun q : (M × M) × ℝ => q.2 / d) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
        hs.div_const d
      exact (hw1.mul (ha₀_sm.comp hp1 fun _ hq => hq.1.1)).add
        (hw2.mul (hb₀_sm.comp hp2 fun _ hq => hq.1.2))
    | some j =>
      have harg : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun q : (M × M) × ℝ => Real.pi * q.2 / (2 * d)) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
        (contMDiffOn_const.mul hs).div_const (2 * d)
      have hc : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun q : (M × M) × ℝ => Real.cos (Real.pi * q.2 / (2 * d)))
          ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
        Real.contDiff_cos.contMDiff.comp_contMDiffOn harg
      have hs' : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun q : (M × M) × ℝ => Real.sin (Real.pi * q.2 / (2 * d)))
          ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
        Real.contDiff_sin.contMDiff.comp_contMDiffOn harg
      exact (hc.mul ((ha_sm j).comp hp1 fun _ hq => hq.1.1)).add
        (hs'.mul ((hb_sm j).comp hp2 fun _ hq => hq.1.2))
  have hV_sm : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I.tangent ∞
      (fun q : (M × M) × ℝ => V q.1 q.2) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
    sectionAlongCurve_finset_sum_contMDiffOn (Bx.hom.open_target.prod By.hom.open_target)
      γ hγ W_sec hW coeff hcoeff_sm Finset.univ
  have hΦ_sm : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : (M × M) × ℝ => Φ q.1 q.2) ((Bx.dom ×ˢ By.dom) ×ˢ Set.univ) :=
    (intrinsicExp_smooth (I := I) g₀ hEnorm).comp_contMDiffOn hV_sm
  have hv_sum_zero : ∀ s : ℝ, (V (x₀, y₀) s).snd = 0 := fun s => by
    have ha₀0 : a₀ x₀ = 0 := by simp [a₀, vx, hBx_0]
    have hb₀0 : b₀ y₀ = 0 := by simp [b₀, vy, hBy_0]
    have ha0 : ∀ j, a j x₀ = 0 := fun j => by simp [a, vx, hBx_0]
    have hb0 : ∀ j, b j y₀ = 0 := fun j => by simp [b, vy, hBy_0]
    have hcoeff0 : ∀ o : ι, coeff o (x₀, y₀) s = 0 := fun o => by
      cases o with
      | none => simp [coeff, ha₀0, hb₀0]
      | some j => simp [coeff, ha0 j, hb0 j]
    change ∑ o : ι, coeff o (x₀, y₀) s • W_sec o s = 0
    simp only [hcoeff0, zero_smul, Finset.sum_const_zero]
  have hv_s0 : ∀ x' ∈ Bx.dom, ∀ y' ∈ By.dom, (V (x', y') 0).snd = vx x' := fun x' hx' y' _ => by
    have hX₀ : g₀.inner x₀ X₀ X₀ = 1 := hunit 0
    have hU₀_ON : ∀ j k, g₀.inner x₀ (U₀ j) (U₀ k) = if j = k then 1 else 0 :=
      fun j k => heON 0 ⟨le_rfl, hd.le⟩ j k
    have hU₀_perp : ∀ j, g₀.inner x₀ (U₀ j) X₀ = 0 :=
      fun j => hePerp 0 ⟨le_rfl, hd.le⟩ j
    have hexp := exists_perp_expansion g₀ x₀ X₀ hX₀ U₀ hU₀_ON hU₀_perp (vx x')
    change ∑ o : Option (Fin (Module.finrank ℝ E - 1)), coeff o (x', y') 0 • W_sec o 0 = vx x'
    rw [Fintype.sum_option]
    have hc_n : coeff none (x', y') 0 = a₀ x' := by simp [coeff]
    have hc_s : ∀ j, coeff (some j) (x', y') 0 = a j x' := fun j => by simp [coeff]
    simp_rw [hc_n, hc_s]
    exact hexp.symm
  have hv_sd : ∀ x' ∈ Bx.dom, ∀ y' ∈ By.dom, (V (x', y') d).snd = vy y' := fun x' _ y' hy' => by
    have hX₁ : g₀.inner y₀ X₁ X₁ = 1 := hunit d
    have hU₁_ON : ∀ j k, g₀.inner y₀ (U₁ j) (U₁ k) = if j = k then 1 else 0 :=
      fun j k => heON d ⟨hd.le, le_rfl⟩ j k
    have hU₁_perp : ∀ j, g₀.inner y₀ (U₁ j) X₁ = 0 :=
      fun j => hePerp d ⟨hd.le, le_rfl⟩ j
    have hexp := exists_perp_expansion g₀ y₀ X₁ hX₁ U₁ hU₁_ON hU₁_perp (vy y')
    change ∑ o : Option (Fin (Module.finrank ℝ E - 1)), coeff o (x', y') d • W_sec o d = vy y'
    rw [Fintype.sum_option]
    have hpi : Real.pi * d / (2 * d) = Real.pi / 2 := by field_simp
    have hc_n : coeff none (x', y') d = b₀ y' := by simp [coeff, div_self hd.ne']
    have hc_s : ∀ j, coeff (some j) (x', y') d = b j y' := fun j => by
      simp [coeff, hpi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp_rw [hc_n, hc_s]
    exact hexp.symm
  have hgeod_smul : ∀ (p : M) (v : TangentSpace I p) (r : ℝ),
      expMapIntrinsic (I := I) g₀ hEnorm p (r • v) =
        intrinsicGeodesic (I := I) g₀ hEnorm p v r := fun p v r => by
    rw [expMapIntrinsic_def, ← intrinsicGeodesic_smul (I := I) g₀ hEnorm p v r]
  have hcurve_ball : ∀ (p : M) (B : ExponentialInverseBranch (I := I) g₀ hEnorm p),
      (0 : E) ∈ B.hom.source → ∀ v : TangentSpace I p, ∃ ε > 0,
      ∀ r ∈ Metric.ball (0 : ℝ) ε,
        B.inv (intrinsicGeodesic (I := I) g₀ hEnorm p v r) =
          r • tangentSpaceModelContinuousLinearEquiv (I := I) p v := by
    intro p B hB0 v
    let vE := tangentSpaceModelContinuousLinearEquiv (I := I) p v
    have hcont : ContinuousAt (fun r : ℝ => r • vE) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hmem : (fun r : ℝ => r • vE) ⁻¹' B.hom.source ∈ 𝓝 (0 : ℝ) :=
      hcont.preimage_mem_nhds (B.hom.open_source.mem_nhds (by simpa using hB0))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨ε, hε, fun r hr => ?_⟩
    rw [← hgeod_smul p v r]
    have hinv := B.left_inv (hball hr)
    have hsym : (tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (r • vE) = r • v := by
      rw [ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rwa [hsym] at hinv
  refine ⟨Bx.dom, By.dom, Φ, Bx.hom.open_target, hx₀_dom, By.hom.open_target, hy₀_dom,
    hΦ_sm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x' hx' y' hy'
    refine ⟨?_, ?_⟩
    · dsimp only [Φ]
      change expMapIntrinsic (I := I) g₀ hEnorm (γ 0) (V (x', y') 0).snd = x'
      rw [hv_s0 x' hx' y' hy']
      exact Bx.right_inv hx'
    · dsimp only [Φ]
      change expMapIntrinsic (I := I) g₀ hEnorm (γ d) (V (x', y') d).snd = y'
      rw [hv_sd x' hx' y' hy']
      exact By.right_inv hy'
  · intro s
    dsimp only [Φ]
    change expMapIntrinsic (I := I) g₀ hEnorm (γ s) (V (x₀, y₀) s).snd = γ s
    rw [hv_sum_zero s, expMapIntrinsic_zero]
  · obtain ⟨ε, hε, hball⟩ := hcurve_ball x₀ Bx hBx0 X₀
    refine ⟨ε, hε, fun r hr s => ?_⟩
    have hvx : vx (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r) = r • X₀ := by
      dsimp only [vx]
      rw [hball r hr, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.symm_apply_apply]
    have hcoeff_none : coeff none (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r, y₀) s =
        r * (1 - s / d) := by
      have ha₀v : a₀ (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r) = r := by
        dsimp only [a₀]
        rw [hvx]
        simp [x₀, X₀, map_smul, hunit 0]
      have hb₀v : b₀ y₀ = 0 := by simp [b₀, vy, hBy_0]
      rw [show coeff none (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r, y₀) s =
        (1 - s / d) * a₀ _ + (s / d) * b₀ y₀ from rfl, ha₀v, hb₀v]
      ring
    have hcoeff_some : ∀ j, coeff (some j) (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r, y₀) s =
        0 := fun j => by
      have hajv : a j (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r) = 0 := by
        have hp : g₀.inner x₀ X₀ (U₀ j) = 0 :=
          (g₀.symm (γ 0) ((e j).toFun 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)).symm.trans
            (hePerp 0 ⟨le_rfl, hd.le⟩ j)
        dsimp only [a]
        rw [hvx]
        simp [map_smul, hp]
      have hbjv : b j y₀ = 0 := by simp [b, vy, hBy_0]
      simp [coeff, hajv, hbjv]
    dsimp only [Φ]
    change expMapIntrinsic (I := I) g₀ hEnorm (γ s)
      (∑ o : Option (Fin (Module.finrank ℝ E - 1)),
        coeff o (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r, y₀) s • W_sec o s) = _
    rw [Fintype.sum_option, hcoeff_none]
    simp_rw [hcoeff_some, zero_smul, Finset.sum_const_zero, add_zero]
    exact hgeod_smul (γ s) (W_sec none s) (r * (1 - s / d))
  · intro k
    obtain ⟨ε, hε, hball⟩ := hcurve_ball x₀ Bx hBx0 (U₀ k)
    refine ⟨ε, hε, fun r hr s => ?_⟩
    have hvx : vx (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ k) r) = r • U₀ k := by
      dsimp only [vx]
      rw [hball r hr, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.symm_apply_apply]
    have hcoeff_none : coeff none (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ k) r, y₀) s = 0 := by
      have ha₀v : a₀ (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ k) r) = 0 := by
        dsimp only [a₀]
        rw [hvx]
        have h1 : g₀.inner x₀ (r • U₀ k) X₀ = r * g₀.inner x₀ (U₀ k) X₀ := by
          rw [map_smul]; simp [smul_eq_mul]
        have h2 : g₀.inner x₀ (U₀ k) X₀ = 0 := hePerp 0 ⟨le_rfl, hd.le⟩ k
        rw [h1, h2, mul_zero]
      have hb₀v : b₀ y₀ = 0 := by simp [b₀, vy, hBy_0]
      simp [coeff, ha₀v, hb₀v]
    have hcoeff_some : ∀ j,
        coeff (some j) (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ k) r, y₀) s =
          if j = k then r * Real.cos (Real.pi * s / (2 * d)) else 0 := fun j => by
      have hajv : a j (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ k) r) =
          if j = k then r else 0 := by
        have hon := heON 0 ⟨le_rfl, hd.le⟩ k j
        dsimp only [a]
        rw [hvx]
        simp only [map_smul]
        change r * g₀.inner x₀ (U₀ k) (U₀ j) = _
        rw [hon]
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      have hbjv : b j y₀ = 0 := by simp [b, vy, hBy_0]
      by_cases hj : j = k
      · subst j; simp [coeff, hajv, hbjv, mul_comm]
      · simp [coeff, hajv, hbjv, hj]
    dsimp only [Φ]
    change expMapIntrinsic (I := I) g₀ hEnorm (γ s)
      (∑ o : Option (Fin (Module.finrank ℝ E - 1)),
        coeff o (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ k) r, y₀) s • W_sec o s) = _
    rw [Fintype.sum_option, hcoeff_none, zero_smul, zero_add]
    simp_rw [hcoeff_some]
    have hsum_k : (∑ j : Fin (Module.finrank ℝ E - 1),
        (if j = k then r * Real.cos (Real.pi * s / (2 * d)) else 0) • W_sec (some j) s) =
        (r * Real.cos (Real.pi * s / (2 * d))) • W_sec (some k) s := by
      simp [ite_smul]
    rw [hsum_k]
    exact hgeod_smul (γ s) (W_sec (some k) s) (r * Real.cos (Real.pi * s / (2 * d)))
  · obtain ⟨ε, hε, hball⟩ := hcurve_ball y₀ By hBy0 X₁
    refine ⟨ε, hε, fun r hr s => ?_⟩
    have hvy : vy (intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) = r • X₁ := by
      dsimp only [vy]
      rw [hball r hr, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.symm_apply_apply]
    have hcoeff_none : coeff none (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) s =
        r * (s / d) := by
      have ha₀v : a₀ x₀ = 0 := by simp [a₀, vx, hBx_0]
      have hb₀v : b₀ (intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) = r := by
        dsimp only [b₀]
        rw [hvy]
        simp [y₀, X₁, map_smul, hunit d]
      rw [show coeff none (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) s =
        (1 - s / d) * a₀ x₀ + (s / d) * b₀ _ from rfl, ha₀v, hb₀v]
      ring
    have hcoeff_some : ∀ j, coeff (some j) (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) s =
        0 := fun j => by
      have hajv : a j x₀ = 0 := by simp [a, vx, hBx_0]
      have hbjv : b j (intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) = 0 := by
        have hp : g₀.inner y₀ X₁ (U₁ j) = 0 :=
          (g₀.symm (γ d) ((e j).toFun d) (mfderiv 𝓘(ℝ, ℝ) I γ d 1)).symm.trans
            (hePerp d ⟨hd.le, le_rfl⟩ j)
        dsimp only [b]
        rw [hvy]
        simp [map_smul, hp]
      simp [coeff, hajv, hbjv]
    dsimp only [Φ]
    change expMapIntrinsic (I := I) g₀ hEnorm (γ s)
      (∑ o : Option (Fin (Module.finrank ℝ E - 1)),
        coeff o (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) s • W_sec o s) = _
    rw [Fintype.sum_option, hcoeff_none]
    simp_rw [hcoeff_some, zero_smul, Finset.sum_const_zero, add_zero]
    exact hgeod_smul (γ s) (W_sec none s) (r * (s / d))
  · intro k
    obtain ⟨ε, hε, hball⟩ := hcurve_ball y₀ By hBy0 (U₁ k)
    refine ⟨ε, hε, fun r hr s => ?_⟩
    have hvy : vy (intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ k) r) = r • U₁ k := by
      dsimp only [vy]
      rw [hball r hr, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.symm_apply_apply]
    have hcoeff_none : coeff none (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ k) r) s = 0 := by
      have ha₀v : a₀ x₀ = 0 := by simp [a₀, vx, hBx_0]
      have hb₀v : b₀ (intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ k) r) = 0 := by
        dsimp only [b₀]
        rw [hvy]
        have h1 : g₀.inner y₀ (r • U₁ k) X₁ = r * g₀.inner y₀ (U₁ k) X₁ := by
          rw [map_smul]; simp [smul_eq_mul]
        have h2 : g₀.inner y₀ (U₁ k) X₁ = 0 := hePerp d ⟨hd.le, le_rfl⟩ k
        rw [h1, h2, mul_zero]
      simp [coeff, ha₀v, hb₀v]
    have hcoeff_some : ∀ j,
        coeff (some j) (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ k) r) s =
          if j = k then r * Real.sin (Real.pi * s / (2 * d)) else 0 := fun j => by
      have hajv : a j x₀ = 0 := by simp [a, vx, hBx_0]
      have hbjv : b j (intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ k) r) =
          if j = k then r else 0 := by
        have hon := heON d ⟨hd.le, le_rfl⟩ k j
        dsimp only [b]
        rw [hvy]
        simp only [map_smul]
        change r * g₀.inner y₀ (U₁ k) (U₁ j) = _
        rw [hon]
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      by_cases hj : j = k
      · subst j; simp [coeff, hajv, hbjv, mul_comm]
      · simp [coeff, hajv, hbjv, hj]
    dsimp only [Φ]
    change expMapIntrinsic (I := I) g₀ hEnorm (γ s)
      (∑ o : Option (Fin (Module.finrank ℝ E - 1)),
        coeff o (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ k) r) s • W_sec o s) = _
    rw [Fintype.sum_option, hcoeff_none, zero_smul, zero_add]
    simp_rw [hcoeff_some]
    have hsum_k : (∑ j : Fin (Module.finrank ℝ E - 1),
        (if j = k then r * Real.sin (Real.pi * s / (2 * d)) else 0) • W_sec (some j) s) =
        (r * Real.sin (Real.pi * s / (2 * d))) • W_sec (some k) s := by
      simp [ite_smul]
    rw [hsum_k]
    exact hgeod_smul (γ s) (W_sec (some k) s) (r * Real.sin (Real.pi * s / (2 * d)))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private lemma hessFun_intrinsic_var_eq
    [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    (g₀ : SmoothRiemannianMetric I M)
    [RiemannianBundle (fun z : M => TangentSpace I z)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z)]
    (hEnorm : IsMetricNorm (I := I) g₀)
    (γ : ℝ → M) (d : ℝ) (hd : 0 < d) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγ_geo : IsGeodesic (I := I) g₀ γ)
    (p : M) (v : TangentSpace I p)
    (W : ∀ s : ℝ, TangentSpace I (γ s))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun s => (⟨γ s, W s⟩ : TangentBundle I M)))
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (Φ_slice : ℝ → ℝ → M)
    (hΦ_var : ∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
      Φ_slice r s = intrinsicGeodesic (I := I) g₀ hEnorm (γ s) (W s) (r * w s))
    (c_var c_fix : ℝ) (hc_ends : (c_var = 0 ∧ c_fix = d) ∨ (c_var = d ∧ c_fix = 0))
    (hw_var : w c_var = 1) (hw_fix : w c_fix = 0)
    (hγ_var : γ c_var = p) (hW_var : HEq (W c_var) v)
    (b_sl : M → ℝ) (hb_sl : ContMDiff I 𝓘(ℝ, ℝ) ∞ b_sl)
    (hb_eq : ∀ᶠ r in 𝓝 (0 : ℝ),
      b_sl (intrinsicGeodesic (I := I) g₀ hEnorm p v r) =
        d * curveEnergy (I := I) g₀ (Φ_slice r) 0 d) :
    hessFun (I := I) g₀ b_sl p v v =
      2 * d * indexForm (I := I) g₀ γ 0 d
        (fun s => w s • W s)
        (fun s => w s • W s) := by
  classical
  let σ : ℝ → M := intrinsicGeodesic (I := I) g₀ hEnorm p v
  have hσ0 : σ 0 = p := intrinsicGeodesic_zero g₀ hEnorm p v
  have hσ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := intrinsicGeodesic_contMDiff g₀ hEnorm p v
  have hσ_geo : IsGeodesic (I := I) g₀ σ := intrinsicGeodesic_isGeodesic g₀ hEnorm p v
  have hσv : HEq (mfderiv 𝓘(ℝ, ℝ) I σ 0 (1 : ℝ)) v :=
    heq_mfderiv_zero_of_eq hσ0 (intrinsicGeodesic_mfderiv_zero (I := I) g₀ hEnorm p v)
  have h2 := deriv2_comp_geo (I := I) g₀ hb_sl hσ_sm hσ_geo 0
  have hcongr := hessFun_congr_point (I := I) g₀ (f := b_sl) hσ0 hσv
  let f : ℝ → ℝ → M := fun r s =>
    expMapIntrinsic (I := I) g₀ hEnorm (γ s) ((r * w s) • W s)
  have hf_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun q : ℝ × ℝ => f q.1 q.2) := by
    have hsec : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I.tangent ∞
        (fun q : ℝ × ℝ => (⟨γ q.2, (q.1 * w q.2) • W q.2⟩ : TangentBundle I M)) := by
      have hs := sectionAlongCurve_finset_sum_contMDiffOn (P := ℝ) (IP := 𝓘(ℝ, ℝ))
        isOpen_univ γ hγ (fun _ : Unit => W) (fun _ => hW)
        (fun _ r s => r * w s)
        (fun _ => (contMDiff_fst.mul (hw.contMDiff.comp contMDiff_snd)).contMDiffOn)
        (Finset.univ : Finset Unit)
      rw [Set.univ_prod_univ, contMDiffOn_univ] at hs
      simpa only [Finset.univ_unique, Finset.sum_singleton] using hs
    have hcomp := (intrinsicExp_smooth (I := I) g₀ hEnorm).comp hsec
    refine hcomp.congr fun q => rfl
  have hf_smooth_var : IsSmoothVariation (I := I) f := hf_sm.of_le (by simp)
  have hf_eq_geo : ∀ r s : ℝ,
      f r s = intrinsicGeodesic (I := I) g₀ hEnorm (γ s) (W s) (r * w s) := fun r s => by
    dsimp only [f]
    rw [expMapIntrinsic_def, intrinsicGeodesic_smul]
  have hf0 : ∀ s : ℝ, f 0 s = γ s := fun s => by
    rw [hf_eq_geo 0 s, zero_mul, intrinsicGeodesic_zero]
  obtain ⟨ε, hε, hΦ_ball⟩ := hΦ_var
  have hcurve_eq : ∀ᶠ r in 𝓝 (0 : ℝ),
      d * curveEnergy (I := I) g₀ (Φ_slice r) 0 d = d * curveEnergy (I := I) g₀ (f r) 0 d := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr
    congr 1
    unfold curveEnergy
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hEqAll : Φ_slice r = f r := by
      funext u
      rw [hΦ_ball r hr u, hf_eq_geo r u]
    rw [hEqAll]
  have hb_f : (b_sl ∘ σ) =ᶠ[𝓝 (0 : ℝ)] fun r => d * curveEnergy (I := I) g₀ (f r) 0 d :=
    Filter.EventuallyEq.trans hb_eq hcurve_eq
  have hsecond : HasDerivAt
      (fun r => deriv (fun u => curveEnergy (I := I) g₀ (f u) 0 d) r)
      (2 * (indexForm (I := I) g₀ (fun u => f 0 u) 0 d
          (centralVariationField (I := I) f) (centralVariationField (I := I) f) +
        secondVariationBoundary (I := I) g₀ f d -
        secondVariationBoundary (I := I) g₀ f 0)) 0 :=
    secondVariation_curveEnergy_eq_indexForm_add_boundary (I := I) g₀ f d hf_smooth_var hd
      (by
        refine fun s _ => ?_
        have heq : (fun u => f 0 u) = γ := funext hf0
        rw [heq]
        exact hγ_geo s)
  have hvar_eq : ∀ r : ℝ, f r c_var = σ r := fun r => by
    rw [hf_eq_geo r c_var, hw_var, mul_one]
    dsimp only [σ]
    cases hγ_var
    cases eq_of_heq hW_var
    rfl
  have hfix_eq : ∀ r : ℝ, f r c_fix = γ c_fix := fun r => by
    rw [hf_eq_geo r c_fix, hw_fix, mul_zero, intrinsicGeodesic_zero]
  have hacc_var : centralVariationAcceleration (I := I) g₀ f c_var = 0 := by
    refine centralVariationAcceleration_eq_zero_of_geodesic_germ (I := I) g₀ f c_var
      ((hf_sm.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt.of_le (by simp))
      (hσ_geo 0) (Filter.Eventually.of_forall hvar_eq)
  have hacc_fix : centralVariationAcceleration (I := I) g₀ f c_fix = 0 := by
    refine centralVariationAcceleration_eq_zero_of_eventually_constant (I := I) g₀ f c_fix
      (γ c_fix) (Filter.Eventually.of_forall hfix_eq)
  have hbd0 : secondVariationBoundary (I := I) g₀ f 0 = 0 := by
    dsimp only [secondVariationBoundary]
    rcases hc_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hacc_var]; simp
    · rw [hacc_fix]; simp
  have hbdd : secondVariationBoundary (I := I) g₀ f d = 0 := by
    dsimp only [secondVariationBoundary]
    rcases hc_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hacc_fix]; simp
    · rw [hacc_var]; simp
  rw [hbd0, hbdd, add_zero, sub_zero] at hsecond
  have hderiv_mul : ∀ᶠ r in 𝓝 (0 : ℝ),
      deriv (fun u => d * curveEnergy (I := I) g₀ (f u) 0 d) r =
        d * deriv (fun u => curveEnergy (I := I) g₀ (f u) 0 d) r := by
    filter_upwards with r
    exact deriv_const_mul d (curveEnergy_hasDerivAt g₀ f hf_smooth_var 0 d r).differentiableAt
  have hd2_val : deriv^[2] (b_sl ∘ σ) 0 =
      2 * d * indexForm (I := I) g₀ (fun u => f 0 u) 0 d
        (centralVariationField (I := I) f) (centralVariationField (I := I) f) := by
    change deriv (deriv (b_sl ∘ σ)) 0 = _
    rw [Filter.EventuallyEq.deriv_eq hb_f.deriv, Filter.EventuallyEq.deriv_eq hderiv_mul]
    rw [(hsecond.const_mul d).deriv]
    ring
  have hfield : ∀ s : ℝ, HEq (centralVariationField (I := I) f s) (w s • W s) := fun s => by
    let η : ℝ → M := intrinsicGeodesic (I := I) g₀ hEnorm (γ s) (W s)
    have hη_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ η := intrinsicGeodesic_contMDiff g₀ hEnorm (γ s) (W s)
    have hη_md : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 := hη_sm.contMDiffAt.mdifferentiableAt (by simp)
    have hη_mf : HEq (mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ)) (W s) :=
      heq_mfderiv_zero_of_eq (intrinsicGeodesic_zero g₀ hEnorm (γ s) (W s))
        (intrinsicGeodesic_mfderiv_zero (I := I) g₀ hEnorm (γ s) (W s))
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => r * w s) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (1 * w s)) :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (w s)).hasFDerivAt.hasMFDerivAt
    have hη_at : HasMFDerivAt 𝓘(ℝ, ℝ) I η ((0 : ℝ) * w s) (mfderiv 𝓘(ℝ, ℝ) I η 0) := by
      rw [zero_mul]
      exact hη_md.hasMFDerivAt
    have hcomp := hη_at.comp 0 hlin
    have hcomp_eq : (η ∘ fun r => r * w s) = fun r => f r s := by
      funext r
      exact (hf_eq_geo r s).symm
    rw [hcomp_eq] at hcomp
    have hmf_f : mfderiv 𝓘(ℝ, ℝ) I (fun r => f r s) 0 (1 : ℝ) =
        w s • mfderiv 𝓘(ℝ, ℝ) I η 0 (1 : ℝ) := by
      have harg : (ContinuousLinearMap.toSpanSingleton ℝ (1 * w s)) (1 : ℝ) = w s • (1 : ℝ) := by
        simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [hcomp.mfderiv]
      change (mfderiv 𝓘(ℝ, ℝ) I η 0)
        ((ContinuousLinearMap.toSpanSingleton ℝ (1 * w s)) (1 : ℝ)) = _
      rw [harg]
      exact map_smul (mfderiv 𝓘(ℝ, ℝ) I η 0) (w s) _
    dsimp only [centralVariationField]
    rw [hmf_f]
    have hsm : ∀ {x y : M} (hxy : x = y) (c : ℝ) {u : TangentSpace I x} {v : TangentSpace I y},
        HEq u v → HEq (c • u) (c • v) := by
      intro x y hxy c u v huv
      cases hxy
      rw [eq_of_heq huv]
    exact hsm (intrinsicGeodesic_zero g₀ hEnorm (γ s) (W s)) (w s) hη_mf
  have hfun : (fun u => f 0 u) = γ := funext hf0
  rw [hfun] at hd2_val
  have hidx_f : ∀ (g₁ g₂ : ℝ → M) (hg : g₁ = g₂)
      (V₁ : ∀ s : ℝ, TangentSpace I (g₁ s)) (V₂ : ∀ s : ℝ, TangentSpace I (g₂ s))
      (hV : ∀ s : ℝ, HEq (V₁ s) (V₂ s)),
      indexForm (I := I) g₀ g₁ 0 d V₁ V₁ = indexForm (I := I) g₀ g₂ 0 d V₂ V₂ := by
    intro g₁ g₂ hg V₁ V₂ hV
    subst hg
    congr 1 <;> funext s <;> exact eq_of_heq (hV s)
  have hindex_eq := hidx_f (fun u => f 0 u) γ hfun
    (centralVariationField (I := I) f) (fun s => w s • W s) hfield
  rw [hfun] at hindex_eq
  exact hcongr.symm.trans (h2.symm.trans (hd2_val.trans (congrArg (HMul.hMul (2 * d)) hindex_eq)))

private lemma intervalIntegrable_indexFormIntegrand_parallel_smul
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {d : ℝ} (hd : 0 < d)
    (e : SectionAlongCurve I M γ)
    (he_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨γ t, e.toFun t⟩ : TangentBundle I M)))
    (heDiff : ∀ t ∈ Set.Icc (0 : ℝ) d,
      DifferentiableAt ℝ (chartRepAt (I := I) γ e.toFun t) t)
    (hpar : ∀ t ∈ Set.Icc (0 : ℝ) d, covDerivAlong (I := I) g γ e.toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) d, g.inner (γ t) (e.toFun t) (e.toFun t) = 1)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    IntervalIntegrable (fun s =>
      indexFormIntegrand (I := I) g γ
        ((SectionAlongCurve.smulFun w e).toFun)
        ((SectionAlongCurve.smulFun w e).toFun) s) MeasureTheory.volume 0 d := by
  let v : ∀ s : ℝ, TangentSpace I (γ s) := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
  let e_sec : ∀ s : ℝ, TangentSpace I (γ s) := fun s => e.toFun s
  have hv_cont : ContinuousOn (fun s : ℝ =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (v s) : TangentBundle I M))
      (Set.Icc 0 d) := by
    have h :=
      DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift
        (I := I) (M := M) (γ := γ) (n := 1) (by simp) (hγ.of_le (by simp))
    exact (by simpa only [v, tangentMap] using h : Continuous _).continuousOn
  have hw_tot : ContinuousOn (fun s : ℝ =>
      (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ s) (w s • e_sec s) :
        TangentBundle I M)) (Set.Icc 0 d) := by
    have hs := sectionAlongCurve_finset_sum_contMDiffOn (P := ℝ) (IP := 𝓘(ℝ, ℝ))
      isOpen_univ γ hγ (fun _ : Unit => e_sec) (fun _ => he_sm) (fun _ _ t => w t)
      (fun _ => (hw.contMDiff.comp contMDiff_snd).contMDiffOn) (Finset.univ : Finset Unit)
    have hs' : ContinuousOn (fun s : ℝ =>
        (⟨γ s, ∑ _ : Unit, w s • e_sec s⟩ : TangentBundle I M)) (Set.Icc 0 d) :=
      hs.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨Set.mem_univ (0 : ℝ), Set.mem_univ _⟩)
    refine hs'.congr fun s _ => ?_
    dsimp only
    rw [Finset.univ_unique, Finset.sum_singleton]
  have hRsec := Variation.riemannOp_along_curve_continuousOn (I := I) g hγ.continuous.continuousOn
    hw_tot hv_cont hv_cont
  have hRcurv := Variation.continuousOn_g_inner_along_curve (I := I) g hRsec hw_tot
  have hderiv : ContinuousOn (fun s : ℝ => (deriv w s) ^ 2) (Set.Icc 0 d) :=
    ((hw.continuous_deriv (by simp)).pow 2).continuousOn
  have hcont : ContinuousOn (fun s => indexFormIntegrand (I := I) g γ
      ((SectionAlongCurve.smulFun w e).toFun) ((SectionAlongCurve.smulFun w e).toFun) s)
      (Set.Icc 0 d) := by
    refine (hderiv.sub hRcurv).congr fun s hs => ?_
    dsimp only [Pi.sub_apply, indexFormIntegrand]
    congr 1
    have hcov := covDerivAlong_smulFun (I := I) g γ w e_sec
      s (hw.differentiable (by simp) s) (heDiff s hs)
    rw [hpar s hs, smul_zero, add_zero] at hcov
    have hsm : ∀ u : TangentSpace I (γ s), g.inner (γ s) u u = 1 →
        g.inner (γ s) (deriv w s • u) (deriv w s • u) = (deriv w s) ^ 2 := fun u hu => by
      rw [map_smul, smul_eq_mul, g.symm, map_smul, smul_eq_mul, hu]
      ring
    have h1 : g.inner (γ s)
        (covDerivAlong (I := I) g γ (fun t => w t • e_sec t) s)
        (covDerivAlong (I := I) g γ (fun t => w t • e_sec t) s) =
        (deriv w s) ^ 2 := by
      rw [hcov]
      exact hsm (e_sec s) (hON s hs)
    have hsmul : ((SectionAlongCurve.smulFun w e).toFun : ∀ t, TangentSpace I (γ t)) =
        fun t => w t • e_sec t := rfl
    rw [hsmul]
    exact h1
  exact hcont.intervalIntegrable_of_Icc hd.le

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private lemma exists_distSq_upper_barrier_offdiag
    [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) {x₀ y₀ : M} (hne : x₀ ≠ y₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℝ → M × M → ℝ) (dt : ℝ),
      ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (b t₀) ∧
      (∀ᶠ q : ℝ × (M × M) in 𝓝 (t₀, (x₀, y₀)),
        (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2 ≤ b q.1 q.2) ∧
      b t₀ (x₀, y₀) = (riemannianEDistOf (I := I) (S.base.metric t₀) x₀ y₀).toReal ^ 2 ∧
      HasDerivAt (fun t => b t (x₀, y₀)) dt t₀ ∧
      laplacianAt (I := I.prod I) (flowG (S.prod S)) t₀ (b t₀) (x₀, y₀) - dt <
        bamlerHn (Module.finrank ℝ E) + δ / 2 := by
  classical
  let g₀ : SmoothRiemannianMetric I M := S.base.metric t₀
  let : EMetricSpace M := inducedEMetricSpace (I := I) g₀
  let : Bundle.RiemannianBundle (fun z : M => TangentSpace I z) :=
    ⟨g₀.toRiemannianMetric⟩
  let data := inducedMetricSpace_riemannian (I := I) (M := M) g₀
  let : PseudoEMetricSpace M := inferInstance
  let : IsRiemannianManifold I M := data.1
  let hEnorm : IsMetricNorm (I := I) g₀ := data.2.1
  let : IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z) := data.2.2
  let : CompleteSpace M :=
    @completeSpace_of_isComplete_univ M inferInstance
      (@IsCompact.isComplete M inferInstance Set.univ isCompact_univ)
  obtain ⟨γ, d, hd, hγ0, hγd, hγ_sm, hγ_geo, hγ_unit, _hγ_min, hγ_dist⟩ :=
    exists_smooth_unit_speed_minimizing_geodesic_between_points_of_ne
      (I := I) g₀ hEnorm x₀ y₀ hne
  have hdist_eq : (riemannianEDistOf (I := I) g₀ x₀ y₀).toReal = d := by
    have hr : riemannianEDist I x₀ y₀ = riemannianEDistOf (I := I) g₀ x₀ y₀ := rfl
    rw [← hr, hγ_dist, ENNReal.toReal_ofReal hd.le]
  obtain ⟨e, heDiff, hpar, heON, hePerp, he_sm⟩ :=
    exists_parallel_perp_frame (I := I) g₀ γ hγ_sm hd (fun t _ => hγ_geo t) (hγ_unit 0)
  obtain ⟨U_x, U_y, Φ, hUx, hx₀Ux, hUy, hy₀Uy, hΦ_sm, hΦ_ends, hΦ_center,
      hΦ_l0, hΦ_lp, hΦ_r0, hΦ_rp⟩ :=
    offdiag_variation_family_aux g₀ hEnorm γ d hd hγ_sm hγ_unit e he_sm heON hePerp
  rw [hγ0] at hx₀Ux hΦ_center hΦ_l0 hΦ_lp hΦ_r0 hΦ_rp
  rw [hγd] at hy₀Uy hΦ_center hΦ_l0 hΦ_lp hΦ_r0 hΦ_rp
  let b_bar : ℝ → M × M → ℝ := fun t' p =>
    d * ∫ s in (0 : ℝ)..d, (S.base.metric t').inner (Φ p s)
      (mfderiv 𝓘(ℝ, ℝ) I (Φ p) s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I (Φ p) s (1 : ℝ))
  let Vx : Set M := (chartAt H x₀).source ∩ U_x
  let Vy : Set M := (chartAt H y₀).source ∩ U_y
  have hVx_open : IsOpen Vx := (chartAt H x₀).open_source.inter hUx
  have hVy_open : IsOpen Vy := (chartAt H y₀).open_source.inter hUy
  have hx₀_Vx : x₀ ∈ Vx := ⟨mem_chart_source H x₀, hx₀Ux⟩
  have hy₀_Vy : y₀ ∈ Vy := ⟨mem_chart_source H y₀, hy₀Uy⟩
  have hb_bar_sm' : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (b_bar t₀) (Vx ×ˢ Vy) := by
    have hsp := contMDiffOn_curveSpeedSq g₀ (hUx.prod hUy) Φ hΦ_sm
    let φ₁ := extChartAt I x₀
    let φ₂ := extChartAt I y₀
    let W₁ : Set E := φ₁.target ∩ φ₁.symm ⁻¹' U_x
    let W₂ : Set E := φ₂.target ∩ φ₂.symm ⁻¹' U_y
    have hW₁_open : IsOpen W₁ :=
      (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
        (isOpen_extChartAt_target x₀) hUx
    have hW₂_open : IsOpen W₂ :=
      (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
        (isOpen_extChartAt_target y₀) hUy
    let F_loc : (E × E) → ℝ → ℝ := fun z s =>
      g₀.inner (Φ (φ₁.symm z.1, φ₂.symm z.2) s)
        (mfderiv 𝓘(ℝ, ℝ) I (Φ (φ₁.symm z.1, φ₂.symm z.2)) s (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I (Φ (φ₁.symm z.1, φ₂.symm z.2)) s (1 : ℝ))
    have hF_loc_cd : ContDiffOn ℝ ∞ (fun q : (E × E) × ℝ => F_loc q.1 q.2)
        ((W₁ ×ˢ W₂) ×ˢ Set.univ) := by
      have hmap : ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) ((I.prod I).prod 𝓘(ℝ, ℝ)) ∞
          (fun q : (E × E) × ℝ => ((φ₁.symm q.1.1, φ₂.symm q.1.2), q.2))
          ((W₁ ×ˢ W₂) ×ˢ Set.univ) := by
        have h1 : ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) I ∞
            (fun q : (E × E) × ℝ => φ₁.symm q.1.1) ((W₁ ×ˢ W₂) ×ˢ Set.univ) :=
          (contMDiffOn_extChartAt_symm x₀).comp
            (contDiff_fst.fst.contMDiff.contMDiffOn) (fun q hq => hq.1.1.1)
        have h2 : ContMDiffOn 𝓘(ℝ, (E × E) × ℝ) I ∞
            (fun q : (E × E) × ℝ => φ₂.symm q.1.2) ((W₁ ×ˢ W₂) ×ˢ Set.univ) :=
          (contMDiffOn_extChartAt_symm y₀).comp
            (contDiff_fst.snd.contMDiff.contMDiffOn) (fun q hq => hq.1.2.1)
        exact (h1.prodMk h2).prodMk (contDiff_snd.contMDiff.contMDiffOn)
      have hcomp := hsp.comp hmap (fun q hq => ⟨⟨hq.1.1.2, hq.1.2.2⟩, Set.mem_univ _⟩)
      exact contMDiffOn_iff_contDiffOn.mp hcomp
    have hInt_cd : ContDiffOn ℝ ∞ (fun z : E × E => d * ∫ s in (0 : ℝ)..d, F_loc z s)
        (W₁ ×ˢ W₂) :=
      contDiffOn_const.mul (contDiffOn_paramIntervalIntegral_open (hW₁_open.prod hW₂_open) 0 d
        F_loc hF_loc_cd)
    have hcomp_on : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : M × M => d * ∫ s in (0 : ℝ)..d, F_loc (φ₁ p.1, φ₂ p.2) s) (Vx ×ˢ Vy) := by
      have hφ₁ : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ (fun p : M × M => φ₁ p.1) (Vx ×ˢ Vy) :=
        (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).comp
          contMDiffOn_fst (fun _ hp => hp.1.1)
      have hφ₂ : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ (fun p : M × M => φ₂ p.2) (Vx ×ˢ Vy) :=
        (contMDiffOn_extChartAt (I := I) (x := y₀) (n := ∞)).comp
          contMDiffOn_snd (fun _ hp => hp.2.1)
      have hφ : ContMDiffOn (I.prod I) 𝓘(ℝ, E × E) ∞
          (fun p : M × M => (φ₁ p.1, φ₂ p.2)) (Vx ×ˢ Vy) :=
        hφ₁.prodMk_space hφ₂
      refine hInt_cd.contMDiffOn.comp hφ fun p hp => ⟨?_, ?_⟩
      · have hs1 : p.1 ∈ φ₁.source := by simpa [φ₁, extChartAt_source] using hp.1.1
        refine ⟨φ₁.map_source hs1, ?_⟩
        rw [Set.mem_preimage, φ₁.left_inv hs1]
        exact hp.1.2
      · have hs2 : p.2 ∈ φ₂.source := by simpa [φ₂, extChartAt_source] using hp.2.1
        refine ⟨φ₂.map_source hs2, ?_⟩
        rw [Set.mem_preimage, φ₂.left_inv hs2]
        exact hp.2.2
    refine hcomp_on.congr fun p hp => ?_
    have hs1 : p.1 ∈ φ₁.source := by simpa [φ₁, extChartAt_source] using hp.1.1
    have hs2 : p.2 ∈ φ₂.source := by simpa [φ₂, extChartAt_source] using hp.2.1
    dsimp only [b_bar, F_loc]
    rw [φ₁.left_inv hs1, φ₂.left_inv hs2]
  obtain ⟨b_sm, hb_sm_smooth, hb_sm_germ⟩ :=
    exists_smooth_germ (I := I.prod I) (hVx_open.prod hVy_open)
      (Set.mk_mem_prod hx₀_Vx hy₀_Vy) hb_bar_sm'
  let b : ℝ → M × M → ℝ := fun t' p => if t' = t₀ then b_sm p else b_bar t' p
  let dt : ℝ := -2 * d * ∫ s in (0 : ℝ)..d, ricciTensor (I := I) g₀ (γ s)
    (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))
  have hb_t0_fun : b t₀ = b_sm := by funext p; simp [b]
  have hΦ₀ : Φ (x₀, y₀) = γ := funext hΦ_center
  have hΦ_E : ∀ t' : ℝ, d * ∫ s in (0 : ℝ)..d, (S.base.metric t').inner (Φ (x₀, y₀) s)
      (mfderiv 𝓘(ℝ, ℝ) I (Φ (x₀, y₀)) s (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (Φ (x₀, y₀)) s (1 : ℝ)) =
      d * ∫ s in (0 : ℝ)..d, (S.base.metric t').inner (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) := fun t' =>
    congrArg (fun fn : ℝ → M => d * ∫ s in (0 : ℝ)..d, (S.base.metric t').inner (fn s)
      (mfderiv 𝓘(ℝ, ℝ) I fn s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I fn s (1 : ℝ))) hΦ₀
  have hint1 : ∫ s in (0 : ℝ)..d, (S.base.metric t₀).inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) =
      ∫ _s in (0 : ℝ)..d, (1 : ℝ) :=
    intervalIntegral.integral_congr fun s _ => hγ_unit s
  have hb_center : b_sm (x₀, y₀) = d ^ 2 := by
    rw [hb_sm_germ.eq_of_nhds]
    dsimp only [b_bar]
    rw [hΦ_E t₀, hint1, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  have hb_bar_center : b_bar t₀ (x₀, y₀) = d ^ 2 := by
    dsimp only [b_bar]
    rw [hΦ_E t₀, hint1, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  refine ⟨b, dt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb_t0_fun]
    exact hb_sm_smooth
  · have hq_mem : Set.univ ×ˢ (U_x ×ˢ U_y) ∈ 𝓝 (t₀, (x₀, y₀)) :=
      prod_mem_nhds Filter.univ_mem (prod_mem_nhds (hUx.mem_nhds hx₀Ux) (hUy.mem_nhds hy₀Uy))
    filter_upwards [hq_mem, continuous_snd.continuousAt.eventually hb_sm_germ] with q hq hgerm
    have hΦq_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (Φ q.2) (Set.Icc 0 d) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) ((I.prod I).prod 𝓘(ℝ, ℝ)) ∞
          (fun s : ℝ => (q.2, s)) (Set.Icc 0 d) :=
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      exact ((hΦ_sm.comp h1 (fun s _ => ⟨hq.2, Set.mem_univ _⟩)).of_le (by simp))
    have hE_int : IntegrableOn (fun s => (S.base.metric q.1).inner (Φ q.2 s)
        (mfderiv 𝓘(ℝ, ℝ) I (Φ q.2) s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I (Φ q.2) s (1 : ℝ)))
        (Set.Icc 0 d) :=
      integrableOn_inner_mfderiv_self_of_contMDiffOn (S.base.metric q.1) hΦq_sm
    have hdist_le := riemannianEDistOf_toReal_sq_le_curveEnergy (S.base.metric q.1) hd.le
      hΦq_sm hE_int
    rw [(hΦ_ends q.2.1 hq.2.1 q.2.2 hq.2.2).1,
      (hΦ_ends q.2.1 hq.2.1 q.2.2 hq.2.2).2, sub_zero] at hdist_le
    have hbeq : b q.1 q.2 = b_bar q.1 q.2 := by
      by_cases ht : q.1 = t₀
      · subst ht; simpa [b] using hgerm
      · simp [b, ht]
    rw [hbeq]
    exact hdist_le
  · rw [hb_t0_fun, hb_center, hdist_eq]
  · have heq_t : (fun t => b t (x₀, y₀)) =
        (fun t => d * ∫ s in (0 : ℝ)..d, (S.base.metric t).inner (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) := by
      funext t
      by_cases ht : t = t₀
      · subst ht
        rw [hb_t0_fun, hb_center, ← hb_bar_center]
        exact hΦ_E t
      · simp only [b, ht, ↓reduceIte]
        exact hΦ_E t
    rw [heq_t]
    exact offdiag_curve_energy_deriv_time S hS ht₀ hd hγ_sm
  · rw [hb_t0_fun]
    have hsplit : laplacianAt (I := I.prod I) (flowG (S.prod S)) t₀ b_sm (x₀, y₀) =
        laplacian (I := I) (leviCivitaConnection (I := I) g₀) g₀ (fun y => b_sm (y, y₀)) x₀ +
          laplacian (I := I) (leviCivitaConnection (I := I) g₀) g₀ (fun z => b_sm (x₀, z)) y₀ := by
      change laplacian (I := I.prod I) (leviCivitaConnection (I := I.prod I) (g₀.prod g₀))
          (g₀.prod g₀) b_sm (x₀, y₀) = _
      exact laplacian_prod_eq_add_of_contMDiffOn g₀ g₀ isOpen_univ
        hb_sm_smooth.contMDiffOn (Set.mem_univ _)
    let n : ℕ := Module.finrank ℝ E
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hn_eq : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hn_pos
    let X₀ : TangentSpace I x₀ := by rw [← hγ0]; exact mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)
    let X₁ : TangentSpace I y₀ := by rw [← hγd]; exact mfderiv 𝓘(ℝ, ℝ) I γ d (1 : ℝ)
    let U₀ : Fin (n - 1) → TangentSpace I x₀ := fun j => by rw [← hγ0]; exact (e j).toFun 0
    let U₁ : Fin (n - 1) → TangentSpace I y₀ := fun j => by rw [← hγd]; exact (e j).toFun d
    let Bx' : Fin (n - 1 + 1) → TangentSpace I x₀ := Fin.cases X₀ U₀
    let By' : Fin (n - 1 + 1) → TangentSpace I y₀ := Fin.cases X₁ U₁
    let Bx : Fin n → TangentSpace I x₀ := fun i => Bx' (Fin.cast hn_eq.symm i)
    let By : Fin n → TangentSpace I y₀ := fun i => By' (Fin.cast hn_eq.symm i)
    have hBx_ON : ∀ i j : Fin n, g₀.inner x₀ (Bx i) (Bx j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      have hij : (i = j) ↔ (Fin.cast hn_eq.symm i = Fin.cast hn_eq.symm j) :=
        (Fin.cast_inj hn_eq.symm).symm
      dsimp only [Bx]
      rw [if_congr hij rfl rfl]
      refine Fin.cases ?_ ?_ (Fin.cast hn_eq.symm i) <;>
        refine Fin.cases ?_ ?_ (Fin.cast hn_eq.symm j)
      · have hx := hγ_unit 0
        simp only [Bx', Fin.cases_zero, ↓reduceIte]
        have hx0 := hγ0
        subst hx0
        exact hx
      · intro k
        have hp := hePerp 0 ⟨le_rfl, hd.le⟩ k
        simp only [Bx', Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero k).symm, ↓reduceIte]
        have hx0 := hγ0
        subst hx0
        rw [g₀.symm]
        exact hp
      · intro k
        have hp := hePerp 0 ⟨le_rfl, hd.le⟩ k
        simp only [Bx', Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
        have hx0 := hγ0
        subst hx0
        exact hp
      · intro k l
        have hon := heON 0 ⟨le_rfl, hd.le⟩ l k
        simp only [Bx', Fin.cases_succ, Fin.succ_inj]
        have hx0 := hγ0
        subst hx0
        exact hon
    have hBy_ON : ∀ i j : Fin n, g₀.inner y₀ (By i) (By j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      have hij : (i = j) ↔ (Fin.cast hn_eq.symm i = Fin.cast hn_eq.symm j) :=
        (Fin.cast_inj hn_eq.symm).symm
      dsimp only [By]
      rw [if_congr hij rfl rfl]
      refine Fin.cases ?_ ?_ (Fin.cast hn_eq.symm i) <;>
        refine Fin.cases ?_ ?_ (Fin.cast hn_eq.symm j)
      · have hy := hγ_unit d
        simp only [By', Fin.cases_zero, ↓reduceIte]
        have hyd := hγd
        subst hyd
        exact hy
      · intro k
        have hp := hePerp d ⟨hd.le, le_rfl⟩ k
        simp only [By', Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero k).symm, ↓reduceIte]
        have hyd := hγd
        subst hyd
        rw [g₀.symm]
        exact hp
      · intro k
        have hp := hePerp d ⟨hd.le, le_rfl⟩ k
        simp only [By', Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
        have hyd := hγd
        subst hyd
        exact hp
      · intro k l
        have hon := heON d ⟨hd.le, le_rfl⟩ l k
        simp only [By', Fin.cases_succ, Fin.succ_inj]
        have hyd := hγd
        subst hyd
        exact hon
    have hbx_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => b_sm (x, y₀)) :=
      hb_sm_smooth.comp (contMDiff_id.prodMk contMDiff_const)
    have hby_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => b_sm (x₀, y)) :=
      hb_sm_smooth.comp (contMDiff_const.prodMk contMDiff_id)
    rw [hsplit,
      laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal g₀ isOpen_univ hbx_sm.contMDiffOn
        (Set.mem_univ x₀) Bx hBx_ON,
      laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal g₀ isOpen_univ hby_sm.contMDiffOn
        (Set.mem_univ y₀) By hBy_ON]
    have hsumx : (∑ i : Fin n, hessFun (I := I) g₀ (fun x => b_sm (x, y₀)) x₀ (Bx i) (Bx i)) =
        hessFun (I := I) g₀ (fun x => b_sm (x, y₀)) x₀ X₀ X₀ +
          ∑ j : Fin (n - 1), hessFun (I := I) g₀ (fun x => b_sm (x, y₀)) x₀ (U₀ j) (U₀ j) := by
      have h1 : (∑ i : Fin n, hessFun (I := I) g₀ (fun x => b_sm (x, y₀)) x₀ (Bx i) (Bx i)) =
          ∑ i : Fin (n - 1 + 1),
            hessFun (I := I) g₀ (fun x => b_sm (x, y₀)) x₀ (Bx' i) (Bx' i) :=
        Fintype.sum_equiv (finCongr hn_eq.symm) _ _ (fun _ => rfl)
      rw [h1, Fin.sum_univ_succ]
      rfl
    have hsumy : (∑ i : Fin n, hessFun (I := I) g₀ (fun y => b_sm (x₀, y)) y₀ (By i) (By i)) =
        hessFun (I := I) g₀ (fun y => b_sm (x₀, y)) y₀ X₁ X₁ +
          ∑ j : Fin (n - 1), hessFun (I := I) g₀ (fun y => b_sm (x₀, y)) y₀ (U₁ j) (U₁ j) := by
      have h1 : (∑ i : Fin n, hessFun (I := I) g₀ (fun y => b_sm (x₀, y)) y₀ (By i) (By i)) =
          ∑ i : Fin (n - 1 + 1),
            hessFun (I := I) g₀ (fun y => b_sm (x₀, y)) y₀ (By' i) (By' i) :=
        Fintype.sum_equiv (finCongr hn_eq.symm) _ _ (fun _ => rfl)
      rw [h1, Fin.sum_univ_succ]
      rfl
    let Wγ_sec : ∀ s, TangentSpace I (γ s) := fun s => mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)
    have hWγ_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s => (⟨γ s, Wγ_sec s⟩ : TangentBundle I M)) := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
          (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
        intro s₀
        rw [contMDiffAt_totalSpace]
        exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const⟩
      have h2 := (hγ_sm.contMDiff_tangentMap le_rfl).comp h1
      intro s₀
      exact (h2 s₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hev_bx : ∀ v : TangentSpace I x₀,
        (fun r => b_sm (intrinsicGeodesic (I := I) g₀ hEnorm x₀ v r, y₀)) =ᶠ[𝓝 (0 : ℝ)]
        fun r => b_bar t₀ (intrinsicGeodesic (I := I) g₀ hEnorm x₀ v r, y₀) := fun v => by
      have hσ_cont :
          ContinuousAt (fun r => (intrinsicGeodesic (I := I) g₀ hEnorm x₀ v r, y₀)) 0 :=
        ((intrinsicGeodesic_contMDiff g₀ hEnorm x₀ v).continuous.prodMk
          continuous_const).continuousAt
      have h0 : (intrinsicGeodesic (I := I) g₀ hEnorm x₀ v 0, y₀) = (x₀, y₀) := by
        rw [intrinsicGeodesic_zero]
      exact (show Filter.Tendsto (fun r => (intrinsicGeodesic (I := I) g₀ hEnorm x₀ v r, y₀))
        (𝓝 0) (𝓝 (x₀, y₀)) from h0 ▸ hσ_cont.tendsto).eventually hb_sm_germ
    have hev_by : ∀ v : TangentSpace I y₀,
        (fun r => b_sm (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ v r)) =ᶠ[𝓝 (0 : ℝ)]
        fun r => b_bar t₀ (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ v r) := fun v => by
      have hσ_cont :
          ContinuousAt (fun r => (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ v r)) 0 :=
        (continuous_const.prodMk
          (intrinsicGeodesic_contMDiff g₀ hEnorm y₀ v).continuous).continuousAt
      have h0 : (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ v 0) = (x₀, y₀) := by
        rw [intrinsicGeodesic_zero]
      exact (show Filter.Tendsto (fun r => (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ v r))
        (𝓝 0) (𝓝 (x₀, y₀)) from h0 ▸ hσ_cont.tendsto).eventually hb_sm_germ
    have hW_X₀ : HEq (Wγ_sec 0) X₀ := by
      dsimp only [Wγ_sec, X₀]
      have hx0 := hγ0
      subst hx0
      exact HEq.rfl
    have hW_X₁ : HEq (Wγ_sec d) X₁ := by
      dsimp only [Wγ_sec, X₁]
      have hyd := hγd
      subst hyd
      exact HEq.rfl
    have hW_U₀ : ∀ j : Fin (n - 1), HEq ((e j).toFun 0) (U₀ j) := fun j => by
      dsimp only [U₀]
      have hx0 := hγ0
      subst hx0
      exact HEq.rfl
    have hW_U₁ : ∀ j : Fin (n - 1), HEq ((e j).toFun d) (U₁ j) := fun j => by
      dsimp only [U₁]
      have hyd := hγd
      subst hyd
      exact HEq.rfl
    have hhess_X₀ : hessFun (I := I) g₀ (fun x => b_sm (x, y₀)) x₀ X₀ X₀ = 2 := by
      have hw : ContDiff ℝ ∞ (fun s => 1 - s / d) := contDiff_const.sub (contDiff_id.div_const d)
      have hvar : ∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
          Φ (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r, y₀) s =
            intrinsicGeodesic (I := I) g₀ hEnorm (γ s) (Wγ_sec s) (r * (1 - s / d)) := by
        obtain ⟨ε, hε, hball⟩ := hΦ_l0
        refine ⟨ε, hε, fun r hr s => ?_⟩
        have hx0 := hγ0
        subst hx0
        exact hball r hr s
      have heq := hessFun_intrinsic_var_eq g₀ hEnorm γ d hd hγ_sm hγ_geo
        x₀ X₀ Wγ_sec hWγ_sm (fun s => 1 - s / d) hw
        (fun r s => Φ (intrinsicGeodesic (I := I) g₀ hEnorm x₀ X₀ r, y₀) s) hvar
        0 d (Or.inl ⟨rfl, rfl⟩) (by simp) (by simp [div_self hd.ne']) hγ0 hW_X₀
        (fun x => b_sm (x, y₀)) hbx_sm (hev_bx X₀)
      rw [heq]
      have hl : (fun s => (1 - s / d) • Wγ_sec s) =
          (fun s => ((-1 / d) * s + 1) • mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) := by
        funext s; congr 1; ring
      rw [hl, longitudinal_indexForm g₀ γ hγ_sm hd hγ_geo hγ_unit (-1 / d) 1]
      field_simp
    have hhess_X₁ : hessFun (I := I) g₀ (fun y => b_sm (x₀, y)) y₀ X₁ X₁ = 2 := by
      have hw : ContDiff ℝ ∞ (fun s => s / d) := contDiff_id.div_const d
      have hvar : ∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
          Φ (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) s =
            intrinsicGeodesic (I := I) g₀ hEnorm (γ s) (Wγ_sec s) (r * (s / d)) := by
        obtain ⟨ε, hε, hball⟩ := hΦ_r0
        refine ⟨ε, hε, fun r hr s => ?_⟩
        have hyd := hγd
        subst hyd
        exact hball r hr s
      have heq := hessFun_intrinsic_var_eq g₀ hEnorm γ d hd hγ_sm hγ_geo
        y₀ X₁ Wγ_sec hWγ_sm (fun s => s / d) hw
        (fun r s => Φ (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ X₁ r) s) hvar
        d 0 (Or.inr ⟨rfl, rfl⟩) (by simp [div_self hd.ne']) (by simp) hγd hW_X₁
        (fun y => b_sm (x₀, y)) hby_sm (hev_by X₁)
      rw [heq]
      have hl : (fun s => (s / d) • Wγ_sec s) =
          (fun s => ((1 / d) * s + 0) • mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) := by
        funext s; congr 1; ring
      rw [hl, longitudinal_indexForm g₀ γ hγ_sm hd hγ_geo hγ_unit (1 / d) 0]
      field_simp
    let w₁ : ℝ → ℝ := fun s => Real.cos (Real.pi * s / (2 * d))
    let w₂ : ℝ → ℝ := fun s => Real.sin (Real.pi * s / (2 * d))
    have hw₁_sm : ContDiff ℝ ∞ w₁ :=
      Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const (2 * d))
    have hw₂_sm : ContDiff ℝ ∞ w₂ :=
      Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const (2 * d))
    have hhess_U₀ : ∀ j : Fin (n - 1),
        hessFun (I := I) g₀ (fun x => b_sm (x, y₀)) x₀ (U₀ j) (U₀ j) =
          2 * d * indexForm (I := I) g₀ γ 0 d
            ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
            ((SectionAlongCurve.smulFun w₁ (e j)).toFun) := fun j => by
      have hvar : ∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
          Φ (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ j) r, y₀) s =
            intrinsicGeodesic (I := I) g₀ hEnorm (γ s) ((e j).toFun s) (r * w₁ s) := by
        obtain ⟨ε, hε, hball⟩ := hΦ_lp j
        refine ⟨ε, hε, fun r hr s => ?_⟩
        have hx0 := hγ0
        subst hx0
        exact hball r hr s
      have heq := hessFun_intrinsic_var_eq g₀ hEnorm γ d hd hγ_sm hγ_geo
        x₀ (U₀ j) (fun s => (e j).toFun s) (he_sm j) w₁ hw₁_sm
        (fun r s => Φ (intrinsicGeodesic (I := I) g₀ hEnorm x₀ (U₀ j) r, y₀) s) hvar
        0 d (Or.inl ⟨rfl, rfl⟩) (by simp [w₁])
        (by simp [w₁, show Real.pi * d / (2 * d) = Real.pi / 2 by field_simp, Real.cos_pi_div_two])
        hγ0 (hW_U₀ j) (fun x => b_sm (x, y₀)) hbx_sm (hev_bx (U₀ j))
      exact heq
    have hhess_U₁ : ∀ j : Fin (n - 1),
        hessFun (I := I) g₀ (fun y => b_sm (x₀, y)) y₀ (U₁ j) (U₁ j) =
          2 * d * indexForm (I := I) g₀ γ 0 d
            ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
            ((SectionAlongCurve.smulFun w₂ (e j)).toFun) := fun j => by
      have hvar : ∃ ε > 0, ∀ r ∈ Metric.ball (0 : ℝ) ε, ∀ s : ℝ,
          Φ (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ j) r) s =
            intrinsicGeodesic (I := I) g₀ hEnorm (γ s) ((e j).toFun s) (r * w₂ s) := by
        obtain ⟨ε, hε, hball⟩ := hΦ_rp j
        refine ⟨ε, hε, fun r hr s => ?_⟩
        have hyd := hγd
        subst hyd
        exact hball r hr s
      have heq := hessFun_intrinsic_var_eq g₀ hEnorm γ d hd hγ_sm hγ_geo
        y₀ (U₁ j) (fun s => (e j).toFun s) (he_sm j) w₂ hw₂_sm
        (fun r s => Φ (x₀, intrinsicGeodesic (I := I) g₀ hEnorm y₀ (U₁ j) r) s) hvar
        d 0 (Or.inr ⟨rfl, rfl⟩)
        (by simp [w₂, show Real.pi * d / (2 * d) = Real.pi / 2 by field_simp, Real.sin_pi_div_two])
        (by simp [w₂]) hγd (hW_U₁ j) (fun y => b_sm (x₀, y)) hby_sm (hev_by (U₁ j))
      exact heq
    have hRicCont : ContinuousOn (fun s => ricciTensor (I := I) g₀ (γ s)
        (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) (Set.Icc 0 d) :=
      ricci_curve_continuousOn_const S hS ht₀ hγ_sm
    have hInt₁ : ∀ j : Fin (n - 1), IntervalIntegrable (fun s =>
        indexFormIntegrand (I := I) g₀ γ
          ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
          ((SectionAlongCurve.smulFun w₁ (e j)).toFun) s) MeasureTheory.volume 0 d := fun j =>
      intervalIntegrable_indexFormIntegrand_parallel_smul g₀ γ hγ_sm hd (e j) (he_sm j)
        (heDiff j) (hpar j) (fun t ht => by simpa using heON t ht j j) hw₁_sm
    have hInt₂ : ∀ j : Fin (n - 1), IntervalIntegrable (fun s =>
        indexFormIntegrand (I := I) g₀ γ
          ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
          ((SectionAlongCurve.smulFun w₂ (e j)).toFun) s) MeasureTheory.volume 0 d := fun j =>
      intervalIntegrable_indexFormIntegrand_parallel_smul g₀ γ hγ_sm hd (e j) (he_sm j)
        (heDiff j) (hpar j) (fun t ht => by simpa using heON t ht j j) hw₂_sm
    have hcos_sin := cos_sin_index_sum g₀ γ hγ_sm hd hγ_unit e heDiff hpar heON hePerp
      w₁ w₂ rfl rfl hInt₁ hInt₂ hRicCont
    rw [hsumx, hsumy, hhess_X₀, hhess_X₁]
    simp_rw [hhess_U₀, hhess_U₁]
    have hperp_sum : (∑ j : Fin (n - 1),
          2 * d * indexForm (I := I) g₀ γ 0 d
            ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
            ((SectionAlongCurve.smulFun w₁ (e j)).toFun) +
        ∑ j : Fin (n - 1),
          2 * d * indexForm (I := I) g₀ γ 0 d
            ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
            ((SectionAlongCurve.smulFun w₂ (e j)).toFun)) =
        2 * d * ((((n : ℝ) - 1) * Real.pi ^ 2 / (4 * d) -
          ∫ s in (0 : ℝ)..d, ricciTensor (I := I) g₀ (γ s)
            (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)))) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib, hcos_sin]
    have hlap_val :
        (2 + ∑ j : Fin (n - 1),
            2 * d * indexForm (I := I) g₀ γ 0 d
              ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
              ((SectionAlongCurve.smulFun w₁ (e j)).toFun)) +
          (2 + ∑ j : Fin (n - 1),
            2 * d * indexForm (I := I) g₀ γ 0 d
              ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
              ((SectionAlongCurve.smulFun w₂ (e j)).toFun)) - dt =
        bamlerHn n := by
      have htot :
          (∑ j : Fin (n - 1),
              2 * d * indexForm (I := I) g₀ γ 0 d
                ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
                ((SectionAlongCurve.smulFun w₁ (e j)).toFun)) +
            (∑ j : Fin (n - 1),
              2 * d * indexForm (I := I) g₀ γ 0 d
                ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
                ((SectionAlongCurve.smulFun w₂ (e j)).toFun)) =
          2 * d * ((((n : ℝ) - 1) * Real.pi ^ 2 / (4 * d)) -
            ∫ s in (0 : ℝ)..d, ricciTensor (I := I) g₀ (γ s)
              (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) := hperp_sum
      dsimp only [dt]
      unfold bamlerHn
      have hcalc : (2 + ∑ j : Fin (n - 1),
            2 * d * indexForm (I := I) g₀ γ 0 d
              ((SectionAlongCurve.smulFun w₁ (e j)).toFun)
              ((SectionAlongCurve.smulFun w₁ (e j)).toFun)) +
            (2 + ∑ j : Fin (n - 1),
              2 * d * indexForm (I := I) g₀ γ 0 d
                ((SectionAlongCurve.smulFun w₂ (e j)).toFun)
                ((SectionAlongCurve.smulFun w₂ (e j)).toFun)) =
          4 + 2 * d * ((((n : ℝ) - 1) * Real.pi ^ 2 / (4 * d)) -
            ∫ s in (0 : ℝ)..d, ricciTensor (I := I) g₀ (γ s)
              (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) := by
        linarith [htot]
      rw [hcalc]
      field_simp
      ring
    linarith [hlap_val, hδ]

private lemma exists_distSq_upper_barrier
    [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [SigmaCompactSpace M] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular) (x₀ y₀ : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b : ℝ → M × M → ℝ) (dt : ℝ),
      ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (b t₀) ∧
      (∀ᶠ q : ℝ × (M × M) in 𝓝 (t₀, (x₀, y₀)),
        (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2 ≤ b q.1 q.2) ∧
      b t₀ (x₀, y₀) = (riemannianEDistOf (I := I) (S.base.metric t₀) x₀ y₀).toReal ^ 2 ∧
      HasDerivAt (fun t => b t (x₀, y₀)) dt t₀ ∧
      laplacianAt (I := I.prod I) (flowG (S.prod S)) t₀ (b t₀) (x₀, y₀) - dt <
        bamlerHn (Module.finrank ℝ E) + δ / 2 := by
  by_cases hxy : x₀ = y₀
  · subst hxy
    obtain ⟨b, hb_sm, hq, hb0, hdt, hlap⟩ :=
      exists_distSq_upper_barrier_diag S hS ht₀ x₀ hδ
    refine ⟨b, 0, hb_sm.comp (contMDiff_const.prodMk contMDiff_id), hq, ?_, hdt, ?_⟩
    · rw [hb0, riemannianEDistOf_self, ENNReal.toReal_zero, zero_pow two_ne_zero]
    · simpa using hlap
  · exact exists_distSq_upper_barrier_offdiag S hS ht₀ hxy hδ

end OffDiagBarrierSection

section ParabolicComparisonSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private lemma riemannianEDistOf_toReal_continuousOn_flow
    [CompactSpace M] [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {a b : ℝ} (_hab : a ≤ b) (hcar : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular) :
    ContinuousOn
      (fun q : ℝ × (M × M) =>
        (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal)
      (Set.Icc a b ×ˢ (Set.univ : Set (M × M))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hcar' : Set.Icc a b ⊆ D.carrier := hcar
  obtain ⟨K, hK0, hric0⟩ := exists_tensor_quadratic_bound_on_compact
    (I := I) (M := M) S.base.metric (fun t y => S.ricci t y)
    isCompact_Icc isCompact_univ
    (hS.smoothMetric.metricTensor_cont.mono hcar')
    (hS.ricciCont.mono hcar')
  have hric : ∀ r ∈ Set.Icc a b, ∀ z : M, ∀ ξ : TangentSpace I z,
      |ricciTensor (S.base.metric r) z ξ ξ| ≤ K * (S.base.metric r).inner z ξ ξ := by
    intro r hr z ξ
    have hquad : tensorQuadraticForm (S.ricci r z) ξ = ricciTensor (S.base.metric r) z ξ ξ := by
      simp only [tensorQuadraticForm, SolutionOn.ricci, SolutionFamily.ricci_apply,
        SolutionFamily.ricciAt]
      convert metricRicciAt_apply_eq_ricciTensor (S.base.metric r) z ξ ξ using 2
      ext k
      fin_cases k <;> rfl
    rw [← hquad]
    exact hric0 r hr z (Set.mem_univ z) ξ
  have hpde : ∀ r ∈ Set.Icc a b, ∀ z : M, ∀ v : TangentSpace I z,
      HasDerivWithinAt (fun t => (S.base.metric t).inner z v v)
        (-2 * ricciTensor (S.base.metric r) z v v) (Set.Icc a b) r :=
    fun r hr z v => metricPDE_Icc S hS hcar hreg r hr z v v
  have hexp : ∀ (s t : ℝ), s ∈ Set.Icc a b → t ∈ Set.Icc a b → ∀ x y : M,
      ENNReal.ofReal (Real.exp (-K * |s - t|)) *
          riemannianEDistOf (I := I) (S.base.metric t) x y ≤
        riemannianEDistOf (I := I) (S.base.metric s) x y ∧
      riemannianEDistOf (I := I) (S.base.metric s) x y ≤
        ENNReal.ofReal (Real.exp (K * |s - t|)) *
          riemannianEDistOf (I := I) (S.base.metric t) x y := by
    intro s t hs ht x y
    exact riemannianEDistOf_exp_bounds_of_abs_ricciTensor_le
      (fun r => S.base.metric r) hpde hric hs ht x y
  intro ⟨t₀, p₀⟩ ⟨ht₀, _⟩
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hcont_p : Continuous (fun p : M × M =>
      (riemannianEDistOf (I := I) (S.base.metric t₀) p.1 p.2).toReal) :=
    continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t₀)
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_p.continuousOn
  let C : ℝ := max C₀ 1
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hCbound : ∀ p : M × M,
      (riemannianEDistOf (I := I) (S.base.metric t₀) p.1 p.2).toReal ≤ C := by
    intro p
    have hp := hC₀ p (Set.mem_univ p)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hp
    exact hp.trans (le_max_left C₀ 1)
  have hcont_t : Continuous (fun t : ℝ => (Real.exp (K * |t - t₀|) - 1) * C) := by fun_prop
  have ht_ev : ∀ᶠ t : ℝ in 𝓝 t₀, (Real.exp (K * |t - t₀|) - 1) * C < ε / 2 := by
    refine hcont_t.continuousAt.eventually (eventually_lt_nhds ?_)
    simp [half_pos hε]
  have hp_ev : ∀ᶠ p : M × M in 𝓝 p₀,
      |(riemannianEDistOf (I := I) (S.base.metric t₀) p.1 p.2).toReal -
        (riemannianEDistOf (I := I) (S.base.metric t₀) p₀.1 p₀.2).toReal| < ε / 2 := by
    have hca := hcont_p.continuousAt (x := p₀)
    have hev := Metric.continuousAt_iff'.mp hca (ε / 2) (half_pos hε)
    filter_upwards [hev] with p hp
    simpa only [Real.dist_eq] using hp
  have hprod_nhds : {q : ℝ × (M × M) |
      (Real.exp (K * |q.1 - t₀|) - 1) * C < ε / 2 ∧
      |(riemannianEDistOf (I := I) (S.base.metric t₀) q.2.1 q.2.2).toReal -
        (riemannianEDistOf (I := I) (S.base.metric t₀) p₀.1 p₀.2).toReal| < ε / 2} ∈
      𝓝 (t₀, p₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ht_ev hp_ev
  filter_upwards [nhdsWithin_le_nhds hprod_nhds, self_mem_nhdsWithin] with q hq hqmem
  have hqs : q.1 ∈ Set.Icc a b := hqmem.1
  have hbd := hexp q.1 t₀ hqs ht₀ q.2.1 q.2.2
  have hne_top_s : riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2 ≠ ⊤ :=
    riemannianEDistOf_ne_top (S.base.metric q.1) q.2.1 q.2.2
  have hne_top_t₀ : riemannianEDistOf (I := I) (S.base.metric t₀) q.2.1 q.2.2 ≠ ⊤ :=
    riemannianEDistOf_ne_top (S.base.metric t₀) q.2.1 q.2.2
  set ds : ℝ := (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal
  set dt₀ : ℝ := (riemannianEDistOf (I := I) (S.base.metric t₀) q.2.1 q.2.2).toReal
  have hlow : Real.exp (-K * |q.1 - t₀|) * dt₀ ≤ ds := by
    have h1 := ENNReal.toReal_mono hne_top_s hbd.1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    exact h1
  have hupp : ds ≤ Real.exp (K * |q.1 - t₀|) * dt₀ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top_t₀) hbd.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    exact h1
  have hdt₀_nn : 0 ≤ dt₀ := ENNReal.toReal_nonneg
  have hdt₀_le : dt₀ ≤ C := hCbound q.2
  have hexp_diff : 1 - Real.exp (-K * |q.1 - t₀|) ≤ Real.exp (K * |q.1 - t₀|) - 1 := by
    have hneg : -K * |q.1 - t₀| = -(K * |q.1 - t₀|) := by ring
    rw [hneg]
    linarith [Real.add_one_le_exp (K * |q.1 - t₀|), Real.add_one_le_exp (-(K * |q.1 - t₀|))]
  have habs_s_t₀ : |ds - dt₀| ≤ (Real.exp (K * |q.1 - t₀|) - 1) * C := by
    rw [abs_le]
    constructor
    · have h1 : -(1 - Real.exp (-K * |q.1 - t₀|)) * dt₀ ≤ ds - dt₀ := by linarith
      have h2 : (1 - Real.exp (-K * |q.1 - t₀|)) * dt₀ ≤
          (Real.exp (K * |q.1 - t₀|) - 1) * C := by
        apply mul_le_mul hexp_diff hdt₀_le hdt₀_nn
        have : 0 ≤ K * |q.1 - t₀| := mul_nonneg hK0 (abs_nonneg _)
        linarith [Real.add_one_le_exp (K * |q.1 - t₀|)]
      linarith
    · have h1 : ds - dt₀ ≤ (Real.exp (K * |q.1 - t₀|) - 1) * dt₀ := by linarith
      have h2 : (Real.exp (K * |q.1 - t₀|) - 1) * dt₀ ≤
          (Real.exp (K * |q.1 - t₀|) - 1) * C := by
        apply mul_le_mul_of_nonneg_left hdt₀_le
        have : 0 ≤ K * |q.1 - t₀| := mul_nonneg hK0 (abs_nonneg _)
        linarith [Real.add_one_le_exp (K * |q.1 - t₀|)]
      linarith
  rw [Real.dist_eq]
  have htri : |ds - (riemannianEDistOf (I := I) (S.base.metric t₀) p₀.1 p₀.2).toReal| ≤
      |ds - dt₀| +
        |dt₀ - (riemannianEDistOf (I := I) (S.base.metric t₀) p₀.1 p₀.2).toReal| :=
    abs_sub_le ds dt₀ _
  linarith [hq.1, hq.2, habs_s_t₀, htri]

private lemma heat_prod_le_distSq_add_hn
    [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {a b : ℝ} (hab : a ≤ b) (hcar : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    {u : ℝ → M × M → ℝ}
    (hu_sm : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => u q.1 q.2) (Set.Ioo a b ×ˢ Set.univ))
    (hu_cont : ContinuousOn (fun q : ℝ × (M × M) => u q.1 q.2)
      (Set.Icc a b ×ˢ Set.univ))
    (hu_eq : ∀ t ∈ Set.Ioo a b, ∀ p : M × M,
      HasDerivAt (fun s => u s p)
        (laplacianAt (I := I.prod I) (flowG (S.prod S)) t (u t) p) t)
    (hu_init : ∀ p : M × M,
      u a p ≤ (riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2) :
    ∀ t ∈ Set.Icc a b, ∀ p : M × M,
      u t p ≤ (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 +
        bamlerHn (Module.finrank ℝ E) * (t - a) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  rcases eq_or_lt_of_le hab with rfl | hlt
  · intro t ht p
    have hteq : t = a := le_antisymm ht.2 ht.1
    subst hteq
    simpa only [sub_self, mul_zero, add_zero] using hu_init p
  have hd_cont : ContinuousOn
      (fun q : ℝ × (M × M) =>
        (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2)
      (Set.Icc a b ×ˢ (Set.univ : Set (M × M))) :=
    (riemannianEDistOf_toReal_continuousOn_flow S hS hab hcar hreg).pow 2
  have hdiff_cont : ContinuousOn
      (fun q : ℝ × (M × M) => u q.1 q.2 -
        (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2)
      (Set.Icc a b ×ˢ (Set.univ : Set (M × M))) :=
    hu_cont.sub hd_cont
  have hK_comp : IsCompact (Set.Icc a b ×ˢ (Set.univ : Set (M × M))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B₀, hB₀⟩ := hK_comp.exists_bound_of_continuousOn hdiff_cont
  let B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right B₀ 0
  have hBbound : ∀ q ∈ Set.Icc a b ×ˢ (Set.univ : Set (M × M)),
      u q.1 q.2 -
        (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2 ≤ B := by
    intro q hq
    have h1 := hB₀ q hq
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans (h1.trans (le_max_left B₀ 0))
  have hIco : ∀ t ∈ Set.Ico a b, ∀ p : M × M,
      u t p ≤ (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 +
        bamlerHn (Module.finrank ℝ E) * (t - a) := by
    intro t ht p
    have hbound_δ_η : ∀ δ > 0, ∀ η > 0,
        u t p - (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 -
          (bamlerHn (Module.finrank ℝ E) + δ) * (t - a) - η / (b - t) ≤ 0 := by
      intro δ hδ η hη
      let d_cut : ℝ := min ((b - t) / 2) (η / (2 * (B + 1)))
      have hd_cut : 0 < d_cut := lt_min (half_pos (sub_pos.mpr ht.2)) (by positivity)
      let b' : ℝ := b - d_cut
      have htb' : t ≤ b' := by
        dsimp [b', d_cut]
        linarith [min_le_left ((b - t) / 2) (η / (2 * (B + 1)))]
      have hb'b : b' < b := by dsimp [b']; linarith
      have hab' : a ≤ b' := ht.1.trans htb'
      have hη_big : B + 1 < η / (b - b') := by
        have hbb'_eq : b - b' = d_cut := by dsimp [b']; ring
        rw [hbb'_eq, lt_div_iff₀ hd_cut]
        have h1 : d_cut ≤ η / (2 * (B + 1)) :=
          min_le_right ((b - t) / 2) (η / (2 * (B + 1)))
        have h2 : (B + 1) * d_cut ≤ η / 2 := by
          calc (B + 1) * d_cut ≤ (B + 1) * (η / (2 * (B + 1))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = η / 2 := by field_simp [show B + 1 ≠ 0 by positivity]
        linarith
      let Φ : ℝ × (M × M) → ℝ := fun q =>
        u q.1 q.2 -
          (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2 -
          (bamlerHn (Module.finrank ℝ E) + δ) * (q.1 - a) - η / (b - q.1)
      let K' : Set (ℝ × (M × M)) := Set.Icc a b' ×ˢ (Set.univ : Set (M × M))
      have hK'_comp : IsCompact K' := isCompact_Icc.prod isCompact_univ
      have hK'_ne : K'.Nonempty := ⟨(t, p), ⟨ht.1, htb'⟩, Set.mem_univ p⟩
      have hK'_sub : K' ⊆ Set.Icc a b ×ˢ (Set.univ : Set (M × M)) :=
        Set.prod_mono (Set.Icc_subset_Icc_right hb'b.le) Set.Subset.rfl
      have hΦ_cont : ContinuousOn Φ K' := by
        refine ((hdiff_cont.mono hK'_sub).sub ?_).sub ?_
        · exact ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
        · refine continuousOn_const.div (continuous_const.sub continuous_fst).continuousOn ?_
          intro q hq
          exact sub_ne_zero.mpr (lt_of_le_of_lt hq.1.2 hb'b).ne'
      obtain ⟨q₀, hq₀K, hq₀max⟩ := hK'_comp.exists_isMaxOn hK'_ne hΦ_cont
      have hpt_le : Φ (t, p) ≤ Φ q₀ := hq₀max ⟨⟨ht.1, htb'⟩, Set.mem_univ p⟩
      suffices hnonpos : Φ q₀ ≤ 0 by linarith
      by_contra hpos
      push Not at hpos
      rcases eq_or_lt_of_le hq₀K.1.1 with ha_eq | hlt_a
      · have hPhi_a : Φ q₀ ≤ -η / (b - a) := by
          have ha1 : u a q₀.2 -
              (riemannianEDistOf (I := I) (S.base.metric a) q₀.2.1 q₀.2.2).toReal ^ 2 ≤ 0 :=
            sub_nonpos.mpr (hu_init q₀.2)
          dsimp [Φ]
          rw [← ha_eq, sub_self, mul_zero, sub_zero, neg_div]
          linarith
        have hneg_a : -η / (b - a) < 0 :=
          div_neg_of_neg_of_pos (neg_neg_of_pos hη) (sub_pos.mpr hlt)
        linarith
      rcases eq_or_lt_of_le hq₀K.1.2 with hb'_eq | hlt_b'
      · have hB_q : u b' q₀.2 -
            (riemannianEDistOf (I := I) (S.base.metric b') q₀.2.1 q₀.2.2).toReal ^ 2 ≤ B :=
          hBbound (b', q₀.2) ⟨⟨hab', hb'b.le⟩, Set.mem_univ _⟩
        have hHn_nn : 0 ≤ (bamlerHn (Module.finrank ℝ E) + δ) * (b' - a) := by
          have hhn : 0 ≤ bamlerHn (Module.finrank ℝ E) :=
            (by positivity : (0 : ℝ) ≤ 4 * (Module.finrank ℝ E : ℝ)).trans
              (four_mul_finrank_le_bamlerHn (Module.finrank ℝ E)
                (Nat.succ_le_of_lt (NeZero.pos (Module.finrank ℝ E))))
          exact mul_nonneg (add_nonneg hhn hδ.le) (sub_nonneg.mpr hab')
        have hPhi_b' : Φ q₀ < -1 := by
          dsimp [Φ]
          rw [hb'_eq]
          linarith
        linarith
      · have ht₀_oo : q₀.1 ∈ Set.Ioo a b := ⟨hlt_a, hlt_b'.trans hb'b⟩
        have ht₀_reg : q₀.1 ∈ D.regular := hreg ht₀_oo
        obtain ⟨bar, dt, hbar_sm, hbar_ge, hbar_eq, hbar_dt, hbar_pde⟩ :=
          exists_distSq_upper_barrier S hS ht₀_reg q₀.2.1 q₀.2.2 hδ
        let ψ : ℝ × (M × M) → ℝ := fun q =>
          u q.1 q.2 - bar q.1 q.2 -
            (bamlerHn (Module.finrank ℝ E) + δ) * (q.1 - a) - η / (b - q.1)
        have hK'_nhds' : Set.Ioo a b' ×ˢ (Set.univ : Set (M × M)) ∈ 𝓝 q₀ :=
          (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hlt_a, hlt_b'⟩, Set.mem_univ q₀.2⟩
        have hψ_loc : IsLocalMax ψ q₀ := by
          rw [IsLocalMax, IsMaxFilter]
          filter_upwards [hbar_ge, hK'_nhds'] with q hqb hqoo
          have hqK : q ∈ K' := ⟨⟨hqoo.1.1.le, hqoo.1.2.le⟩, Set.mem_univ _⟩
          have hle_Phi : Φ q ≤ Φ q₀ := hq₀max hqK
          have hψΦ : ψ q ≤ Φ q := by
            dsimp [ψ, Φ]
            linarith
          have hψq₀ : ψ q₀ = Φ q₀ := by
            dsimp [ψ, Φ]
            rw [hbar_eq]
          linarith
        have ht_locMax : IsLocalMax (fun s => ψ (s, q₀.2)) q₀.1 := by
          rw [IsLocalMax, IsMaxFilter]
          have hmem := (continuousAt_id.prodMk continuousAt_const :
            ContinuousAt (fun s : ℝ => (s, q₀.2)) q₀.1).tendsto hψ_loc
          filter_upwards [hmem] with s hs
          exact hs
        have hdt_u : HasDerivAt (fun s => u s q₀.2)
            (laplacianAt (I := I.prod I) (flowG (S.prod S)) q₀.1 (u q₀.1) q₀.2) q₀.1 :=
          hu_eq q₀.1 ht₀_oo q₀.2
        have hdt_lin : HasDerivAt (fun s : ℝ =>
            (bamlerHn (Module.finrank ℝ E) + δ) * (s - a))
            (bamlerHn (Module.finrank ℝ E) + δ) q₀.1 :=
          (((hasDerivAt_id' q₀.1).sub_const a).const_mul
            (bamlerHn (Module.finrank ℝ E) + δ)).congr_deriv (mul_one _)
        have hdt_inv : HasDerivAt (fun s : ℝ => η / (b - s))
            (η / (b - q₀.1) ^ 2) q₀.1 := by
          have hsub : HasDerivAt (fun s : ℝ => b - s) (-1) q₀.1 :=
            ((hasDerivAt_const q₀.1 b).sub (hasDerivAt_id' q₀.1)).congr_deriv (zero_sub 1)
          have hne : b - q₀.1 ≠ 0 := sub_ne_zero.mpr ht₀_oo.2.ne'
          exact ((hasDerivAt_const q₀.1 η).div hsub hne).congr_deriv (by ring)
        have hdt_ψ : HasDerivAt (fun s => ψ (s, q₀.2))
            (laplacianAt (I := I.prod I) (flowG (S.prod S)) q₀.1 (u q₀.1) q₀.2 - dt -
              (bamlerHn (Module.finrank ℝ E) + δ) - η / (b - q₀.1) ^ 2) q₀.1 :=
          ((hdt_u.sub hbar_dt).sub hdt_lin).sub hdt_inv
        have hdt_zero : laplacianAt (I := I.prod I) (flowG (S.prod S)) q₀.1 (u q₀.1) q₀.2 - dt -
            (bamlerHn (Module.finrank ℝ E) + δ) - η / (b - q₀.1) ^ 2 = 0 :=
          ht_locMax.hasDerivAt_eq_zero hdt_ψ
        have hp_locMax : IsLocalMax (fun p : M × M => u q₀.1 p - bar q₀.1 p) q₀.2 := by
          have hψp_loc : IsLocalMax (fun p : M × M => ψ (q₀.1, p)) q₀.2 := by
            rw [IsLocalMax, IsMaxFilter]
            have hmem := (continuousAt_const.prodMk continuousAt_id :
              ContinuousAt (fun p : M × M => (q₀.1, p)) q₀.2).tendsto hψ_loc
            filter_upwards [hmem] with p hp
            exact hp
          rw [IsLocalMax, IsMaxFilter] at hψp_loc ⊢
          filter_upwards [hψp_loc] with p hp
          dsimp [ψ] at hp
          linarith
        have hu_t₀_sm : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (u q₀.1) := by
          have hmap : ContMDiff (I.prod I) (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
              (fun p : M × M => (q₀.1, p)) :=
            contMDiff_const.prodMk contMDiff_id
          exact hu_sm.comp_contMDiff hmap (fun p => ⟨ht₀_oo, Set.mem_univ p⟩)
        have hdiff_sm : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun p : M × M => u q₀.1 p - bar q₀.1 p) :=
          hu_t₀_sm.sub hbar_sm
        have hlap_le : laplacianAt (I := I.prod I) (flowG (S.prod S)) q₀.1
            (fun p => u q₀.1 p - bar q₀.1 p) q₀.2 ≤ 0 :=
          laplacianAt_nonpos_at_spatial_max (I := I.prod I) (flowG (S.prod S)) q₀.1
            hp_locMax hdiff_sm
        have hlap_sub : laplacianAt (I := I.prod I) (flowG (S.prod S)) q₀.1
            (fun p => u q₀.1 p - bar q₀.1 p) q₀.2 =
            laplacianAt (I := I.prod I) (flowG (S.prod S)) q₀.1 (u q₀.1) q₀.2 -
              laplacianAt (I := I.prod I) (flowG (S.prod S)) q₀.1 (bar q₀.1) q₀.2 := by
          exact laplacianAt_sub (I := I.prod I) (flowG (S.prod S)) q₀.1
            (fun y => hu_t₀_sm.mdifferentiable (by simp) y)
            (fun y => hbar_sm.mdifferentiable (by simp) y)
            ((gradientFun_contMDiffAt_one (I := I.prod I) ((flowG (S.prod S)).metric q₀.1)
              (hu_t₀_sm.contMDiffAt.of_le (by decide))).mdifferentiableAt (by simp))
            ((gradientFun_contMDiffAt_one (I := I.prod I) ((flowG (S.prod S)).metric q₀.1)
              (hbar_sm.contMDiffAt.of_le (by decide))).mdifferentiableAt (by simp))
        have hη_pos : 0 < η / (b - q₀.1) ^ 2 := div_pos hη (sq_pos_of_pos (sub_pos.mpr ht₀_oo.2))
        linarith [hlap_le, hlap_sub, hdt_zero, hbar_pde, hη_pos]
    have hbound_δ : ∀ δ > 0,
        u t p ≤ (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 +
          (bamlerHn (Module.finrank ℝ E) + δ) * (t - a) := by
      intro δ hδ
      have hten : Tendsto (fun η : ℝ =>
          u t p - (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 -
            (bamlerHn (Module.finrank ℝ E) + δ) * (t - a) - η / (b - t))
          (𝓝[>] (0 : ℝ))
          (𝓝 (u t p - (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 -
            (bamlerHn (Module.finrank ℝ E) + δ) * (t - a) - 0 / (b - t))) := by
        have hcont_η : Continuous (fun η : ℝ =>
            u t p - (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 -
              (bamlerHn (Module.finrank ℝ E) + δ) * (t - a) - η / (b - t)) := by fun_prop
        exact hcont_η.continuousWithinAt
      have hle0 : u t p - (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 -
          (bamlerHn (Module.finrank ℝ E) + δ) * (t - a) - 0 / (b - t) ≤ 0 :=
        le_of_tendsto hten (eventually_nhdsWithin_of_forall fun η hη => hbound_δ_η δ hδ η hη)
      rw [zero_div, sub_zero] at hle0
      linarith
    have hten_δ : Tendsto (fun δ : ℝ =>
        (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 +
          (bamlerHn (Module.finrank ℝ E) + δ) * (t - a))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 +
          (bamlerHn (Module.finrank ℝ E) + 0) * (t - a))) := by
      have hcont_δ : Continuous (fun δ : ℝ =>
          (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 +
            (bamlerHn (Module.finrank ℝ E) + δ) * (t - a)) := by fun_prop
      exact hcont_δ.continuousWithinAt
    have hle_b := ge_of_tendsto hten_δ (eventually_nhdsWithin_of_forall fun δ hδ => hbound_δ δ hδ)
    simpa only [add_zero] using hle_b
  intro t ht p
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · rw [htb_eq]
    have hmap_p : Continuous (fun s : ℝ => (s, p)) := continuous_id.prodMk continuous_const
    have hmaps_p : Set.MapsTo (fun s : ℝ => (s, p))
        (Set.Icc a b) (Set.Icc a b ×ˢ (Set.univ : Set (M × M))) :=
      fun s hs => ⟨hs, Set.mem_univ p⟩
    have hlim_lhs : Tendsto (fun s : ℝ => u s p) (𝓝[Set.Ico a b] b) (𝓝 (u b p)) :=
      (hu_cont.comp hmap_p.continuousOn hmaps_p).continuousWithinAt ⟨hlt.le, le_rfl⟩
        |>.mono_left (nhdsWithin_mono b Set.Ico_subset_Icc_self)
    have hlim_rhs : Tendsto (fun s : ℝ =>
        (riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2 +
          bamlerHn (Module.finrank ℝ E) * (s - a))
        (𝓝[Set.Ico a b] b)
        (𝓝 ((riemannianEDistOf (I := I) (S.base.metric b) p.1 p.2).toReal ^ 2 +
          bamlerHn (Module.finrank ℝ E) * (b - a))) := by
      have hcd := (hd_cont.comp hmap_p.continuousOn hmaps_p).continuousWithinAt ⟨hlt.le, le_rfl⟩
        |>.mono_left (nhdsWithin_mono b Set.Ico_subset_Icc_self)
      have hlin : Tendsto (fun s : ℝ => bamlerHn (Module.finrank ℝ E) * (s - a))
          (𝓝[Set.Ico a b] b) (𝓝 (bamlerHn (Module.finrank ℝ E) * (b - a))) :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt
      exact hcd.add hlin
    have hne : (𝓝[Set.Ico a b] b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlt.ne]
      exact ⟨hlt.le, le_rfl⟩
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_nhdsWithin_of_forall fun s hs => hIco s hs p)
  · exact hIco t ⟨ht.1, htb⟩ p

end ParabolicComparisonSection

section DischargeHelpers

private lemma integral_cast_measure {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ) :
    @integral X ℝ _ _ m₂
        (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) f =
      @integral X ℝ _ _ m₁ μ f := by
  cases hm; rfl

private lemma lintegral_cast_measure {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (f : X → ℝ≥0∞) :
    @lintegral X m₂
        (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) f =
      @lintegral X m₁ μ f := by
  cases hm; rfl

private lemma isProbabilityMeasure_cast_measure {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (hμ : @IsProbabilityMeasure X m₁ μ) :
    @IsProbabilityMeasure X m₂
      (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) := by
  cases hm; exact hμ

end DischargeHelpers

section BoundarylessCor37

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local instance instMS_Bdry : MeasurableSpace M := borel M
local instance instBS_Bdry : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I 1 M] [CompactSpace M] [ConnectedSpace M] in
private lemma prod_integral_eq_integral_prod_borel
    (g : SmoothRiemannianMetric I M) (f : M × M → ℝ) :
    @integral (M × M) ℝ _ _ (borel (M × M))
        (riemannianVolumeMeasure (I := I.prod I) (M := M × M) (g.prod g)) f =
      ∫ p : M × M, f p
        ∂((riemannianVolumeMeasure (I := I) (M := M) g).prod
          (riemannianVolumeMeasure (I := I) (M := M) g)) := by
  have hbm : @Prod.instMeasurableSpace M M (borel M) (borel M) = borel (M × M) :=
    DifferentialGeometry.Integral.Measure.productBorelEq (M := M) (N := M) I
  have hprod := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_prod
    (I := I) (J := I) (M := M) (N := M) g g
  rw [hprod]
  exact integral_cast_measure hbm
    ((riemannianVolumeMeasure (I := I) (M := M) g).prod
      (riemannianVolumeMeasure (I := I) (M := M) g)) f

omit [I.Boundaryless] in
private lemma variance_volumeDensity_eq_ENNReal_ofReal_integral_prod
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (h₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (h₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {t : ℝ} (ht : t ∈ J) :
    (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
     variance
       (volumeDensityProbabilityMeasure (I := I) S t (v₁ t) (h₁.isProbability t ht))
       (volumeDensityProbabilityMeasure (I := I) S t (v₂ t) (h₂.isProbability t ht))) =
    ENNReal.ofReal
      (@integral (M × M) ℝ _ _ (borel (M × M))
        (riemannianVolumeMeasure (I := I.prod I) (M := M × M)
          ((S.base.metric t).prod (S.base.metric t)))
        (fun p : M × M =>
          (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 *
            (v₁ t p.1 * v₂ t p.2))) := by
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
  have hscH : SecondCountableTopology H := I.secondCountableTopology
  have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μt := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)
  let : IsFiniteMeasure μt :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric t)
  let : SFinite μt := inferInstance
  have hv₁_cont : Continuous (v₁ t) := (h₁.contMDiff t ht).continuous
  have hv₂_cont : Continuous (v₂ t) := (h₂.contMDiff t ht).continuous
  have hf₁ : Measurable (fun y : M => ENNReal.ofReal (v₁ t y)) :=
    ENNReal.measurable_ofReal.comp hv₁_cont.measurable
  have hf₂ : Measurable (fun z : M => ENNReal.ofReal (v₂ t z)) :=
    ENNReal.measurable_ofReal.comp hv₂_cont.measurable
  have hd_cont : Continuous (fun p : M × M =>
      (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2) :=
    (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric t)).pow 2
  have hd_meas : Measurable (fun p : M × M =>
      ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2)) :=
    ENNReal.measurable_ofReal.comp hd_cont.measurable
  have h_dist_eq : ∀ x y : M, dist x y =
      (riemannianEDistOf (I := I) (S.base.metric t) x y).toReal := fun x y => by
    rw [inducedMetricSpace_dist]
  let : IsProbabilityMeasure (volumeDensityMeasure (I := I) S t (v₁ t)) :=
    h₁.isProbability t ht
  let : IsProbabilityMeasure (volumeDensityMeasure (I := I) S t (v₂ t)) :=
    h₂.isProbability t ht
  have hvar :
      variance
          (volumeDensityProbabilityMeasure (I := I) S t (v₁ t) (h₁.isProbability t ht))
          (volumeDensityProbabilityMeasure (I := I) S t (v₂ t) (h₂.isProbability t ht)) =
        ∫⁻ p : M × M,
          ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 *
            (v₁ t p.1 * v₂ t p.2)) ∂(μt.prod μt) := by
    unfold variance volumeDensityProbabilityMeasure volumeDensityMeasure
    simp only [distSqKernel, h_dist_eq]
    change ∫⁻ (x : M), ∫⁻ (y : M),
        ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) x y).toReal ^ 2)
        ∂(μt.withDensity (fun z => ENNReal.ofReal (v₂ t z)))
        ∂(μt.withDensity (fun y => ENNReal.ofReal (v₁ t y))) = _
    have hpm₁ : IsProbabilityMeasure (μt.withDensity (fun y => ENNReal.ofReal (v₁ t y))) :=
      h₁.isProbability t ht
    have hpm₂ : IsProbabilityMeasure (μt.withDensity (fun z => ENNReal.ofReal (v₂ t z))) :=
      h₂.isProbability t ht
    rw [← MeasureTheory.lintegral_prod
        (fun p : M × M =>
          ENNReal.ofReal ((riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2))
        hd_meas.aemeasurable,
      MeasureTheory.prod_withDensity hf₁ hf₂,
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul
        (μ := μt.prod μt)
        (f := fun z : M × M => ENNReal.ofReal (v₁ t z.1) * ENNReal.ofReal (v₂ t z.2))
        ((hf₁.comp measurable_fst).mul (hf₂.comp measurable_snd)) hd_meas]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (h₁.nonneg t ht p.1),
      ← ENNReal.ofReal_mul (mul_nonneg (h₁.nonneg t ht p.1) (h₂.nonneg t ht p.2))]
    congr 1; ring
  rw [hvar]
  have hint_prod : Integrable (fun p : M × M =>
      (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 *
        (v₁ t p.1 * v₂ t p.2)) (μt.prod μt) := by
    have hcont_f : Continuous (fun p : M × M =>
        (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 *
          (v₁ t p.1 * v₂ t p.2)) :=
      hd_cont.mul ((hv₁_cont.comp continuous_fst).mul (hv₂_cont.comp continuous_snd))
    exact hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn_prod : ∀ p : M × M, 0 ≤
      (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 *
        (v₁ t p.1 * v₂ t p.2) := fun p =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (h₁.nonneg t ht p.1) (h₂.nonneg t ht p.2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Filter.Eventually.of_forall hnn_prod),
    ← prod_integral_eq_integral_prod_borel (S.base.metric t)]

private lemma isConjHeatDensityOn_prod
    [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (hv₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (hv₂ : IsConjHeatDensityOn (I := I) S J v₂) :
    IsConjHeatDensityOn (I := I.prod I) (M := M × M) (S.prod S) J
      (fun t p => v₁ t p.1 * v₂ t p.2) where
  subset_carrier := hv₁.subset_carrier
  ordConnected := hv₁.ordConnected
  jointSmooth := by
    have hmap₁ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × (M × M) => (q.1, q.2.1)) :=
      contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
    have hmap₂ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod I)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × (M × M) => (q.1, q.2.2)) :=
      contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
    have hm₁ : Set.MapsTo (fun q : ℝ × (M × M) => (q.1, q.2.1))
        (J ×ˢ Set.univ) (J ×ˢ Set.univ) := fun q hq => ⟨hq.1, Set.mem_univ _⟩
    have hm₂ : Set.MapsTo (fun q : ℝ × (M × M) => (q.1, q.2.2))
        (J ×ˢ Set.univ) (J ×ˢ Set.univ) := fun q hq => ⟨hq.1, Set.mem_univ _⟩
    exact (hv₁.jointSmooth.comp hmap₁.contMDiffOn hm₁).mul
      (hv₂.jointSmooth.comp hmap₂.contMDiffOn hm₂)
  contMDiff t ht :=
    ((hv₁.contMDiff t ht).comp contMDiff_fst).mul ((hv₂.contMDiff t ht).comp contMDiff_snd)
  nonneg t ht p := mul_nonneg (hv₁.nonneg t ht p.1) (hv₂.nonneg t ht p.2)
  equation t ht p := by
    have h1 := hv₁.equation t ht p.1
    have h2 := hv₂.equation t ht p.2
    have hmul := h1.mul h2
    have hslice : ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : M × M => v₁ t q.1 * v₂ t q.2) :=
      ((hv₁.contMDiff t ht).comp contMDiff_fst).mul ((hv₂.contMDiff t ht).comp contMDiff_snd)
    have hsplit : laplacianAt (I := I.prod I) (flowG (S.prod S)) t
        (fun q : M × M => v₁ t q.1 * v₂ t q.2) p =
        laplacianAt (I := I) (flowG S) t (fun y => v₁ t y * v₂ t p.2) p.1 +
          laplacianAt (I := I) (flowG S) t (fun z => v₁ t p.1 * v₂ t z) p.2 := by
      unfold laplacianAt
      exact laplacian_prod_eq_add_of_contMDiffOn (S.base.metric t) (S.base.metric t)
        isOpen_univ hslice.contMDiffOn (Set.mem_univ p)
    have hl1 : laplacianAt (I := I) (flowG S) t (fun y => v₁ t y * v₂ t p.2) p.1 =
        v₂ t p.2 * laplacianAt (I := I) (flowG S) t (v₁ t) p.1 := by
      unfold laplacianAt
      have heqf : (fun y => v₁ t y * v₂ t p.2) = (v₂ t p.2) • (v₁ t) := by
        ext y; simp [smul_eq_mul, mul_comm]
      rw [heqf]
      exact laplacian_const_smul (leviCivitaConnection (S.base.metric t)) (S.base.metric t)
        (v₂ t p.2) (fun y => (hv₁.contMDiff t ht).mdifferentiable (by simp) y)
        ((gradientFun_contMDiffAt_one (S.base.metric t)
          ((hv₁.contMDiff t ht).contMDiffAt.of_le (by decide))).mdifferentiableAt (by simp))
    have hl2 : laplacianAt (I := I) (flowG S) t (fun z => v₁ t p.1 * v₂ t z) p.2 =
        v₁ t p.1 * laplacianAt (I := I) (flowG S) t (v₂ t) p.2 := by
      unfold laplacianAt
      have heqf : (fun z => v₁ t p.1 * v₂ t z) = (v₁ t p.1) • (v₂ t) := rfl
      rw [heqf]
      exact laplacian_const_smul (leviCivitaConnection (S.base.metric t)) (S.base.metric t)
        (v₁ t p.1) (fun z => (hv₂.contMDiff t ht).mdifferentiable (by simp) z)
        ((gradientFun_contMDiffAt_one (S.base.metric t)
          ((hv₂.contMDiff t ht).contMDiffAt.of_le (by decide))).mdifferentiableAt (by simp))
    have hscal : (S.prod S).scalar t p = S.scalar t p.1 + S.scalar t p.2 :=
      metricScalarAt_productMetric (S.family.metric t) (S.family.metric t) p
    refine hmul.congr_deriv ?_
    rw [hsplit, hl1, hl2, hscal]
    ring
  isProbability t ht := by
    have hscH : SecondCountableTopology H := I.secondCountableTopology
    have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    have hbm : @Prod.instMeasurableSpace M M (borel M) (borel M) = borel (M × M) :=
      DifferentialGeometry.Integral.Measure.productBorelEq (M := M) (N := M) I
    have hprod := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_prod
      (I := I) (J := I) (M := M) (N := M) (S.base.metric t) (S.base.metric t)
    let μt := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)
    let : IsFiniteMeasure μt :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) (S.base.metric t)
    let : SFinite μt := inferInstance
    have hf₁ : Measurable (fun y : M => ENNReal.ofReal (v₁ t y)) :=
      ENNReal.measurable_ofReal.comp (hv₁.contMDiff t ht).continuous.measurable
    have hf₂ : Measurable (fun z : M => ENNReal.ofReal (v₂ t z)) :=
      ENNReal.measurable_ofReal.comp (hv₂.contMDiff t ht).continuous.measurable
    let : IsProbabilityMeasure (μt.withDensity (fun y => ENNReal.ofReal (v₁ t y))) :=
      hv₁.isProbability t ht
    let : IsProbabilityMeasure (μt.withDensity (fun z => ENNReal.ofReal (v₂ t z))) :=
      hv₂.isProbability t ht
    have hprob_prod : @IsProbabilityMeasure (M × M)
        (@Prod.instMeasurableSpace M M (borel M) (borel M))
        ((μt.withDensity (fun y => ENNReal.ofReal (v₁ t y))).prod
          (μt.withDensity (fun z => ENNReal.ofReal (v₂ t z)))) := inferInstance
    rw [MeasureTheory.prod_withDensity hf₁ hf₂] at hprob_prod
    have hd_eq : (fun p : M × M => ENNReal.ofReal (v₁ t p.1) * ENNReal.ofReal (v₂ t p.2)) =
        (fun p : M × M => ENNReal.ofReal (v₁ t p.1 * v₂ t p.2)) := by
      ext p; rw [← ENNReal.ofReal_mul (hv₁.nonneg t ht p.1)]
    rw [hd_eq] at hprob_prod
    have hcast := isProbabilityMeasure_cast_measure hbm _ hprob_prod
    have hwd : volumeDensityMeasure (I := I.prod I) (M := M × M) (S.prod S) t
        (fun p : M × M => v₁ t p.1 * v₂ t p.2) =
        cast (congrArg (fun m : MeasurableSpace (M × M) => @Measure (M × M) m) hbm)
          ((μt.prod μt).withDensity (fun p : M × M => ENNReal.ofReal (v₁ t p.1 * v₂ t p.2))) := by
      unfold volumeDensityMeasure
      change @Measure.withDensity (M × M) (borel (M × M))
          (riemannianVolumeMeasure (I := I.prod I) (M := M × M)
            ((S.base.metric t).prod (S.base.metric t)))
          (fun p : M × M => ENNReal.ofReal (v₁ t p.1 * v₂ t p.2)) = _
      rw [hprod, DifferentialGeometry.Geometry.Measure.cast_measure_withDensity hbm]
    rw [hwd]
    exact hcast

omit [CompleteSpace E] [IsManifold I 1 M] in
private lemma smooth_oneLipschitz_distSq_approx_prod
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀ : M × M → ℝ, ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ u₀ ∧
      (∀ p : M × M, u₀ p ≤ (riemannianEDistOf (I := I) g p.1 p.2).toReal ^ 2) ∧
      (∀ p : M × M, (riemannianEDistOf (I := I) g p.1 p.2).toReal ^ 2 - δ ≤ u₀ p) := by
  have hd_cont : Continuous (fun p : M × M => (riemannianEDistOf (I := I) g p.1 p.2).toReal) :=
    continuous_riemannianEDistOf_toReal (I := I) g
  obtain ⟨D₀, hD₀⟩ := (isCompact_univ.prod isCompact_univ).exists_bound_of_continuousOn
    hd_cont.continuousOn
  let Diam : ℝ := max D₀ 1
  have hDiam0 : 0 < Diam := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  have hDiam_le : ∀ p : M × M, (riemannianEDistOf (I := I) g p.1 p.2).toReal ≤ Diam := by
    intro p
    have h1 := hD₀ p (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at h1
    exact h1.trans (le_max_left D₀ 1)
  have hcont_err : Continuous (fun ε : ℝ => 8 * ε * Diam + 8 * ε ^ 2) := by fun_prop
  have hε_ev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), 8 * ε * Diam + 8 * ε ^ 2 ≤ δ := by
    refine hcont_err.continuousAt.eventually (eventually_le_nhds ?_)
    simpa using hδ
  obtain ⟨ε, hε_small, hε_pos⟩ :=
    (hε_ev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε) |>.exists
  let : MetricSpace (M × M) := inducedMetricSpace (I := I.prod I) (g.prod g)
  have hg_nn : ∀ (z : M) (w : TangentSpace I z), 0 ≤ g.inner z w w := fun z w => by
    by_cases hw : w = 0
    · subst hw; simp
    · exact (g.pos z w hw).le
  have hfst_le : ∀ p q : M × M,
      (riemannianEDistOf (I := I) g p.1 q.1).toReal ≤
        (riemannianEDistOf (I := I.prod I) (g.prod g) p q).toReal := by
    intro p q
    have hed : riemannianEDistOf (I := I) g p.1 q.1 ≤
        ENNReal.ofReal 1 * riemannianEDistOf (I := I.prod I) (g.prod g) p q := by
      refine edist_le_mul_edist_of_mfderiv_norm_le (I := I.prod I) (J := I)
        (g := g.prod g) (h := g) (f := (Prod.fst : M × M → M))
        contMDiff_fst zero_le_one (fun z v => ?_) p q
      rw [mfderiv_fst, one_mul, SmoothRiemannianMetric.prod_inner]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (hg_nn z.2 v.2))
    rw [ENNReal.ofReal_one, one_mul] at hed
    exact ENNReal.toReal_mono (riemannianEDistOf_ne_top (g.prod g) p q) hed
  have hsnd_le : ∀ p q : M × M,
      (riemannianEDistOf (I := I) g p.2 q.2).toReal ≤
        (riemannianEDistOf (I := I.prod I) (g.prod g) p q).toReal := by
    intro p q
    have hed : riemannianEDistOf (I := I) g p.2 q.2 ≤
        ENNReal.ofReal 1 * riemannianEDistOf (I := I.prod I) (g.prod g) p q := by
      refine edist_le_mul_edist_of_mfderiv_norm_le (I := I.prod I) (J := I)
        (g := g.prod g) (h := g) (f := (Prod.snd : M × M → M))
        contMDiff_snd zero_le_one (fun z v => ?_) p q
      rw [mfderiv_snd, one_mul, SmoothRiemannianMetric.prod_inner]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hg_nn z.1 v.1))
    rw [ENNReal.ofReal_one, one_mul] at hed
    exact ENNReal.toReal_mono (riemannianEDistOf_ne_top (g.prod g) p q) hed
  let f : @BoundedOneLipschitz (M × M)
      (inducedMetricSpace (I := I.prod I) (g.prod g)).toPseudoMetricSpace :=
    { toFun := fun p => (riemannianEDistOf (I := I) g p.1 p.2).toReal / 2
      lipschitz := by
        refine LipschitzWith.of_dist_le_mul fun p q => ?_
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, inducedMetricSpace_dist]
        let : MetricSpace M := inducedMetricSpace (I := I) g
        have htri : |dist p.1 p.2 - dist q.1 q.2| ≤ dist p.1 q.1 + dist q.2 p.2 := by
          have h1 : dist p.1 p.2 ≤ dist p.1 q.1 + dist q.1 q.2 + dist q.2 p.2 :=
            (dist_triangle4 p.1 q.1 q.2 p.2)
          have h2 : dist q.1 q.2 ≤ dist q.1 p.1 + dist p.1 p.2 + dist p.2 q.2 :=
            (dist_triangle4 q.1 p.1 p.2 q.2)
          rw [dist_comm q.1 p.1, dist_comm p.2 q.2] at h2
          rw [abs_le]
          constructor <;> linarith
        simp only [inducedMetricSpace_dist] at htri
        have hp1 := hfst_le p q
        have hp2 := hsnd_le q p
        rw [riemannianEDistOf_comm (g.prod g) q p] at hp2
        have hsub : |(riemannianEDistOf (I := I) g p.1 p.2).toReal / 2 -
            (riemannianEDistOf (I := I) g q.1 q.2).toReal / 2| =
            |(riemannianEDistOf (I := I) g p.1 p.2).toReal -
              (riemannianEDistOf (I := I) g q.1 q.2).toReal| / 2 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      bound := ⟨Diam, hDiam0.le, fun p => by
        rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))]
        linarith [hDiam_le p]⟩ }
  obtain ⟨F, hF_sm, hF_approx, _⟩ :=
    exists_contMDiff_oneLipschitz_approx (I := I.prod I) (M := M × M) (g.prod g) f hε_pos
  let C : ℝ := 4 * ε * Diam + 4 * ε ^ 2
  refine ⟨fun p => (2 * F p) ^ 2 - C, ?_, ?_, ?_⟩
  · exact ((contMDiff_const.mul hF_sm).pow 2).sub contMDiff_const
  · intro p
    set d : ℝ := (riemannianEDistOf (I := I) g p.1 p.2).toReal
    have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
    have hd_le : d ≤ Diam := hDiam_le p
    have hdiff : |2 * F p - d| ≤ 2 * ε := by
      have h1 := hF_approx p
      change |F p - d / 2| ≤ ε at h1
      have heq : 2 * F p - d = 2 * (F p - d / 2) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hupper : |2 * F p| ≤ d + 2 * ε := by
      have h1 : |2 * F p| - |d| ≤ |2 * F p - d| := abs_sub_abs_le_abs_sub _ _
      rw [abs_of_nonneg hd_nn] at h1
      linarith
    have hsq : (2 * F p) ^ 2 ≤ (d + 2 * ε) ^ 2 := by
      rw [← sq_abs (2 * F p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hupper 2
    have hC_ge : (d + 2 * ε) ^ 2 ≤ d ^ 2 + C := by
      dsimp [C]
      nlinarith [hε_pos.le, hd_le]
    linarith
  · intro p
    set d : ℝ := (riemannianEDistOf (I := I) g p.1 p.2).toReal
    have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
    have hd_le : d ≤ Diam := hDiam_le p
    have hdiff : |2 * F p - d| ≤ 2 * ε := by
      have h1 := hF_approx p
      change |F p - d / 2| ≤ ε at h1
      have heq : 2 * F p - d = 2 * (F p - d / 2) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hupper : |2 * F p| ≤ d + 2 * ε := by
      have h1 : |2 * F p| - |d| ≤ |2 * F p - d| := abs_sub_abs_le_abs_sub _ _
      rw [abs_of_nonneg hd_nn] at h1
      linarith
    have hprod_le : |(2 * F p) ^ 2 - d ^ 2| ≤ 4 * ε * Diam + 4 * ε ^ 2 := by
      have hfac : (2 * F p) ^ 2 - d ^ 2 = (2 * F p - d) * (2 * F p + d) := by ring
      rw [hfac, abs_mul]
      have hsum : |2 * F p + d| ≤ 2 * Diam + 2 * ε := by
        calc |2 * F p + d| ≤ |2 * F p| + |d| := abs_add_le _ _
          _ ≤ (d + 2 * ε) + d := by rw [abs_of_nonneg hd_nn]; linarith
          _ ≤ 2 * Diam + 2 * ε := by linarith
      calc |2 * F p - d| * |2 * F p + d| ≤ (2 * ε) * (2 * Diam + 2 * ε) :=
            mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
        _ = 4 * ε * Diam + 4 * ε ^ 2 := by ring
    have hlow : d ^ 2 - (4 * ε * Diam + 4 * ε ^ 2) ≤ (2 * F p) ^ 2 := by
      linarith [(abs_le.mp hprod_le).1]
    have herr : 2 * C ≤ δ := by
      dsimp [C]; linarith
    linarith

private lemma continuousOn_variance_integral_prod
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (hv₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (hv₂ : IsConjHeatDensityOn (I := I) S J v₂)
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (hJ : Set.Icc t₁ t₂ ⊆ J)
    (hcar : Set.Icc t₁ t₂ ⊆ D.carrier) (hreg : Set.Ioo t₁ t₂ ⊆ D.regular) :
    ContinuousOn (fun t : ℝ =>
      @integral (M × M) ℝ _ _ (borel (M × M))
        (riemannianVolumeMeasure (I := I.prod I) (M := M × M)
          ((S.base.metric t).prod (S.base.metric t)))
        (fun p : M × M =>
          (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 *
            (v₁ t p.1 * v₂ t p.2))) (Set.Icc t₁ t₂) := by
  have hS_prod : IsSolutionOn (I := I.prod I) (S.prod S) := isSolutionOn_prod S hS S hS
  obtain ⟨K, hK0, hric0⟩ := exists_tensor_quadratic_bound_on_compact
    (I := I.prod I) (M := M × M) (S.prod S).base.metric (fun t y => (S.prod S).ricci t y)
    isCompact_Icc isCompact_univ
    (hS_prod.smoothMetric.metricTensor_cont.mono hcar)
    (hS_prod.ricciCont.mono hcar)
  have hderiv : ∀ r ∈ Set.Icc t₁ t₂, ∀ x : M × M, ∀ v : TangentSpace (I.prod I) x,
      ∃ d : ℝ, HasDerivWithinAt
          (fun u => ((S.prod S).base.metric u).inner x v v) d (Set.Icc t₁ t₂) r ∧
        |d| ≤ (2 * K) * ((S.prod S).base.metric r).inner x v v := by
    intro r hr x v
    refine ⟨-2 * ricciTensor ((S.prod S).base.metric r) x v v,
      metricPDE_Icc (S.prod S) hS_prod hcar hreg r hr x v v, ?_⟩
    have hquad : tensorQuadraticForm ((S.prod S).ricci r x) v =
        ricciTensor ((S.prod S).base.metric r) x v v := by
      simp only [tensorQuadraticForm, SolutionOn.ricci, SolutionFamily.ricci_apply,
        SolutionFamily.ricciAt]
      convert metricRicciAt_apply_eq_ricciTensor ((S.prod S).base.metric r) x v v using 2
      ext k
      fin_cases k <;> rfl
    rw [neg_mul, abs_neg, ← hquad]
    have h1 := hric0 r hr x (Set.mem_univ x) v
    calc |2 * tensorQuadraticForm ((S.prod S).ricci r x) v|
        = 2 * |tensorQuadraticForm ((S.prod S).ricci r x) v| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (K * ((S.prod S).base.metric r).inner x v v) := by linarith
      _ = (2 * K) * ((S.prod S).base.metric r).inner x v v := by ring
  have hinner_bd : ∀ s t₀ : ℝ, s ∈ Set.Icc t₁ t₂ → t₀ ∈ Set.Icc t₁ t₂ →
      ∀ x : M × M, ∀ v : TangentSpace (I.prod I) x,
        ((S.prod S).base.metric s).inner x v v ≤
          Real.exp ((2 * K) * |s - t₀|) * ((S.prod S).base.metric t₀).inner x v v := by
    intro s t₀ hs ht₀ x v
    exact inner_le_exp_mul_inner_of_abs_deriv_le (I := I.prod I)
      (fun r => (S.prod S).base.metric r) x v (fun r hr => hderiv r hr x v) hs ht₀
  have hf_cont : ContinuousOn (fun q : ℝ × (M × M) =>
      (riemannianEDistOf (I := I) (S.base.metric q.1) q.2.1 q.2.2).toReal ^ 2 *
        (v₁ q.1 q.2.1 * v₂ q.1 q.2.2))
      (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set (M × M))) := by
    have hd_cont := (riemannianEDistOf_toReal_continuousOn_flow S hS hlt.le hcar hreg).pow 2
    have hmap₁ : Continuous (fun q : ℝ × (M × M) => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hmap₂ : Continuous (fun q : ℝ × (M × M) => (q.1, q.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hm₁ : Set.MapsTo (fun q : ℝ × (M × M) => (q.1, q.2.1))
        (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set (M × M))) (J ×ˢ Set.univ) :=
      fun q hq => ⟨hJ hq.1, Set.mem_univ _⟩
    have hm₂ : Set.MapsTo (fun q : ℝ × (M × M) => (q.1, q.2.2))
        (Set.Icc t₁ t₂ ×ˢ (Set.univ : Set (M × M))) (J ×ˢ Set.univ) :=
      fun q hq => ⟨hJ hq.1, Set.mem_univ _⟩
    have hv₁c := hv₁.jointSmooth.continuousOn.comp hmap₁.continuousOn hm₁
    have hv₂c := hv₂.jointSmooth.continuousOn.comp hmap₂.continuousOn hm₂
    exact hd_cont.mul (hv₁c.mul hv₂c)
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  let g_prod := fun s => (S.prod S).base.metric s
  let f_prod : ℝ → M × M → ℝ := fun s p =>
    (riemannianEDistOf (I := I) (S.base.metric s) p.1 p.2).toReal ^ 2 *
      (v₁ s p.1 * v₂ s p.2)
  have hf_t₀_cont : Continuous (f_prod t₀) :=
    hf_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun p => ⟨ht₀, Set.mem_univ p⟩)
  have hf_t₀_nn : ∀ p : M × M, 0 ≤ f_prod t₀ p := fun p =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hv₁.nonneg t₀ (hJ ht₀) p.1)
      (hv₂.nonneg t₀ (hJ ht₀) p.2))
  let : MeasurableSpace (M × M) := borel (M × M)
  let : BorelSpace (M × M) := ⟨rfl⟩
  let μt₀ := riemannianVolumeMeasure (I := I.prod I) (M := M × M) (g_prod t₀)
  let : IsFiniteMeasure μt₀ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I.prod I) (M := M × M)
      (g_prod t₀)
  let It₀ : ℝ := ∫ p : M × M, f_prod t₀ p ∂μt₀
  have hIt₀_nn : 0 ≤ It₀ := integral_nonneg hf_t₀_nn
  let volt₀ : ℝ := μt₀.real Set.univ
  have hvolt₀_nn : 0 ≤ volt₀ := ENNReal.toReal_nonneg
  let n2 : ℕ := Module.finrank ℝ (E × E)
  have hcont_err : Continuous (fun δ : ℝ =>
      (Real.sqrt (Real.exp ((2 * K) * δ) ^ n2) - 1) *
        Real.sqrt (Real.exp ((2 * K) * δ) ^ n2) * It₀) := by fun_prop
  have hδ_ev : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ),
      (Real.sqrt (Real.exp ((2 * K) * δ) ^ n2) - 1) *
        Real.sqrt (Real.exp ((2 * K) * δ) ^ n2) * It₀ < ε / 2 := by
    refine hcont_err.continuousAt.eventually (eventually_lt_nhds ?_)
    simp [half_pos hε]
  obtain ⟨δ, hδ_small, hδ_pos⟩ :=
    (hδ_ev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ) |>.exists
  let Q₀ : ℝ := Real.exp ((2 * K) * δ)
  have hQ₀_ge1 : 1 ≤ Q₀ := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg (mul_nonneg (by norm_num) hK0) hδ_pos.le
  let Cvol : ℝ := Real.sqrt (Q₀ ^ n2)
  have hCvol0 : 0 < Cvol := Real.sqrt_pos.mpr (pow_pos (Real.exp_pos _) _)
  let η : ℝ := ε / (2 * (Cvol * (volt₀ + 1)))
  have hη : 0 < η := by positivity
  have hunif : ∀ᶠ s in 𝓝[Set.Icc t₁ t₂] t₀, ∀ p : M × M, |f_prod s p - f_prod t₀ p| < η := by
    have hcov : ∀ p : M × M, ∃ U : Set ℝ, ∃ V : Set (M × M), IsOpen U ∧ IsOpen V ∧
        t₀ ∈ U ∧ p ∈ V ∧ ∀ s ∈ U, s ∈ Set.Icc t₁ t₂ → ∀ q ∈ V, |f_prod s q - f_prod t₀ q| < η := by
      intro p
      have hcw := hf_cont (t₀, p) ⟨ht₀, Set.mem_univ p⟩
      have hev1 : ∀ᶠ q : ℝ × (M × M) in 𝓝[Set.Icc t₁ t₂ ×ˢ (Set.univ : Set (M × M))] (t₀, p),
          |f_prod q.1 q.2 - f_prod t₀ p| < η / 2 :=
        hcw (Metric.ball_mem_nhds (f_prod t₀ p) (half_pos hη))
      have hca := hf_t₀_cont.continuousAt (x := p)
      have hev2 : {q : M × M | |f_prod t₀ q - f_prod t₀ p| < η / 2} ∈ 𝓝 p :=
        hca (Metric.ball_mem_nhds (f_prod t₀ p) (half_pos hη))
      change {q : ℝ × (M × M) | |f_prod q.1 q.2 - f_prod t₀ p| < η / 2} ∈
          𝓝[Set.Icc t₁ t₂ ×ˢ (Set.univ : Set (M × M))] (t₀, p) at hev1
      rw [mem_nhdsWithin] at hev1
      obtain ⟨W₁, hW₁o, hW₁mem, hW₁sub⟩ := hev1
      obtain ⟨U, V₁, hUo, hV₁o, ht₀U, hpV₁, hUV₁⟩ := isOpen_prod_iff.mp hW₁o t₀ p hW₁mem
      obtain ⟨V₂, hV₂sub, hV₂o, hpV₂⟩ := mem_nhds_iff.mp hev2
      refine ⟨U, V₁ ∩ V₂, hUo, hV₁o.inter hV₂o, ht₀U, ⟨hpV₁, hpV₂⟩, fun s hsU hsIcc q hqV => ?_⟩
      have h1 := hW₁sub (a := (s, q)) ⟨hUV₁ ⟨hsU, hqV.1⟩, hsIcc, Set.mem_univ q⟩
      have h2 := hV₂sub hqV.2
      change |f_prod s q - f_prod t₀ p| < η / 2 at h1
      change |f_prod t₀ q - f_prod t₀ p| < η / 2 at h2
      have htri : |f_prod s q - f_prod t₀ q| ≤
          |f_prod s q - f_prod t₀ p| + |f_prod t₀ q - f_prod t₀ p| := by
        rw [abs_sub_comm (f_prod t₀ q) (f_prod t₀ p)]; exact abs_sub_le _ _ _
      linarith
    choose Uy Vy hUo hVo ht₀U hpV hbound using hcov
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover Vy hVo
      (fun p _ => Set.mem_iUnion.mpr ⟨p, hpV p⟩)
    let U₀ : Set ℝ := ⋂ p ∈ F, Uy p
    have hU₀_open : IsOpen U₀ := isOpen_biInter_finset fun p _ => hUo p
    have ht₀U₀ : t₀ ∈ U₀ := Set.mem_iInter₂.mpr fun p _ => ht₀U p
    filter_upwards [nhdsWithin_le_nhds (hU₀_open.mem_nhds ht₀U₀),
      self_mem_nhdsWithin] with s hsU₀ hsIcc p
    have hpU := hF (Set.mem_univ p)
    simp only [Set.mem_iUnion, exists_prop] at hpU
    obtain ⟨p₀, hp₀F, hpV₀⟩ := hpU
    exact hbound p₀ s (Set.mem_iInter₂.mp hsU₀ p₀ hp₀F) hsIcc p hpV₀
  have hball_t₀ : ∀ᶠ s in 𝓝[Set.Icc t₁ t₂] t₀, |s - t₀| < δ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ_pos)] with s hs
    simpa only [Metric.mem_ball, Real.dist_eq] using hs
  filter_upwards [self_mem_nhdsWithin, hunif, hball_t₀] with s hs_mem hs_unif hs_ball
  rw [Real.dist_eq]
  let μs := riemannianVolumeMeasure (I := I.prod I) (M := M × M) (g_prod s)
  let : IsFiniteMeasure μs :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I.prod I) (M := M × M) (g_prod s)
  have hg_prod_nn : ∀ (r : ℝ) (x : M × M) (v : TangentSpace (I.prod I) x),
      0 ≤ (g_prod r).inner x v v := fun r x v => by
    by_cases hv : v = 0
    · subst hv; simp
    · exact ((g_prod r).pos x v hv).le
  have hgs_le : ∀ x : M × M, ∀ v : TangentSpace (I.prod I) x,
      (g_prod s).inner x v v ≤ Q₀ * (g_prod t₀).inner x v v := by
    intro x v
    have h1 := hinner_bd s t₀ hs_mem ht₀ x v
    have hexp_le : Real.exp ((2 * K) * |s - t₀|) ≤ Q₀ := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hs_ball.le (mul_nonneg (by norm_num) hK0)
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_le (hg_prod_nn t₀ x v))
  have hgt₀_le : ∀ x : M × M, ∀ v : TangentSpace (I.prod I) x,
      (g_prod t₀).inner x v v ≤ Q₀ * (g_prod s).inner x v v := by
    intro x v
    have h1 := hinner_bd t₀ s ht₀ hs_mem x v
    have hexp_le : Real.exp ((2 * K) * |t₀ - s|) ≤ Q₀ := by
      apply Real.exp_le_exp.mpr
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hs_ball.le (mul_nonneg (by norm_num) hK0)
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_le (hg_prod_nn s x v))
  have hvol_s : μs.real Set.univ ≤ Cvol * volt₀ := by
    have hle := integral_le_mul_integral_of_inner_le (I := I.prod I) (M := M × M)
      (g_prod s) (g_prod t₀) (by positivity : 0 < Q₀) hgs_le
      (fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one)
    simpa only [μs, μt₀, integral_const, smul_eq_mul, mul_one, Cvol, volt₀, n2] using hle
  have hf_s_cont : Continuous (f_prod s) :=
    hf_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun p => ⟨hs_mem, Set.mem_univ p⟩)
  have h1 : |∫ p, (f_prod s p - f_prod t₀ p) ∂μs| ≤ ε / 2 := by
    have hint_d : Integrable (fun p => f_prod s p - f_prod t₀ p) μs :=
      (hf_s_cont.sub hf_t₀_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |∫ p, (f_prod s p - f_prod t₀ p) ∂μs|
        ≤ ∫ p, |f_prod s p - f_prod t₀ p| ∂μs := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _p, η ∂μs := by
          refine integral_mono hint_d.abs (integrable_const _) fun p => (hs_unif p).le
      _ = η * μs.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ η * (Cvol * volt₀) := mul_le_mul_of_nonneg_left hvol_s hη.le
      _ ≤ η * (Cvol * (volt₀ + 1)) := by gcongr; linarith
      _ = ε / 2 := by simp only [η]; field_simp [hCvol0.ne']
  have h2 : |∫ p, f_prod t₀ p ∂μs - ∫ p, f_prod t₀ p ∂μt₀| < ε / 2 := by
    have hsub := abs_integral_sub_le_of_inner_le (I := I.prod I) (M := M × M)
      (g_prod s) (g_prod t₀) hQ₀_ge1 hgs_le hgt₀_le (f_prod t₀) hf_t₀_cont hf_t₀_nn
    have heq_rhs : (Real.sqrt (Q₀ ^ n2) - 1) * Real.sqrt (Q₀ ^ n2) *
        ∫ p, f_prod t₀ p ∂μt₀ =
        (Real.sqrt (Real.exp ((2 * K) * δ) ^ n2) - 1) *
          Real.sqrt (Real.exp ((2 * K) * δ) ^ n2) * It₀ := rfl
    rw [heq_rhs] at hsub
    exact lt_of_le_of_lt hsub hδ_small
  have hint_s : Integrable (f_prod s) μs :=
    hf_s_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_t₀s : Integrable (f_prod t₀) μs :=
    hf_t₀_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ p, f_prod s p ∂μs) - ∫ p, f_prod t₀ p ∂μt₀ =
      (∫ p, (f_prod s p - f_prod t₀ p) ∂μs) +
        ((∫ p, f_prod t₀ p ∂μs) - ∫ p, f_prod t₀ p ∂μt₀) := by
    rw [integral_sub hint_s hint_t₀s]
    ring
  change |(∫ p, f_prod s p ∂μs) - ∫ p, f_prod t₀ p ∂μt₀| < ε
  rw [hsplit]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

private lemma bamEntropy_cor3_7_boundaryless :
    BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS J hJ v₁ v₂ h₁ h₂ t₁ ht₁ t₂ ht₂ hle
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    rw [variance_eq_zero_of_subsingleton (S.base.metric t₁)]
    exact zero_le
  have : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_self_add
  have hJ_Icc : Set.Icc t₁ t₂ ⊆ J := h₁.ordConnected.out ht₁ ht₂
  have hcar : Set.Icc t₁ t₂ ⊆ D.carrier := hJ_Icc.trans hJ
  have hreg : Set.Ioo t₁ t₂ ⊆ D.regular := by
    rw [hD.regular_eq]
    exact fun q hq => interior_mono hcar (by rwa [interior_Icc])
  let F_var : ℝ → ℝ := fun t =>
    @integral (M × M) ℝ _ _ (borel (M × M))
      (riemannianVolumeMeasure (I := I.prod I) (M := M × M)
        ((S.base.metric t).prod (S.base.metric t)))
      (fun p : M × M =>
        (riemannianEDistOf (I := I) (S.base.metric t) p.1 p.2).toReal ^ 2 *
          (v₁ t p.1 * v₂ t p.2))
  have hF_cont : ContinuousOn F_var (Set.Icc t₁ t₂) :=
    continuousOn_variance_integral_prod S hS h₁ h₂ hlt hJ_Icc hcar hreg
  have hS_prod : IsSolutionOn (I := I.prod I) (S.prod S) := isSolutionOn_prod S hS S hS
  have hv_prod : IsConjHeatDensityOn (I := I.prod I) (M := M × M) (S.prod S) J
      (fun t p => v₁ t p.1 * v₂ t p.2) :=
    isConjHeatDensityOn_prod S h₁ h₂
  have hIoo_ineq : ∀ a b : ℝ, t₁ < a → a < b → b < t₂ →
      F_var a ≤ F_var b + bamlerHn (Module.finrank ℝ E) * (b - a) := by
    intro a b hta hab hbt
    have hab_Icc_reg : Set.Icc a b ⊆ D.regular := fun s hs =>
      hreg ⟨lt_of_lt_of_le hta hs.1, lt_of_le_of_lt hs.2 hbt⟩
    have hab_Ioo_reg : Set.Ioo a b ⊆ D.regular := Set.Ioo_subset_Icc_self.trans hab_Icc_reg
    have hab_Icc_car : Set.Icc a b ⊆ D.carrier := hab_Icc_reg.trans D.regular_subset
    have hab_Icc_J : Set.Icc a b ⊆ J := fun s hs =>
      hJ_Icc ⟨hta.le.trans hs.1, hs.2.trans hbt.le⟩
    have hδ_ineq : ∀ δ : ℝ, 0 < δ →
        F_var a - δ ≤ F_var b + bamlerHn (Module.finrank ℝ E) * (b - a) := by
      intro δ hδ
      obtain ⟨u₀, hu₀_sm, hu₀_upp, hu₀_low⟩ :=
        smooth_oneLipschitz_distSq_approx_prod (S.base.metric a) hδ
      obtain ⟨u, hu_heat, hu_init, _⟩ :=
        forwardHeatSmoothExists (I := I.prod I) (M := M × M) D hD (S.prod S) hS_prod
          a b hab.le hab_Icc_reg u₀ hu₀_sm
      have hu_eq_oo : ∀ t ∈ Set.Ioo a b, ∀ p : M × M,
          HasDerivAt (fun s => u s p)
            (laplacianAt (I := I.prod I) (flowG (S.prod S)) t (u t) p) t := by
        intro t ht p
        simpa only [zero_mul, add_zero] using hu_heat.equation t ht p
      have hu_init_le : ∀ p : M × M,
          u a p ≤ (riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2 := by
        intro p; rw [hu_init]; exact hu₀_upp p
      have hu_upp := heat_prod_le_distSq_add_hn S hS hab.le hab_Icc_car hab_Ioo_reg
        hu_heat.jointSmooth hu_heat.jointCont hu_eq_oo hu_init_le b ⟨hab.le, le_rfl⟩
      have hpair := integral_mul_eq_of_heat_conjHeat_cor37 (I := I.prod I) (M := M × M)
        (S.prod S) hS_prod hab.le hab_Icc_car hab_Ioo_reg hu_heat hv_prod hab_Icc_J
      let : MeasurableSpace (M × M) := borel (M × M)
      let : BorelSpace (M × M) := ⟨rfl⟩
      let μa := riemannianVolumeMeasure (I := I.prod I) (M := M × M)
        ((S.base.metric a).prod (S.base.metric a))
      let μb := riemannianVolumeMeasure (I := I.prod I) (M := M × M)
        ((S.base.metric b).prod (S.base.metric b))
      let : IsFiniteMeasure μa :=
        riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I.prod I) (M := M × M)
          ((S.base.metric a).prod (S.base.metric a))
      let : IsFiniteMeasure μb :=
        riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I.prod I) (M := M × M)
          ((S.base.metric b).prod (S.base.metric b))
      have ha_J : a ∈ J := hab_Icc_J ⟨le_rfl, hab.le⟩
      have hb_J : b ∈ J := hab_Icc_J ⟨hab.le, le_rfl⟩
      have hpa : IsProbabilityMeasure (μa.withDensity
          (fun p => ENNReal.ofReal (v₁ a p.1 * v₂ a p.2))) :=
        hv_prod.isProbability a ha_J
      have hpb : IsProbabilityMeasure (μb.withDensity
          (fun p => ENNReal.ofReal (v₁ b p.1 * v₂ b p.2))) :=
        hv_prod.isProbability b hb_J
      have hmass_a : ∫ p : M × M, v₁ a p.1 * v₂ a p.2 ∂μa = 1 := by
        have hpr := @measure_univ _ _ _ hpa
        rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hpr
        have hv_c : Continuous (fun p : M × M => v₁ a p.1 * v₂ a p.2) :=
          ((h₁.contMDiff a ha_J).continuous.comp continuous_fst).mul
            ((h₂.contMDiff a ha_J).continuous.comp continuous_snd)
        have hv_nn : ∀ p : M × M, 0 ≤ v₁ a p.1 * v₂ a p.2 := fun p =>
          mul_nonneg (h₁.nonneg a ha_J p.1) (h₂.nonneg a ha_J p.2)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hv_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall hv_nn)] at hpr
        have h1 := congrArg ENNReal.toReal hpr
        rwa [ENNReal.toReal_ofReal (integral_nonneg hv_nn), ENNReal.toReal_one] at h1
      have hmass_b : ∫ p : M × M, v₁ b p.1 * v₂ b p.2 ∂μb = 1 := by
        have hpr := @measure_univ _ _ _ hpb
        rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hpr
        have hv_c : Continuous (fun p : M × M => v₁ b p.1 * v₂ b p.2) :=
          ((h₁.contMDiff b hb_J).continuous.comp continuous_fst).mul
            ((h₂.contMDiff b hb_J).continuous.comp continuous_snd)
        have hv_nn : ∀ p : M × M, 0 ≤ v₁ b p.1 * v₂ b p.2 := fun p =>
          mul_nonneg (h₁.nonneg b hb_J p.1) (h₂.nonneg b hb_J p.2)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hv_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall hv_nn)] at hpr
        have h1 := congrArg ENNReal.toReal hpr
        rwa [ENNReal.toReal_ofReal (integral_nonneg hv_nn), ENNReal.toReal_one] at h1
      have hda_c : Continuous (fun p : M × M =>
          (riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2) :=
        (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric a)).pow 2
      have hdb_c : Continuous (fun p : M × M =>
          (riemannianEDistOf (I := I) (S.base.metric b) p.1 p.2).toReal ^ 2) :=
        (continuous_riemannianEDistOf_toReal (I := I) (S.base.metric b)).pow 2
      have hva_c : Continuous (fun p : M × M => v₁ a p.1 * v₂ a p.2) :=
        ((h₁.contMDiff a ha_J).continuous.comp continuous_fst).mul
          ((h₂.contMDiff a ha_J).continuous.comp continuous_snd)
      have hvb_c : Continuous (fun p : M × M => v₁ b p.1 * v₂ b p.2) :=
        ((h₁.contMDiff b hb_J).continuous.comp continuous_fst).mul
          ((h₂.contMDiff b hb_J).continuous.comp continuous_snd)
      have hua_c : Continuous (u a) := (hu_heat.sliceSmooth a ⟨le_rfl, hab.le⟩).continuous
      have hub_c : Continuous (u b) := (hu_heat.sliceSmooth b ⟨hab.le, le_rfl⟩).continuous
      have hlow_int : F_var a - δ ≤ ∫ p : M × M, u a p * (v₁ a p.1 * v₂ a p.2) ∂μa := by
        have h1 : ∫ p : M × M,
            ((riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2 - δ) *
              (v₁ a p.1 * v₂ a p.2) ∂μa ≤
            ∫ p : M × M, u a p * (v₁ a p.1 * v₂ a p.2) ∂μa := by
          refine integral_mono
            (((hda_c.sub continuous_const).mul hva_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((hua_c.mul hva_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun p => ?_
          apply mul_le_mul_of_nonneg_right
          · rw [hu_init]; exact hu₀_low p
          · exact mul_nonneg (h₁.nonneg a ha_J p.1) (h₂.nonneg a ha_J p.2)
        have h2 : ∫ p : M × M,
            ((riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2 - δ) *
              (v₁ a p.1 * v₂ a p.2) ∂μa = F_var a - δ := by
          have hint1 : Integrable (fun p : M × M =>
              (riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2 *
                (v₁ a p.1 * v₂ a p.2)) μa :=
            (hda_c.mul hva_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint2 : Integrable (fun p : M × M => δ * (v₁ a p.1 * v₂ a p.2)) μa :=
            (continuous_const.mul hva_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have heq_sub : ∫ p : M × M,
              ((riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2 - δ) *
                (v₁ a p.1 * v₂ a p.2) ∂μa =
              (∫ p : M × M,
                (riemannianEDistOf (I := I) (S.base.metric a) p.1 p.2).toReal ^ 2 *
                  (v₁ a p.1 * v₂ a p.2) ∂μa) -
                ∫ p : M × M, δ * (v₁ a p.1 * v₂ a p.2) ∂μa := by
            rw [← integral_sub hint1 hint2]
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only; ring)
          rw [heq_sub, integral_const_mul, hmass_a, mul_one]
        linarith
      have hupp_int : ∫ p : M × M, u b p * (v₁ b p.1 * v₂ b p.2) ∂μb ≤
          F_var b + bamlerHn (Module.finrank ℝ E) * (b - a) := by
        have h1 : ∫ p : M × M, u b p * (v₁ b p.1 * v₂ b p.2) ∂μb ≤
            ∫ p : M × M,
              ((riemannianEDistOf (I := I) (S.base.metric b) p.1 p.2).toReal ^ 2 +
                bamlerHn (Module.finrank ℝ E) * (b - a)) * (v₁ b p.1 * v₂ b p.2) ∂μb := by
          refine integral_mono
            ((hub_c.mul hvb_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (((hdb_c.add continuous_const).mul hvb_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun p => ?_
          apply mul_le_mul_of_nonneg_right (hu_upp p)
          exact mul_nonneg (h₁.nonneg b hb_J p.1) (h₂.nonneg b hb_J p.2)
        have h2 : ∫ p : M × M,
            ((riemannianEDistOf (I := I) (S.base.metric b) p.1 p.2).toReal ^ 2 +
              bamlerHn (Module.finrank ℝ E) * (b - a)) * (v₁ b p.1 * v₂ b p.2) ∂μb =
            F_var b + bamlerHn (Module.finrank ℝ E) * (b - a) := by
          have hint1 : Integrable (fun p : M × M =>
              (riemannianEDistOf (I := I) (S.base.metric b) p.1 p.2).toReal ^ 2 *
                (v₁ b p.1 * v₂ b p.2)) μb :=
            (hdb_c.mul hvb_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hint2 : Integrable (fun p : M × M =>
              (bamlerHn (Module.finrank ℝ E) * (b - a)) * (v₁ b p.1 * v₂ b p.2)) μb :=
            (continuous_const.mul hvb_c).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have heq_add : ∫ p : M × M,
              ((riemannianEDistOf (I := I) (S.base.metric b) p.1 p.2).toReal ^ 2 +
                bamlerHn (Module.finrank ℝ E) * (b - a)) * (v₁ b p.1 * v₂ b p.2) ∂μb =
              (∫ p : M × M,
                (riemannianEDistOf (I := I) (S.base.metric b) p.1 p.2).toReal ^ 2 *
                  (v₁ b p.1 * v₂ b p.2) ∂μb) +
                ∫ p : M × M,
                  (bamlerHn (Module.finrank ℝ E) * (b - a)) * (v₁ b p.1 * v₂ b p.2) ∂μb := by
            rw [← integral_add hint1 hint2]
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only; ring)
          rw [heq_add, integral_const_mul, hmass_b, mul_one]
        linarith
      have hpair' : ∫ p : M × M, u b p * (v₁ b p.1 * v₂ b p.2) ∂μb =
          ∫ p : M × M, u a p * (v₁ a p.1 * v₂ a p.2) ∂μa := hpair
      linarith [hlow_int, hupp_int, hpair']
    have hten : Tendsto (fun δ : ℝ => F_var a - δ) (𝓝[>] (0 : ℝ)) (𝓝 (F_var a - 0)) :=
      (continuous_const.sub continuous_id).continuousWithinAt
    have hres := le_of_tendsto hten (eventually_nhdsWithin_of_forall fun δ hδ => hδ_ineq δ hδ)
    simpa only [sub_zero] using hres
  have ht₁_b : ∀ b ∈ Set.Ioo t₁ t₂,
      F_var t₁ ≤ F_var b + bamlerHn (Module.finrank ℝ E) * (b - t₁) := by
    intro b hb
    have hlim_l : Tendsto F_var (𝓝[Set.Ioo t₁ b] t₁) (𝓝 (F_var t₁)) :=
      (hF_cont t₁ ⟨le_rfl, hlt.le⟩).mono_left
        (nhdsWithin_mono t₁ (fun x hx => ⟨hx.1.le, hx.2.le.trans hb.2.le⟩))
    have hlim_r : Tendsto (fun a : ℝ => F_var b + bamlerHn (Module.finrank ℝ E) * (b - a))
        (𝓝[Set.Ioo t₁ b] t₁)
        (𝓝 (F_var b + bamlerHn (Module.finrank ℝ E) * (b - t₁))) :=
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
        |>.continuousWithinAt
    have hne : (𝓝[Set.Ioo t₁ b] t₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hb.1.ne]
      exact ⟨le_rfl, hb.1.le⟩
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (eventually_nhdsWithin_of_forall fun a ha => hIoo_ineq a b ha.1 ha.2 hb.2)
  have hreal_ineq : F_var t₁ ≤ F_var t₂ + bamlerHn (Module.finrank ℝ E) * (t₂ - t₁) := by
    have hlim_r : Tendsto (fun b : ℝ => F_var b + bamlerHn (Module.finrank ℝ E) * (b - t₁))
        (𝓝[Set.Ioo t₁ t₂] t₂)
        (𝓝 (F_var t₂ + bamlerHn (Module.finrank ℝ E) * (t₂ - t₁))) := by
      have h1 := (hF_cont t₂ ⟨hlt.le, le_rfl⟩).mono_left
        (nhdsWithin_mono t₂ Set.Ioo_subset_Icc_self)
      have h2 : Tendsto (fun b : ℝ => bamlerHn (Module.finrank ℝ E) * (b - t₁))
          (𝓝[Set.Ioo t₁ t₂] t₂) (𝓝 (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁))) :=
        (continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt
      exact h1.add h2
    have hne : (𝓝[Set.Ioo t₁ t₂] t₂).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
      exact ⟨hlt.le, le_rfl⟩
    exact ge_of_tendsto hlim_r (eventually_nhdsWithin_of_forall fun b hb => ht₁_b b hb)
  rw [variance_volumeDensity_eq_ENNReal_ofReal_integral_prod S h₁ h₂ ht₁,
    variance_volumeDensity_eq_ENNReal_ofReal_integral_prod S h₁ h₂ ht₂]
  have hF₂_nn : 0 ≤ F_var t₂ := by
    have hprob := h₂.isProbability t₂ ht₂
    let : MeasurableSpace (M × M) := borel (M × M)
    refine integral_nonneg fun p => ?_
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (h₁.nonneg t₂ ht₂ p.1) (h₂.nonneg t₂ ht₂ p.2))
  have hhn_nn : 0 ≤ bamlerHn (Module.finrank ℝ E) * (t₂ - t₁) := by
    have hhn : 0 ≤ bamlerHn (Module.finrank ℝ E) :=
      (by positivity : (0 : ℝ) ≤ 4 * (Module.finrank ℝ E : ℝ)).trans
        (four_mul_finrank_le_bamlerHn (Module.finrank ℝ E)
          (Nat.succ_le_of_lt (NeZero.pos (Module.finrank ℝ E))))
    exact mul_nonneg hhn (sub_nonneg.mpr hlt.le)
  calc ENNReal.ofReal (F_var t₁)
      ≤ ENNReal.ofReal (F_var t₂ + bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) :=
        ENNReal.ofReal_le_ofReal hreal_ineq
    _ = ENNReal.ofReal (F_var t₂) + ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (t₂ - t₁)) :=
        ENNReal.ofReal_add hF₂_nn hhn_nn

end BoundarylessCor37

universe u uE uH

section FixedManifoldCor37

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]

local instance instMS_FM : MeasurableSpace M := borel M
local instance instBS_FM : BorelSpace M := ⟨rfl⟩
local instance instMS_FM_lift : MeasurableSpace (BoundarylessLift I M) :=
  borel (BoundarylessLift I M)
local instance instBS_FM_lift : BorelSpace (BoundarylessLift I M) := ⟨rfl⟩

omit [ConnectedSpace M] in
private lemma isConjHeatDensityOn_pullback
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M)
    {J : Set ℝ} {v : ℝ → M → ℝ} (hv : IsConjHeatDensityOn (I := I) S J v) :
    IsConjHeatDensityOn (I := 𝓘(ℝ, E)) (M := BoundarylessLift I M)
      (S.pullback Φ) J (fun t z => v t (Φ z)) where
  subset_carrier := hv.subset_carrier
  ordConnected := hv.ordConnected
  jointSmooth := by
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × BoundarylessLift I M => (q.1, Φ q.2)) :=
      contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
    have hmaps : Set.MapsTo (fun q : ℝ × BoundarylessLift I M => (q.1, Φ q.2))
        (J ×ˢ Set.univ) (J ×ˢ Set.univ) := fun q hq => ⟨hq.1, Set.mem_univ _⟩
    exact hv.jointSmooth.comp hmap.contMDiffOn hmaps
  contMDiff t ht := (hv.contMDiff t ht).comp Φ.contMDiff
  nonneg t ht z := hv.nonneg t ht (Φ z)
  equation t ht z := by
    have heq := hv.equation t ht (Φ z)
    have hlap : laplacianAt (I := 𝓘(ℝ, E)) (flowG (I := 𝓘(ℝ, E)) (S.pullback Φ)) t
        (fun z' => v t (Φ z')) z =
        laplacianAt (I := I) (flowG (I := I) S) t (v t) (Φ z) := by
      unfold laplacianAt
      change
        laplacian (leviCivitaConnection (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ))
          (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) (v t ∘ Φ) z =
        laplacian (leviCivitaConnection (S.base.metric t)) (S.base.metric t) (v t) (Φ z)
      exact laplacian_pullbackCross (S.base.metric t) Φ
        ((hv.contMDiff t ht).contMDiffAt.of_le (by decide))
    have hsc : (S.pullback Φ).scalar t z = S.scalar t (Φ z) :=
      SolutionOn.pullback_scalar S Φ t z
    rw [hlap, hsc]
    exact heq
  isProbability t ht := by
    have hmeas : riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := BoundarylessLift I M)
          ((S.pullback Φ).base.metric t) =
        Measure.map (Φ.symm : M → BoundarylessLift I M)
          (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
      riemannianVolumeMeasure_pullback_cross (S.base.metric t) Φ
    have hsymm_meas : Measurable (Φ.symm : M → BoundarylessLift I M) :=
      Φ.symm.continuous.measurable
    let ρ : BoundarylessLift I M → ℝ≥0∞ := fun z => ENNReal.ofReal (v t (Φ z))
    have hρ_meas : Measurable ρ :=
      ENNReal.measurable_ofReal.comp ((hv.contMDiff t ht).continuous.comp Φ.continuous).measurable
    have hwd_eq : volumeDensityMeasure (I := 𝓘(ℝ, E)) (S.pullback Φ) t (fun z => v t (Φ z)) =
        Measure.map (Φ.symm : M → BoundarylessLift I M)
          (volumeDensityMeasure (I := I) S t (v t)) := by
      unfold volumeDensityMeasure
      rw [hmeas]
      ext A hA
      rw [MeasureTheory.withDensity_apply _ hA,
        MeasureTheory.setLIntegral_map hA hρ_meas hsymm_meas,
        Measure.map_apply hsymm_meas hA,
        MeasureTheory.withDensity_apply _ (hsymm_meas hA)]
      refine setLIntegral_congr_fun (hsymm_meas hA) fun x _ => ?_
      simp only [ρ, Φ.apply_symm_apply]
    rw [hwd_eq]
    have hpm : IsProbabilityMeasure (volumeDensityMeasure (I := I) S t (v t)) :=
      hv.isProbability t ht
    refine ⟨?_⟩
    rw [Measure.map_apply hsymm_meas MeasurableSet.univ, Set.preimage_univ,
      @measure_univ _ _ _ hpm]

private lemma variance_volumeDensity_pullback
    [ConnectedSpace (BoundarylessLift I M)] [T2Space (BoundarylessLift I M)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (Φ : BoundarylessLift I M ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M)
    {J : Set ℝ} {v₁ v₂ : ℝ → M → ℝ}
    (h₁ : IsConjHeatDensityOn (I := I) S J v₁)
    (h₂ : IsConjHeatDensityOn (I := I) S J v₂)
    (hvL₁ : IsConjHeatDensityOn (I := 𝓘(ℝ, E)) (M := BoundarylessLift I M)
      (S.pullback Φ) J (fun t z => v₁ t (Φ z)))
    (hvL₂ : IsConjHeatDensityOn (I := 𝓘(ℝ, E)) (M := BoundarylessLift I M)
      (S.pullback Φ) J (fun t z => v₂ t (Φ z)))
    {t : ℝ} (ht : t ∈ J) :
    (letI : MetricSpace (BoundarylessLift I M) :=
        inducedMetricSpace (I := 𝓘(ℝ, E)) ((S.pullback Φ).base.metric t)
     variance
       (volumeDensityProbabilityMeasure (I := 𝓘(ℝ, E)) (S.pullback Φ) t
         (fun z => v₁ t (Φ z)) (hvL₁.isProbability t ht))
       (volumeDensityProbabilityMeasure (I := 𝓘(ℝ, E)) (S.pullback Φ) t
         (fun z => v₂ t (Φ z)) (hvL₂.isProbability t ht))) =
    (letI : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
     variance
       (volumeDensityProbabilityMeasure (I := I) S t (v₁ t) (h₁.isProbability t ht))
       (volumeDensityProbabilityMeasure (I := I) S t (v₂ t) (h₂.isProbability t ht))) := by
  have hscH : SecondCountableTopology H := I.secondCountableTopology
  have hscM : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hscE : SecondCountableTopology E := inferInstance
  have hscL : SecondCountableTopology (BoundarylessLift I M) :=
    ChartedSpace.secondCountable_of_sigmaCompact E (BoundarylessLift I M)
  have hmeas : riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := BoundarylessLift I M)
        ((S.pullback Φ).base.metric t) =
      Measure.map (Φ.symm : M → BoundarylessLift I M)
        (riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)) :=
    riemannianVolumeMeasure_pullback_cross (S.base.metric t) Φ
  have hsymm_meas : Measurable (Φ.symm : M → BoundarylessLift I M) :=
    Φ.symm.continuous.measurable
  have hwd : ∀ (v : ℝ → M → ℝ) (hv : IsConjHeatDensityOn (I := I) S J v),
      volumeDensityMeasure (I := 𝓘(ℝ, E)) (S.pullback Φ) t (fun z => v t (Φ z)) =
        Measure.map (Φ.symm : M → BoundarylessLift I M)
          (volumeDensityMeasure (I := I) S t (v t)) := by
    intro v hv
    unfold volumeDensityMeasure
    rw [hmeas]
    let ρ : BoundarylessLift I M → ℝ≥0∞ := fun z => ENNReal.ofReal (v t (Φ z))
    have hρ_meas : Measurable ρ :=
      ENNReal.measurable_ofReal.comp ((hv.contMDiff t ht).continuous.comp Φ.continuous).measurable
    ext A hA
    rw [MeasureTheory.withDensity_apply _ hA,
      MeasureTheory.setLIntegral_map hA hρ_meas hsymm_meas,
      Measure.map_apply hsymm_meas hA,
      MeasureTheory.withDensity_apply _ (hsymm_meas hA)]
    refine setLIntegral_congr_fun (hsymm_meas hA) fun x _ => ?_
    simp only [ρ, Φ.apply_symm_apply]
  have hd_eq : ∀ z₁ z₂ : BoundarylessLift I M,
      (riemannianEDistOf (I := 𝓘(ℝ, E)) ((S.pullback Φ).base.metric t) z₁ z₂).toReal =
        (riemannianEDistOf (I := I) (S.base.metric t) (Φ z₁) (Φ z₂)).toReal := fun z₁ z₂ => by
    change (riemannianEDistOf (I := 𝓘(ℝ, E))
        (Diffeomorph.pullbackMetricCross (S.base.metric t) Φ) z₁ z₂).toReal = _
    rw [DifferentialGeometry.Geometry.Metric.riemannianEDistOf_pullbackMetricCross]
  unfold variance volumeDensityProbabilityMeasure
  simp only [ProbabilityMeasure.coe_mk, distSqKernel]
  rw [hwd v₁ h₁, hwd v₂ h₂]
  let : MetricSpace (BoundarylessLift I M) :=
    inducedMetricSpace (I := 𝓘(ℝ, E)) ((S.pullback Φ).base.metric t)
  have hpm₂ : IsProbabilityMeasure (Measure.map (Φ.symm : M → BoundarylessLift I M)
      (volumeDensityMeasure (I := I) S t (v₂ t))) := by
    rw [← hwd v₂ h₂]
    exact hvL₂.isProbability t ht
  have houter_meas : Measurable (fun z₁ : BoundarylessLift I M =>
      ∫⁻ z₂ : BoundarylessLift I M, ENNReal.ofReal (dist z₁ z₂ ^ 2)
        ∂Measure.map (Φ.symm : M → BoundarylessLift I M)
          (volumeDensityMeasure (I := I) S t (v₂ t))) :=
    (measurable_distSqKernel (X := BoundarylessLift I M)).lintegral_prod_right
  rw [MeasureTheory.lintegral_map houter_meas hsymm_meas]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
  dsimp only
  have hinner_meas : Measurable (fun z₂ : BoundarylessLift I M =>
      ENNReal.ofReal (dist (Φ.symm x₁) z₂ ^ 2)) :=
    measurable_distSqKernel_left (X := BoundarylessLift I M) (Φ.symm x₁)
  rw [MeasureTheory.lintegral_map hinner_meas hsymm_meas]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)
  let : MetricSpace M := inducedMetricSpace (I := I) (S.base.metric t)
  simp only [inducedMetricSpace_dist]
  rw [hd_eq (Φ.symm x₁) (Φ.symm x₂), Φ.apply_symm_apply, Φ.apply_symm_apply]

/-- **Unconditional proof of Bamler's Corollary 3.7** (`BamEntropyCor3_7Statement`):
for any closed connected Ricci flow and any pair of conjugate heat densities `v₁, v₂` on `J`,
`Var_{t₁}(v₁ dg_{t₁}, v₂ dg_{t₁}) ≤ Var_{t₂}(v₁ dg_{t₂}, v₂ dg_{t₂}) + H_n (t₂ - t₁)`
for all `t₁ ≤ t₂` in `J`. -/
theorem bamEntropy_cor3_7_proved :
    BamEntropyCor3_7Statement (E := E) (H := H) (I := I) (M := M) := by
  intro D hD S hS J hJ v₁ v₂ h₁ h₂ t₁ ht₁ t₂ ht₂ hle
  let L := BoundarylessLift I M
  let : IsManifold 𝓘(ℝ, E) 1 L := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let Φ : L ≃ₘ^∞⟮𝓘(ℝ, E), I⟯ M := BoundarylessLift.interiorDiffeomorph (I := I) (M := M)
  let : T2Space L := Φ.symm.toHomeomorph.t2Space
  let : CompactSpace L := Φ.symm.toHomeomorph.compactSpace
  let : ConnectedSpace L := Φ.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let : SigmaCompactSpace L := inferInstance
  let SL := S.pullback Φ
  have hSL : IsSolutionOn (I := 𝓘(ℝ, E)) SL := hS.pullback S Φ
  have hvL₁ := isConjHeatDensityOn_pullback S Φ h₁
  have hvL₂ := isConjHeatDensityOn_pullback S Φ h₂
  have hres := bamEntropy_cor3_7_boundaryless (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := L)
    D hD SL hSL J hJ (fun t z => v₁ t (Φ z)) (fun t z => v₂ t (Φ z)) hvL₁ hvL₂
    t₁ ht₁ t₂ ht₂ hle
  rw [variance_volumeDensity_pullback S Φ h₁ h₂ hvL₁ hvL₂ ht₁,
    variance_volumeDensity_pullback S Φ h₁ h₂ hvL₁ hvL₂ ht₂] at hres
  exact hres

end FixedManifoldCor37

end GenericTypeI.PendingPreview
