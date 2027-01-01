/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SplitShrinkerClassification
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Operator.ModelChange

/-! # A complete four-dimensional shrinker with a unit affine function -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- On any four-dimensional chart model the vanishing Hessian and unit
gradient of one global real-valued function force the classified product.
The conclusion retains the original shrinker metric and potential. -/
theorem classifiedShrinkerProduct_of_unit_affine (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (f b : C^∞⟮I, M; ℝ⟯) {σ : ℝ} (hσ : 0 < σ) (hf : gradientRicciSoliton g f σ)
    (hb : ∀ x, normGradSqFun g b x = 1)
    (ha : ∀ x (v w : TangentSpace I x), hessFun g b x v w = 0) :
    Nonempty (ClassifiedShrinkerProduct g f σ hσ) := by
  let L : E ≃L[ℝ] DifferentialGeometry.Topology.Morse.MorseModel 4 :=
    (toEuclidean (E := E)).trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim)).toContinuousLinearEquiv.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)))
  let J := I.transContinuousLinearEquiv L
  let Φ : M ≃ₘ⟮I, J⟯ M := ContinuousLinearEquiv.toTransContinuousLinearEquiv I M L
  let k := g.transContinuousLinearEquiv L
  let b' := b.comp Φ.symm.toContMDiffMap
  let f' := f.comp Φ.symm.toContMDiffMap
  let X : Cₛ^∞⟮J; (Fin 4 → ℝ), (TangentSpace J : M → Type _)⟯ :=
    ⟨gradFun k b',gradFun_contMDiff_total_section k b'.contMDiff⟩
  have hu (x : M) : k.inner x (X x) (X x) = 1 :=
    (normGradSqFun_transContinuousLinearEquiv g L b x
      (b.contMDiff.mdifferentiableAt (by simp))).trans (hb x)
  have hp (x : M) : LeviCivita k X x = 0 := by
    ext1 v
    apply (metricFlatEquiv k x).injective
    ext w
    change k.inner x (LeviCivita k X x v) w = k.inner x 0 w
    rw [map_zero]
    change k.inner x (LeviCivita k X x v) w = 0
    exact ((hessFun_eq_cov_grad k b'.contMDiff x v w).symm.trans
      (hessFun_pullbackCross g Φ.symm b x v w)).trans (ha _ _ _)
  have hd (x : M) (v : TangentSpace J x) : mvfderiv J b' x v = k.inner x (X x) v :=
    (gradFun_metricDual k b' x v).symm
  obtain ⟨C⟩ := nonempty_classifiedShrinkerProduct_of_exact_parallel (I := J) k
    (RiemannianMetricComplete.pullbackCross g Φ.symm hg) f' hσ
    (gradientRicciSoliton_pullbackCross hf Φ.symm) X hu hp b' hd
  let : TopologicalSpace C.Factor := C.topology
  let : ChartedSpace (Fin 3 → ℝ) C.Factor := C.charts
  let : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ C.Factor := C.manifold
  let : T2Space C.Factor := C.hausdorff
  let : SigmaCompactSpace C.Factor := C.sigmaCompact
  let : ConnectedSpace C.Factor := C.connected
  refine ⟨⟨C.Factor,C.metric,C.complete,C.productMap.trans Φ.symm,?_,
    C.potential,C.center,C.separated,C.shrinker,C.offset,C.classified⟩⟩
  exact (Diffeomorph.pullbackMetricCross_trans g C.productMap Φ.symm).symm.trans C.isometry

end BryantBlueprint.SphericalEnd
