/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicWeakStress
import DifferentialGeometry.Topology.Manifold.CompactSectionExtension
import HarmonicMaps.Topology.Manifold.CompactScalarExtension
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! # Intrinsic Sobolev derivatives of locally smooth potentials

Only the auxiliary potential or direction is extended. The original weak
gradients and volume measure are retained. This gives the actual radial density
needed by the cutoff limit.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- Pairing the original weak gradient with a locally smooth tangent field has
its original Lp exponent on each compact subset of the smoothness region. -/
theorem HasWeakRiemannianGradLp.pairing_memLp_on_of_contMDiffOn
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : (x : M) → TangentSpace I x} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (X : (x : M) → TangentSpace I x)
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) U) :
    MemLp (fun x => g.inner x (G x) (X x)) p
      ((riemannianVolumeMeasure I M g).restrict K) := by
  obtain ⟨Y, hYc, hYX⟩ := Topology.exists_contMDiffSection_eqOn_of_isCompact_of_local
    (TangentSpace I) hK X (fun x hx =>
      ⟨U, hU.mem_nhds (hKU hx), X, hX, fun _ _ _ => rfl⟩)
  have hy := (hG.pairing_memLp_of_hasCompactSupport hGn Y hYc).restrict K
  apply hy.ae_eq
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [hYX x hx]

/-- The derivative of a locally smooth potential along the original weak
gradient belongs to the same Lp space on every compact subset. -/
theorem HasWeakRiemannianGradLp.directional_memLp_on_of_contMDiffOn
    {g : SmoothRiemannianMetric I M} {u f : M → ℝ}
    {G : (x : M) → TangentSpace I x} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    MemLp (fun x => mvfderiv I f x (G x)) p
      ((riemannianVolumeMeasure I M g).restrict K) := by
  obtain ⟨F, hF, hFc, _, hFf⟩ :=
    Topology.exists_contMDiff_compactExtension_near hK hU hKU hf
  let F' : C^∞⟮I, M; ℝ⟯ := ⟨F, hF⟩
  have hp := (hG.pairing_memLp_of_hasCompactSupport hGn (gradG g F')
    (hasCompactSupport_grad_g g F' hFc)).restrict K
  apply hp.ae_eq
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hnear : F =ᶠ[𝓝 x] f := (eventually_nhdsSet_iff_forall.mp hFf) x hx
  change g.inner x (G x) (gradFun g F x) = mvfderiv I f x (G x)
  rw [g.symm, gradFun_metricDual_mvfderiv]
  unfold mvfderiv
  rw [hnear.mfderiv_eq]
  rfl

/-- Squared derivatives of a smooth potential along finitely many actual H1
weak gradients are integrable on compact subsets of its smoothness region. -/
theorem integrableOn_sum_sq_mvfderiv_weakGrad
    {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    {f : M → ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    IntegrableOn (fun x => ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2)
      K (riemannianVolumeMeasure I M g) := by
  apply integrable_finsetSum
  intro a _
  exact ((hu a).hasWeakGrad.directional_memLp_on_of_contMDiffOn
    (hu a).memLp_grad hK hU hKU hf).integrable_sq

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
