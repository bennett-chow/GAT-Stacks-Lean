/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualPairing
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Exact compact terminal testing of a genuine forced heat field

The true original adjoint dual converts the forced evolution into a
terminal test identity. Only continuity is used on the two time faces;
the PDE is imposed strictly inside the band. All source integrability is
derived from the original compact source.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original terminal test pairing equals the initial actual dual
pairing plus its true forcing cost. The same original kernel is retained
at both faces and throughout the spacetime integral. -/
theorem closedTangent_doob_dual_forced_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Z F : ℝ → M → ℝ)
    (hZ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Z) (Ioo c d ×ˢ univ))
    (hZc : ContinuousOn (Function.uncurry Z) (Icc c d ×ˢ univ))
    (hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ))
    (hforced : ∀ r ∈ Ioo c d, ∀ x, HasDerivAt (fun t => Z t x)
      (sliceLaplacian g r (Z r) x + F r x) r) :
    let ν (r : ℝ) := conjugateKernelMeasure g K T p r
    let v := closedTangentDoobDualTest g K T p d ψ
    let R (r : ℝ) := ∫ x, F r x*v r x ∂ν r
    (∀ r ∈ Icc c d, Integrable (fun x => F r x*v r x) (ν r)) ∧
      IntervalIntegrable R volume c d ∧
      (∫ x, Z d x*ψ x ∂ν d)-(∫ x, Z c x*v c x ∂ν c) = ∫ r in c..d, R r := by
  intro ν v R
  have htime : Icc c d ⊆ Icc a T := fun r hr => ⟨hac.trans hr.1,hr.2.trans hdT.le⟩
  have hv := (closedTangent_doob_dual_joint_smooth hK hg hac hcd hdT hTb p hψ).continuousOn
  have hRv : ContinuousOn (Function.uncurry (fun r x => F r x*v r x))
      (Icc c d ×ˢ univ) := hF.mul hv
  have hRc : ContinuousOn R (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans hdT)) hTb p
      htime _ hRv
  have hRi : IntervalIntegrable R volume c d := hRc.intervalIntegrable_of_Icc hcd.le
  let Q (r : ℝ) := ∫ x, Z r x*v r x ∂ν r
  have hQc : ContinuousOn Q (Icc c d) :=
    hK.continuousOn_conjugate_moving_integral hg (hac.trans_lt (hcd.trans hdT)) hTb p
      htime _ (hZc.mul hv)
  have hqd (r : ℝ) (hr : r ∈ Ioo c d) : HasDerivAt Q (R r) r := by
    apply (closedTangent_doob_dual_forced_pairing_hasDerivAt hK hg hac hr hdT hTb
      p hψ Z hZ).congr_deriv
    apply integral_congr_ae
    filter_upwards with x
    rw [(hforced r hr x).deriv]
    ring
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le hQc hqd hRi
  have hterminal : Q d = ∫ x, Z d x*ψ x ∂ν d := by
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun y : ℝ => Z d x*y)
      (closedTangent_doob_dual_terminal hK (hac.trans hcd.le) hdT hTb p ψ x)
  refine ⟨?_,hRi,?_⟩
  · intro r hr
    let : IsProbabilityMeasure (ν r) :=
      hK.isProbabilityMeasure_conjugate (htime hr).1 (htime hr).2 hTb p
    have hs : Continuous (fun x => F r x*v r x) := hRv.comp_continuous
      (f := fun x : M => (r,x)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr,mem_univ _⟩)
    exact hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rw [← hterminal]
    exact ftc.symm

end RicciFlow.VolumeDichotomy
