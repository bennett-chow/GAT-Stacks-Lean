import Continuation.DiracTransportEquation.RadialFamily
import Continuation.DiracBundleIntegral.LinearMapRadial

/-! The transport law for the literal operator-valued radial integral. -/

noncomputable section
open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F A : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 A] [IsScalarTower ℝ 𝕜 A]

/-- The transported Euler identity uses the original operator-valued integral.
Only continuity on the supplied radial set is needed; integrability is derived. -/
theorem derivAlongWithin_radialIntegral_operator_family (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {T : ∀ t, A →L[ℝ] V (γ t)} {J : Set ℝ}
    (hT : ∀ a, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, T t a⟩ : TotalSpace F V)) J 1)
    {c : ℝ} (hlead : ∀ a, cov.derivAlongWithin γ (fun t => T t a) J 1 + c • T 1 a = 0)
    (huniq : UniqueDiffWithinAt ℝ J 1)
    (k : ℕ) {f : P → A →L[𝕜] A} {U : Set P} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) (hf : ContinuousOn f U) {x : P} (hx : x ∈ U) (v : A) :
    cov.derivAlongWithin γ (fun t => T t ((radialIntegral k f (t • x)) v)) J 1 +
      (c + (k + 1 : ℝ)) • T 1 ((radialIntegral k f x) v) = T 1 (f x v) := by
  have heval (w : P) (hw : w ∈ U) :
      (radialIntegral k f w) v = radialIntegral k (fun y => f y v) w := by
    apply radialIntegral_clm_apply
    have hray : ContinuousOn (fun r : ℝ => f (r • w)) (Icc 0 1) :=
      hf.comp (continuous_id.smul continuous_const).continuousOn
        (fun r hr => hstar.smul_mem hw hr.1 hr.2)
    have hweighted := (continuousOn_id.pow k).smul hray
    exact hweighted.intervalIntegrable_of_Icc zero_le_one
  have hf' : ContinuousOn (fun y => f y v) U := hf.clm_apply continuousOn_const
  have hnear : ∀ᶠ t in 𝓝[J] (1 : ℝ), t • x ∈ U := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have hline : ContinuousAt (fun t : ℝ => t • x) 1 :=
      continuousAt_id.smul continuousAt_const
    exact hline.preimage_mem_nhds (hU.mem_nhds (by simpa only [one_smul] using hx))
  have hsame := cov.derivAlongWithin_congr_of_eventuallyEq
    (hnear.mono (fun t ht => congrArg (T t) (heval (t • x) ht)))
    (congrArg (T 1) (heval ((1 : ℝ) • x) (by simpa only [one_smul] using hx)))
  rw [hsame, heval x hx]
  exact cov.derivAlongWithin_radialIntegral_linear_family hT hlead huniq k hU hstar hf' hx

end CovariantDerivative
