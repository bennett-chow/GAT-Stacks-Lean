import Continuation.DiracH1GraphMollifier.MatrixWeakDerivative

/-! Selected literal donor declarations. Exact fixed Git ranges, hashes,
accepted API reuse and source-only status are recorded in source-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.WeakMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal Pointwise
open L2ApproximateIdentity FirstOrderKernelMoment FirstOrderGraphMollification

variable {d : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin d)
/-- The actual derivative of the same canonical smooth mollification equals
the canonical mollification of the supplied first weak derivative, pointwise. -/
theorem fderiv_mollify_eq_mollify_weak_partial
    [FiniteDimensional ℝ V]
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G x)) (fun x => L (U x)) Set.univ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (mollify volume ρ ε U) x (EuclideanSpace.single i 1) =
      mollify volume ρ ε G x := by
  let κ := dilateKernel ρ ε
  have hκ : ContDiff ℝ ∞ κ := contDiff_dilateKernel hρ ε
  have hκc : HasCompactSupport κ := hasCompactSupport_dilateKernel hc hε
  let φ : E → ℝ := fun y => κ (x-y)
  have hφ : ContDiff ℝ ∞ φ := hκ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hκc.comp_homeomorph (Homeomorph.subLeft x)
  let S : ℝ →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.lsmul ℝ ℝ
  let K : E → V →L[ℝ] V := S ∘ φ
  have hK : ContDiff ℝ ∞ K := S.contDiff.comp hφ
  have hKc : HasCompactSupport K := hφc.comp_left S.map_zero
  have hdK (y : E) : fderiv ℝ K y (EuclideanSpace.single i 1) =
      S (-fderiv ℝ κ (x-y) (EuclideanSpace.single i 1)) := by
    have h := (S.hasFDerivAt.comp y
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    have hv := congrArg (fun T : E →L[ℝ] (V →L[ℝ] V) =>
      T (EuclideanSpace.single i 1)) h
    change fderiv ℝ K y (EuclideanSpace.single i 1) =
      S (fderiv ℝ φ y (EuclideanSpace.single i 1)) at hv
    rw [fderiv_translated_kernel (hκ.differentiable (by simp))] at hv
    exact hv
  have h := MatrixWeakDerivative.integral_matrix_weak_partial i U G hweak hK hKc
  simp only [hdK, S, ContinuousLinearMap.lsmul_apply, neg_smul, integral_neg,
    neg_neg] at h
  simp only [mollify_eq_accepted]
  rw [fderiv_mollify volume hρ hc hε (Lp.memLp U)]
  exact h.symm
/-- The SAME kernel gives simultaneous value and first-partial convergence;
this does not assert the existence of any second weak partial. -/
theorem tendsto_mollify_and_partial_sub_eLpNorm
    [FiniteDimensional ℝ V]
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G x)) (fun x => L (U x)) Set.univ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1) :
    Tendsto (fun ε : ℝ => eLpNorm (mollify volume ρ ε U - ⇑U) 2 volume)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => eLpNorm
      ((fun x => fderiv ℝ (mollify volume ρ ε U) x
        (EuclideanSpace.single i 1)) - ⇑G) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨tendsto_mollify_sub_eLpNorm volume hρ hc hn hm U (Lp.memLp U), ?_⟩
  apply (tendsto_mollify_sub_eLpNorm volume hρ hc hn hm G (Lp.memLp G)).congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  simp_rw [fderiv_mollify_eq_mollify_weak_partial i U G hweak hρ hc hε]
  rfl

end IndexTheory.Index.WeakMollifier
