import IndexTheory.Index.MatrixWeakDerivative
import IndexTheory.Index.VectorWeakDerivative

/-! Weak differentiation commutes with the existing canonical dilation
mollifier. Both inputs are the original ordinary L2 classes, and the weak
derivative premise is scalarized against every real continuous linear map. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.WeakMollifier
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal Pointwise
open L2ApproximateIdentity FirstOrderKernelMoment FirstOrderGraphMollification

variable {d : ℕ} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The value and differentiated canonical convolution rows are separately
Bochner integrable at every point. -/
theorem integrable_weak_mollify_rows
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    Integrable (fun y => dilateKernel ρ ε (x-y) • G y) volume ∧
      Integrable (fun y => fderiv ℝ (dilateKernel ρ ε) (x-y)
        (EuclideanSpace.single i 1) • U y) volume := by
  refine ⟨integrable_mollify_row volume hρ.continuous hc hε (Lp.memLp G) x, ?_⟩
  exact ((Lp.memLp U).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((((contDiff_dilateKernel hρ ε).continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const)
    (((hasCompactSupport_dilateKernel hc hε).fderiv_apply ℝ
      (EuclideanSpace.single i 1)).comp_homeomorph (Homeomorph.subLeft x))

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
  rw [fderiv_mollify volume hρ hc hε (Lp.memLp U)]
  exact h.symm

/-- The actual classical partial of the canonical mollification is an L2
function, with the same contraction bound as mollifying the weak derivative. -/
theorem memLp_fderiv_mollify_and_sq_bound
    [FiniteDimensional ℝ V]
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G x)) (fun x => L (U x)) Set.univ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x => fderiv ℝ (mollify volume ρ ε U) x
      (EuclideanSpace.single i 1)) 2 volume ∧
      eLpNorm (fun x => fderiv ℝ (mollify volume ρ ε U) x
        (EuclideanSpace.single i 1)) 2 volume ^ 2 ≤ eLpNorm G 2 volume ^ 2 := by
  simp_rw [fderiv_mollify_eq_mollify_weak_partial i U G hweak hρ hc hε]
  exact (scalar_kernel_bound volume hρ.continuous hc hn hm hε G (Lp.memLp G)).2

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

/-- Support of the mollified weak derivative follows from support of the
VALUE input. No support hypothesis on an arbitrary representative of G occurs. -/
theorem tsupport_mollify_weak_partial_subset
    [FiniteDimensional ℝ V]
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G x)) (fun x => L (U x)) Set.univ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    {R : ℝ} (hR : Function.support ρ ⊆ Metric.ball 0 R)
    {K : Set E} (hK : IsCompact K)
    (hU : ∀ᵐ x ∂volume, x ∉ K → U x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollify volume ρ ε G) ⊆ Metric.closedBall 0 (ε*R) + K := by
  have he : mollify volume ρ ε G = fun x =>
      fderiv ℝ (mollify volume ρ ε U) x (EuclideanSpace.single i 1) :=
    funext fun x => (fderiv_mollify_eq_mollify_weak_partial i U G hweak hρ hc hε x).symm
  rw [he]
  exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans
    (tsupport_mollify_subset_of_ae_support volume hR hK hU hε)

end IndexTheory.Index.WeakMollifier
