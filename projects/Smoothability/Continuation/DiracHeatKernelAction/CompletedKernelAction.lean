import Continuation.DiracHeatKernelAction.RegularityKernelAction
import Continuation.DiracHeatKernelAction.KernelAction

/-! Integral kernel action directly on the original completed regularity space. -/
noncomputable section
open MeasureTheory
namespace IndexTheory.SpinCIndex

variable {ι X H G : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, CompleteSpace (V x)]

/-- The original pair-integral law identifies the actual integral kernel action
with the original lifted heat. The regularity inclusion need not be isometric. -/
theorem integral_kernel_action_of_completed_evaluation
    (μ : Measure X) (e : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (e j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • e j)
    (J : G →L[ℂ] H) (hJ : Function.Injective J) (Q : H →L[ℂ] G)
    (p : ℕ) (hQ : J.comp Q = R ^ p) (v : ι → G) (hv : ∀ j, J (v j) = e j)
    (ev : ∀ x, G →L[ℂ] V x) (C : ℝ) (hC : 0 ≤ C) (m : ℕ)
    (hmode : ∀ j x, ‖ev x (v j)‖ ≤ C * (rate j + 1) ^ m)
    (hnorm : ∀ w, Integrable (fun x => ‖ev x w‖) μ)
    (hpair : ∀ a b, Integrable (fun x => inner ℂ (ev x a) (ev x b)) μ ∧
      (∫ x, inner ℂ (ev x a) (ev x b) ∂μ) = inner ℂ (J a) (J b))
    {t : ℝ} (ht : 0 < t) (hs : Summable (fun j => Real.exp (-(t / 2) * rate j)))
    (w : G) (x : X) :
    Integrable (fun y => spectralSectionKernel (fun j z => ev z (v j)) rate t x y (ev y w)) μ ∧
      (∫ y, spectralSectionKernel (fun j z => ev z (v j)) rate t x y (ev y w) ∂μ) =
        ev x (resolventHeatLift e rate hrate Q p t ht (J w)) := by
  have hk := integrable_and_integral_spectralSectionKernel_apply μ
    (fun j z => ev z (v j)) rate hrate C hC m hmode ht hs
    (fun y => ev y w) (hnorm w) (fun j => (hpair (v j) w).1) x
  have hh := evaluate_resolventHeatLift_hasSum e rate hrate R hR J hJ Q p hQ
    v hv (ev x) t ht (J w)
  have hcoeff (j : ι) : (∫ y, inner ℂ (ev y (v j)) (ev y w) ∂μ) = e.repr (J w) j :=
    (hpair (v j) w).2.trans
      ((congrArg (fun z : H => inner ℂ z (J w)) (hv j)).trans
        (e.repr_apply_apply (J w) j).symm)
  refine ⟨hk.1, hk.2.trans ?_⟩
  exact (tsum_congr (fun j => congrArg
    (fun z : ℂ => Real.exp (-t * rate j) • (z • ev x (v j))) (hcoeff j))).trans hh.tsum_eq

end IndexTheory.SpinCIndex
