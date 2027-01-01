import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.DenseContinuousChart
open Filter Set MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
theorem exists_unique_continuous_ae_extension
    {S X A F : Type*} [AddCommGroup S] [Module ℂ S]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace A] [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (μ : Measure A) (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] (A →ᵇ F))
    (Q : X →L[ℂ] Lp F 2 μ) (hDense : DenseRange e)
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ s, ‖f s‖ ≤ K * ‖e s‖)
    (heq : ∀ s, (Q (e s) : A → F) =ᵐ[μ] (f s : A → F)) :
    ∃! T : X →L[ℂ] (A →ᵇ F),
      (∀ s x, T (e s) x = f s x) ∧ (∀ u, (T u : A → F) =ᵐ[μ] (Q u : A → F)) ∧ ‖T‖ ≤ K := by
  classical
  let T := f.extendOfNorm e
  have hT (s) : T (e s) = f s := LinearMap.extendOfNorm_eq hDense ⟨K,hf⟩ s
  refine ⟨T,⟨fun s x => congrArg (fun v : A →ᵇ F => v x) (hT s),?_,
    LinearMap.opNorm_extendOfNorm_le hDense hK hf⟩,?_⟩
  · intro u
    obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (hDense u)
    choose sn hsn using hz
    have ht : Tendsto (fun n => e (sn n)) atTop (𝓝 u) :=
      hlim.congr (fun n => (hsn n).symm)
    have htwo := tendstoInMeasure_of_tendsto_Lp ((Q.continuous.tendsto u).comp ht)
    have hsame (n) : (Q (e (sn n)) : A → F) =ᵐ[μ] (T (e (sn n)) : A → F) := by
      rw [hT]
      exact heq (sn n)
    obtain ⟨ns,hns,hae⟩ := (htwo.congr_left hsame).exists_seq_tendsto_ae
    filter_upwards [hae] with x hx
    have hpoint := ((BoundedContinuousFunction.evalCLM ℂ x).continuous.tendsto (T u)).comp
      (((T.continuous.tendsto u).comp ht).comp hns.tendsto_atTop)
    exact tendsto_nhds_unique hpoint hx
  · intro T' hT'
    exact (LinearMap.extendOfNorm_unique hDense K hf T'
      (by apply LinearMap.ext; intro s; ext x; exact hT'.1 s x)).symm

end IndexTheory.Index.DenseContinuousChart
#lint- only unusedArguments simpNF synTaut
