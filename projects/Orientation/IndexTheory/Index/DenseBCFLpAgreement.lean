import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace IndexTheory.Index.DenseBCFLpAgreement
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction
/-- An already constructed continuous bounded-continuous representative and
an actual L2 map agree AE by one original dense sequence. No finite measure,
new extension, or integrability premise for the representative is assumed. -/
theorem ae_eq_of_dense
    {S X A F : Type*} [PseudoMetricSpace X]
    [TopologicalSpace A] [MeasurableSpace A] [NormedAddCommGroup F]
    (μ : Measure A) (e : S → X) (he : DenseRange e)
    (T : X → (A →ᵇ F)) (Q : X → Lp F 2 μ)
    (hT : Continuous T) (hQ : Continuous Q)
    (hs : ∀ s, (Q (e s) : A → F) =ᵐ[μ] (T (e s) : A → F))
    (u : X) : (T u : A → F) =ᵐ[μ] (Q u : A → F) := by
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (he u)
  choose sn hsn using hz
  have ht : Tendsto (fun n => e (sn n)) atTop (𝓝 u) :=
    hlim.congr (fun n => (hsn n).symm)
  have hl := tendstoInMeasure_of_tendsto_Lp ((hQ.tendsto u).comp ht)
  obtain ⟨ns,hns,hae⟩ := (hl.congr_left (fun n => hs (sn n))).exists_seq_tendsto_ae
  filter_upwards [hae] with x hx
  have hp := ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto (T u)).comp
    (((hT.tendsto u).comp ht).comp hns.tendsto_atTop)
  exact tendsto_nhds_unique hp hx
end IndexTheory.Index.DenseBCFLpAgreement
#lint- only unusedArguments simpNF synTaut
