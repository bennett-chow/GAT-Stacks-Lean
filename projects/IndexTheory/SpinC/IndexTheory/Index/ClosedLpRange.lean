import IndexTheory.Index.LpPointwiseClosure
import Mathlib.Topology.Algebra.Module.Basic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.ClosedLpRange
open Filter MeasureTheory Set
open scoped Topology ENNReal
variable {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
  {μ : Measure A}

/-- A closed pointwise range survives an ordinary L2 limit by one genuine AE
subsequence. No finite-measure or completeness assumption is used. -/
theorem ae_mem_of_tendsto_L2 (S : Set F) (hS : IsClosed S)
    {u : ℕ → Lp F 2 μ} {v : Lp F 2 μ}
    (hu : Tendsto u atTop (𝓝 v)) (hmem : ∀ n, ∀ᵐ x ∂μ, u n x ∈ S) :
    ∀ᵐ x ∂μ, v x ∈ S := by
  obtain ⟨ns,_,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [hae,ae_all_iff.mpr hmem] with x hx hm
  exact hS.mem_of_tendsto hx (Filter.Eventually.of_forall (fun n => hm (ns n)))

variable [NormedSpace ℝ F]
/-- The real submodule of the original L2 carrier with AE values in S. The norm
is the existing Lp norm, not a transported or replacement norm. -/
def aeRangeSubmodule (S : Submodule ℝ F) : Submodule ℝ (Lp F 2 μ) where
  carrier := {u | ∀ᵐ x ∂μ, u x ∈ S}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero F 2 μ] with x hx
    rw [hx]
    exact S.zero_mem
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂μ, (u + v) x ∈ S
    change ∀ᵐ x ∂μ, u x ∈ S at hu
    change ∀ᵐ x ∂μ, v x ∈ S at hv
    filter_upwards [Lp.coeFn_add u v,hu,hv] with x hx hu hv
    rw [hx]
    exact S.add_mem hu hv
  smul_mem' := by
    intro c u hu
    change ∀ᵐ x ∂μ, (c • u) x ∈ S
    change ∀ᵐ x ∂μ, u x ∈ S at hu
    filter_upwards [Lp.coeFn_smul c u,hu] with x hx hu
    rw [hx]
    exact S.smul_mem c hu

@[simp] theorem mem_aeRangeSubmodule (S : Submodule ℝ F) (u : Lp F 2 μ) :
    u ∈ aeRangeSubmodule S ↔ ∀ᵐ x ∂μ, u x ∈ S := Iff.rfl

/-- Closedness is proved in the unchanged original L2 topology. -/
theorem isClosed_aeRangeSubmodule (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) :
    IsClosed (aeRangeSubmodule (μ := μ) S : Set (Lp F 2 μ)) := by
  apply IsSeqClosed.isClosed
  intro u v hu huv
  exact ae_mem_of_tendsto_L2 (S : Set F) hS huv hu

section Pullback
variable {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- All explicitly supplied chart predicates, without reducing the index family
or inferring geometric equivalence between different charts. -/
def pullbackRange (S : Submodule ℝ F) (P : T → X →L[ℝ] Lp F 2 μ) :
    Submodule ℝ X := ⨅ i, (aeRangeSubmodule S).comap (P i).toLinearMap

@[simp] theorem mem_pullbackRange (S : Submodule ℝ F)
    (P : T → X →L[ℝ] Lp F 2 μ) (u : X) :
    u ∈ pullbackRange S P ↔ ∀ i, ∀ᵐ x ∂μ, P i u x ∈ S := by
  simp only [pullbackRange,Submodule.mem_iInf,Submodule.mem_comap,
    ContinuousLinearMap.coe_coe,mem_aeRangeSubmodule]

/-- Arbitrary intersections of actual bounded chart-map preimages are closed.
No finite index, finite measure, equivalent norm or new completion is needed. -/
theorem isClosed_pullbackRange (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    (P : T → X →L[ℝ] Lp F 2 μ) : IsClosed (pullbackRange S P : Set X) := by
  simp only [pullbackRange,Submodule.coe_iInf]
  apply isClosed_iInter
  intro i
  exact (isClosed_aeRangeSubmodule S hS).preimage (P i).continuous
end Pullback
end IndexTheory.Index.ClosedLpRange
