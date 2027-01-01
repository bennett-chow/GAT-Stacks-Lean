import Continuation.DiracLocalGraph.FiniteGraphAssembly
import Mathlib.Analysis.Complex.Basic

/-! A nonzero scalar consumer of the finite graph assembly, with every premise discharged. -/
open Filter
open scoped Topology

example :
    Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) ∧
      Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := by
  have h := Smoothability.DiracLocalGraph.finite_graph_sequence_tendsto
    (𝕜 := ℂ) (S := ℂ) (A := ℂ) (B := ℂ) (J := Unit)
    LinearMap.id LinearMap.id (ContinuousLinearMap.id ℂ ℂ) Function.injective_id
    (ContinuousLinearMap.id ℂ ℂ) Function.injective_id
    (ContinuousLinearMap.id ℂ ℂ) (fun _ => rfl)
    (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ _ => 1) (fun _ => 1) (fun _ => 1) 1 1
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) (fun _ => rfl)
    (by simp) rfl
  convert h using 1 <;> simp
