/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Gluing local limits of the same original sequence -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus.Compactness
variable {X κ : Type*} {Y : κ → Type*}

/-- Local uniform limits of one common sequence agree on every overlap and are
restrictions of one global function. The coordinate maps need no disjointness
or injectivity assumptions: agreement follows from uniqueness of limits. -/
theorem exists_global_limit_of_local_uniform_limits
    {V : Type*} [UniformSpace V] [T2Space V] [Nonempty V]
    (f : ℕ → X → V) (chart : ∀ i, Y i → X) (S : ∀ i, Set (Y i))
    (v : ∀ i, Y i → V)
    (hlim : ∀ i, TendstoUniformlyOn (fun n y => f n (chart i y)) (v i) atTop (S i)) :
    ∃ g : X → V, ∀ i,
      EqOn (fun y => g (chart i y)) (v i) (S i) ∧
      TendstoUniformlyOn (fun n y => f n (chart i y))
        (fun y => g (chart i y)) atTop (S i) := by
  let g : X → V := fun x => limUnder atTop (fun n => f n x)
  have heq (i : κ) : EqOn (fun y => g (chart i y)) (v i) (S i) :=
    fun y hy => ((hlim i).tendsto_at hy).limUnder_eq
  exact ⟨g, fun i => ⟨heq i, (hlim i).congr_right (heq i).symm⟩⟩

/-- Nonnegativity survives local uniform convergence of an eventually
nonnegative real sequence, allowing a separate finite prefix in each patch. -/
theorem nonnegative_of_local_uniform_limits
    (f : ℕ → X → ℝ) (chart : ∀ i, Y i → X) (S : ∀ i, Set (Y i))
    (g : X → ℝ)
    (hlim : ∀ i, TendstoUniformlyOn (fun n y => f n (chart i y))
      (fun y => g (chart i y)) atTop (S i))
    (hpos : ∀ i, ∀ᶠ n in atTop, ∀ y ∈ S i, 0 ≤ f n (chart i y)) :
    ∀ x ∈ ⋃ i, chart i '' S i, 0 ≤ g x := by
  intro x hx
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
  exact ge_of_tendsto ((hlim i).tendsto_at hy) ((hpos i).mono (fun _ hn => hn y hy))

end RicciFlow.Analysis.Calculus.Compactness
