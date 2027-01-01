/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The Euclidean heat operator and time-dependent scalar products

ER-MODEL-zero-initial-entropy: scalar PDE data only. No assertion about
canonical Ricci-flow kernel entropies or heat-kernel existence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
open Laplacian InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Actual flat heat operator, with the Euclidean trace - of - Hessian Laplacian. -/
def heatOperator (u : ℝ → V → ℝ) (t : ℝ) (x : V) : ℝ :=
  deriv (fun s => u s x) t - (laplacian (u t) : V → ℝ) x

/-- Multiplying a heat solution by a time amplitude leaves only its time derivative. -/
theorem heatOperator_time_mul {A : ℝ → ℝ} {a' t : ℝ} (hA : HasDerivAt A a' t)
    {G : ℝ → V → ℝ} (hGt : ∀ x, HasDerivAt (fun s => G s x)
      ((laplacian (G t) : V → ℝ) x) t) (hGs : ContDiff ℝ 2 (G t)) (x : V) :
    heatOperator (fun s y => A s * G s y) t x = a' * G t x := by
  unfold heatOperator
  rw [(hA.fun_mul (hGt x)).deriv]
  change a' * G t x + A t * (laplacian (G t) : V → ℝ) x -
    (laplacian (A t • G t) : V → ℝ) x = _
  rw [laplacian_smul _ hGs.contDiffAt]
  simp only [smul_eq_mul]
  ring

end DifferentialGeometry.Analysis.Parabolic.Euclidean
namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
open Filter Laplacian
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Equality of time germs as actual spatial functions preserves the heat operator. -/
theorem heatOperator_congr_time {u v : ℝ → V → ℝ} {t : ℝ}
    (h : u =ᶠ[𝓝 t] v) (x : V) : heatOperator u t x = heatOperator v t x := by
  have hpoint : (fun s => u s x) =ᶠ[𝓝 t] (fun s => v s x) :=
    h.mono fun s hs => congrFun hs x
  have hd := hpoint.deriv_eq
  have hs := h.self_of_nhds
  unfold heatOperator
  rw [hd, hs]

end DifferentialGeometry.Analysis.Parabolic.Euclidean
