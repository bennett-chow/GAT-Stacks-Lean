/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.LocalLimitGluing
import RicciFlow.Analysis.Calculus.MixedJetCongruence
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorCommutation

/-! # The same global scalar limit carries all local jets and equations -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus RicciFlow.Analysis.Calculus.Compactness
variable {X E κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Local limits of one global sequence glue to one function whose coordinate
restrictions carry the actual smooth jets and actual limiting PDEs. -/
theorem exists_glued_smooth_equation_limit
    (f : ℕ → X → ℝ) (chart : κ → ℝ × E → X)
    (a b : κ → ℝ) (U : κ → Set E) (hU : ∀ i, IsOpen (U i))
    (v : κ → ℝ → E → ℝ) (e : ι → E)
    (A : κ → ℝ → E → Matrix ι ι ℝ) (drift : κ → ℝ → E → E)
    (c : κ → ℝ → E → ℝ)
    (hsmooth : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (v i)) (Icc (a i) (b i) ×ˢ U i))
    (hlim : ∀ i, TendstoUniformlyOn (fun n p => f n (chart i p))
      (Function.uncurry (v i)) atTop (Icc (a i) (b i) ×ˢ U i))
    (hjets : ∀ i k m, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun t => f n (chart i (t, y)))
          (Icc (a i) (b i)) p.1) p.2)
      (fun p => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun t => v i t y)
          (Icc (a i) (b i)) p.1) p.2)
      atTop (Icc (a i) (b i) ×ˢ U i))
    (hPDE : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ U i,
      cylinderOperator (a i) (b i) e (A i) (drift i) (v i) t x = c i t x * v i t x) :
    ∃ g : X → ℝ, ∀ i,
      EqOn (fun p => g (chart i p)) (Function.uncurry (v i)) (Icc (a i) (b i) ×ˢ U i) ∧
      ContDiffOn ℝ ∞ (fun p => g (chart i p)) (Icc (a i) (b i) ×ˢ U i) ∧
      TendstoUniformlyOn (fun n p => f n (chart i p))
        (fun p => g (chart i p)) atTop (Icc (a i) (b i) ×ˢ U i) ∧
      (∀ k m, TendstoUniformlyOn
        (fun n p => iteratedFDeriv ℝ m
          (fun y => iteratedDerivWithin k (fun t => f n (chart i (t, y)))
            (Icc (a i) (b i)) p.1) p.2)
        (fun p => iteratedFDeriv ℝ m
          (fun y => iteratedDerivWithin k (fun t => g (chart i (t, y)))
            (Icc (a i) (b i)) p.1) p.2)
        atTop (Icc (a i) (b i) ×ˢ U i)) ∧
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ U i,
        cylinderOperator (a i) (b i) e (A i) (drift i)
          (fun s y => g (chart i (s, y))) t x = c i t x * g (chart i (t, x)) := by
  obtain ⟨g, hg⟩ := exists_global_limit_of_local_uniform_limits f chart
    (fun i => Icc (a i) (b i) ×ˢ U i) (fun i => Function.uncurry (v i)) hlim
  refine ⟨g, fun i => ⟨(hg i).1, (hsmooth i).congr (hg i).1, (hg i).2, ?_, ?_⟩⟩
  · intro k m
    apply (hjets i k m).congr_right
    intro p hp
    exact (mixed_jet_congr_on_cylinder (f := fun t x => g (chart i (t, x)))
      (g := v i) (hU i) (by simpa only [Function.uncurry_def] using (hg i).1) k m hp.1 hp.2).symm
  · intro t ht x hx
    rw [cylinderOperator_congr_on (hU i) e (A i) (drift i)
      (fun s y => g (chart i (s, y))) (v i)
      (fun s hs y hy => (hg i).1 (x := (s, y)) ⟨hs, hy⟩) ht hx]
    have heq : g (chart i (t, x)) = v i t x := (hg i).1 ⟨ht, hx⟩
    rw [heq]
    exact hPDE i t ht x hx

end RicciFlow.Analysis.Parabolic.LocalCylinder
