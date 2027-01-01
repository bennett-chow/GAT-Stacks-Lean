import IndexTheory.Index.CurvatureSolutionRecovery
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.BoundedSolutionCompactness
open Set Filter Topology
variable {P E F Z A V : Type*}
  [NormedAddCommGroup P] [NormedAddCommGroup E]
  [Zero F] [Norm A] [Norm V]

/-- Kernel precompactness and a genuine same-subsequence reconstruction produce
full nonlinear solution subsequences. The coefficient and L2 bounds remain
literal hypotheses, not inferred from boundedness of the parameter. -/
theorem solution_subsequence
    (D : A → E → F) (coefficient : P → A) (toL2 : E → V)
    (G : P × E → F) (f1 : P × E → Z) (u : E) (η : Z)
    (hG : G=fun x => D (coefficient x.1) (u+x.2))
    (hcompact : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B →
      ∀ a : ℕ → A, (∀ n, ‖a n‖ ≤ R) →
      ∀ s : ℕ → E, (∀ n, ‖toL2 (s n)‖ ≤ B) →
      (∀ n, D (a n) (s n)=0) →
      ∃ (φ : ℕ → ℕ) (w : E), StrictMono φ ∧
        Tendsto (fun n => s (φ n)) atTop (𝓝 w))
    (hrecover : ∀ x : ℕ → P × E, (∀ n, G (x n)=0 ∧ f1 (x n)=η) →
      ∀ (φ : ℕ → ℕ) (w : E),
      Tendsto (fun n => u+(x (φ n)).2) atTop (𝓝 w) →
      ∃ y : P × E, G y=0 ∧ f1 y=η ∧
        Tendsto (fun n => x (φ n)) atTop (𝓝 y))
    (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (x : ℕ → P × E)
    (hcoef : ∀ n, ‖coefficient (x n).1‖ ≤ R)
    (hL2 : ∀ n, ‖toL2 (u+(x n).2)‖ ≤ B)
    (hx : ∀ n, G (x n)=0 ∧ f1 (x n)=η) :
    ∃ (φ : ℕ → ℕ) (y : P × E), StrictMono φ ∧
      G y=0 ∧ f1 y=η ∧ Tendsto (fun n => x (φ n)) atTop (𝓝 y) := by
  have hD (n : ℕ) : D (coefficient (x n).1) (u+(x n).2)=0 := by
    simpa only [hG] using (hx n).1
  obtain ⟨φ,w,hφ,hw⟩ := hcompact R B hR hB
    (fun n => coefficient (x n).1) hcoef (fun n => u+(x n).2) hL2 hD
  obtain ⟨y,hy1,hy2,hlim⟩ := hrecover x hx φ w hw
  exact ⟨φ,y,hφ,hy1,hy2,hlim⟩

/-- Actual uniform bounds on the entire fixed-parameter solution set imply
compactness of that literal set in the original product topology. -/
theorem isCompact_solution_set
    (D : A → E → F) (coefficient : P → A) (toL2 : E → V)
    (G : P × E → F) (f1 : P × E → Z) (u : E) (η : Z)
    (hG : G=fun x => D (coefficient x.1) (u+x.2))
    (hcompact : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B →
      ∀ a : ℕ → A, (∀ n, ‖a n‖ ≤ R) →
      ∀ s : ℕ → E, (∀ n, ‖toL2 (s n)‖ ≤ B) →
      (∀ n, D (a n) (s n)=0) →
      ∃ (φ : ℕ → ℕ) (w : E), StrictMono φ ∧
        Tendsto (fun n => s (φ n)) atTop (𝓝 w))
    (hrecover : ∀ x : ℕ → P × E, (∀ n, G (x n)=0 ∧ f1 (x n)=η) →
      ∀ (φ : ℕ → ℕ) (w : E),
      Tendsto (fun n => u+(x (φ n)).2) atTop (𝓝 w) →
      ∃ y : P × E, G y=0 ∧ f1 y=η ∧
        Tendsto (fun n => x (φ n)) atTop (𝓝 y))
    (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hbound : ∀ x : P × E, G x=0 → f1 x=η →
      ‖coefficient x.1‖ ≤ R ∧ ‖toL2 (u+x.2)‖ ≤ B) :
    IsCompact {x : P × E | G x=0 ∧ f1 x=η} := by
  apply IsSeqCompact.isCompact
  intro x hx
  obtain ⟨φ,y,hφ,hy1,hy2,hlim⟩ := solution_subsequence
    D coefficient toL2 G f1 u η hG hcompact hrecover R B hR hB x
    (fun n => (hbound (x n) (hx n).1 (hx n).2).1)
    (fun n => (hbound (x n) (hx n).1 (hx n).2).2) hx
  exact ⟨y,⟨hy1,hy2⟩,φ,hφ,hlim⟩
end IndexTheory.Index.BoundedSolutionCompactness
#lint- only unusedArguments simpNF synTaut
