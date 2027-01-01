import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ResidualBoundDenseExtension

/-- A residual a priori inequality passes to dense completions because all
three literal output maps are continuous. The smooth inequality is explicit;
this generic step makes no claim to produce it. -/
theorem extend_residual_bound
    {A E V W Z S T : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    (eA : S → A) (eE : T → E) (hA : DenseRange eA) (hE : DenseRange eE)
    (i : E → V) (D : A × E → W) (F : A × E → Z)
    (hi : Continuous i) (hD : Continuous D) (hF : Continuous F)
    (K : ℝ)
    (hs : ∀ a s, ‖i (eE s)‖ ^ 2 ≤ 2 * ‖D (eA a,eE s)‖ ^ 2 + K +
      2 * ‖F (eA a,eE s)‖ ^ 2) :
    ∀ a s, ‖i s‖ ^ 2 ≤ 2 * ‖D (a,s)‖ ^ 2 + K + 2 * ‖F (a,s)‖ ^ 2 := by
  have hc : IsClosed {p : A × E | ‖i p.2‖ ^ 2 ≤
      2 * ‖D p‖ ^ 2 + K + 2 * ‖F p‖ ^ 2} :=
    isClosed_le ((hi.comp continuous_snd).norm.pow 2)
      (((hD.norm.pow 2).const_mul 2).add continuous_const |>.add
        ((hF.norm.pow 2).const_mul 2))
  have h := isClosed_property (hA.prodMap hE) hc (fun p : S × T => hs p.1 p.2)
  exact fun a s => h (a,s)

/-- On a literal zero-Dirac, fixed-curvature fiber the residual estimate
becomes a uniform physical norm bound. -/
theorem norm_sq_le_on_fiber
    {A E V W Z : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedAddCommGroup Z]
    (i : E → V) (D : A × E → W) (F : A × E → Z) (K : ℝ)
    (h : ∀ a s, ‖i s‖ ^ 2 ≤ 2 * ‖D (a,s)‖ ^ 2 + K + 2 * ‖F (a,s)‖ ^ 2)
    {a : A} {s : E} {η : Z} (hD : D (a,s)=0) (hF : F (a,s)=η) :
    ‖i s‖ ^ 2 ≤ K + 2*‖η‖^2 := by
  simpa only [hD,hF,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] using h a s

end IndexTheory.Index.ResidualBoundDenseExtension
#lint- only unusedArguments simpNF synTaut
