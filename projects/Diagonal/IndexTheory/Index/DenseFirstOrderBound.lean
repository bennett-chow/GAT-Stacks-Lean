import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.Linter
noncomputable section
namespace IndexTheory.Index.DenseFirstOrderBound
/-- A finite first-order estimate passes through the actual dense smooth
embedding when all four original maps are continuous and their smooth laws
are proved. No regularity gain or estimate is assumed at the completed level. -/
theorem from_smooth_agreements {A X Y Z W V : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedAddCommGroup W] [NormedAddCommGroup V]
    (e : A → X) (he : DenseRange e)
    (r : X → Y) (δ : X → Z) (d : X → W) (i : X → V)
    (hr : Continuous r) (hδ : Continuous δ) (hd : Continuous d) (hi : Continuous i)
    (r₀ : A → Y) (δ₀ : A → Z) (d₀ : A → W) (i₀ : A → V)
    (her : ∀ a, r (e a)=r₀ a) (heδ : ∀ a, δ (e a)=δ₀ a)
    (hed : ∀ a, d (e a)=d₀ a) (hei : ∀ a, i (e a)=i₀ a)
    (hbound : ∃ K : ℝ, 0<K ∧ ∀ a, ‖r₀ a‖≤K*(‖δ₀ a‖+‖d₀ a‖+‖i₀ a‖)) :
    ∃ K : ℝ, 0<K ∧ ∀ x, ‖r x‖≤K*(‖δ x‖+‖d x‖+‖i x‖) := by
  obtain ⟨K,hK,hbound⟩ := hbound
  refine ⟨K,hK,?_⟩
  apply isClosed_property he (isClosed_le hr.norm (continuous_const.mul ((hδ.norm.add hd.norm).add hi.norm)))
  intro a
  dsimp only [Pi.mul_apply,Pi.add_apply]
  rw [her,heδ,hed,hei]
  exact hbound a
/-- Lowering a continuous closed-range-valued map through the original
ambient inclusion preserves the actual topology and literal subtype value. -/
theorem lower_subtype_continuous {X Z V : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace V]
    (p : Z → Prop) (f : X → Subtype p) (i : Z → V)
    (hf : Continuous f) (hi : Continuous i) :
    Continuous (fun x => i (f x).1) := hi.comp (continuous_subtype_val.comp hf)
end IndexTheory.Index.DenseFirstOrderBound
#lint- only unusedArguments simpNF synTaut
