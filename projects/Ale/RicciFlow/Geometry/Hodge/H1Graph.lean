/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ClosedOperators
import Mathlib.Analysis.InnerProductSpace.ProdL2
/-!
# The actual joint d/delta graph completion

In every form degree, close the image of the actual smooth jet `(alpha,d alpha,
delta alpha)` in the Hilbert direct sum of the three actual L2 completions.
The resulting Hilbert space has its own proved dense smooth core. The value
projection is injective because the joint closure lies in each of the separately
proved closed operator graphs. Its norm squared is exactly the sum of the three
squared L2 norms. Degree-zero delta is the everywhere-defined zero operator.

This constructs the minimal joint graph completion. It does not identify that
closure with the intersection of the two full closed domains or maximal adjoint
domains. Its identification with a covariant first-order completion uses the
separate two-sided geometric Gaffney estimates.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- Degree-zero codifferential is zero; positive degrees use the actual geometric operator. -/
def codifferentialInDegree (g : SmoothRiemannianMetric I M) :
    (k : ℕ) → DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M (k - 1)
  | 0 => 0
  | k + 1 => codifferentialLinear g k

/-- The closed L2 codifferential in every degree, with the zero operator in degree zero. -/
def codifferentialL2InDegree (g : SmoothRiemannianMetric I M) :
    (k : ℕ) → FormL2 g k →ₗ.[ℝ] FormL2 g (k - 1)
  | 0 => 0
  | k + 1 => codifferentialL2 g k

/-- The all-degree codifferential has a closed graph, including degree zero. -/
theorem codifferentialL2InDegree_isClosed (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (codifferentialL2InDegree g k).IsClosed := by
  cases k with
  | zero =>
    change IsClosed ((0 : FormL2 g 0 →ₗ.[ℝ] FormL2 g 0).graph : Set (FormL2 g 0 × FormL2 g 0))
    have he : ((0 : FormL2 g 0 →ₗ.[ℝ] FormL2 g 0).graph : Set (FormL2 g 0 × FormL2 g 0)) =
        {z : FormL2 g 0 × FormL2 g 0 | z.2 = 0} := by
      ext z
      simp [LinearPMap.mem_graph_iff, eq_comm]
    rw [he]
    exact isClosed_eq continuous_snd continuous_const
  | succ k => exact codifferentialL2_isClosed g k

omit [I.Boundaryless] in
/-- Every smooth form lies in the all-degree closed codifferential domain. -/
theorem toFormL2_mem_codifferentialL2InDegree_domain
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
    toFormL2 g k α ∈ (codifferentialL2InDegree g k).domain := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ k => exact toFormL2_mem_codifferentialL2_domain g α

omit [I.Boundaryless] in
/-- The closed all-degree operator agrees with the actual smooth codifferential. -/
theorem codifferentialL2InDegree_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (hα : toFormL2 g k α ∈ (codifferentialL2InDegree g k).domain) :
    codifferentialL2InDegree g k ⟨toFormL2 g k α, hα⟩ =
      toFormL2 g (k - 1) (codifferentialInDegree g k α) := by
  cases k with
  | zero => simp [codifferentialL2InDegree, codifferentialInDegree]
  | succ k => exact codifferentialL2_apply g α hα

/-- Hilbert direct sum of the value, exterior derivative, and codifferential spaces. -/
abbrev HodgeJet (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  WithLp 2 (FormL2 g k × WithLp 2 (FormL2 g (k + 1) × FormL2 g (k - 1)))

/-- The actual smooth value/d/delta jet as a linear map. -/
def smoothHodgeJet (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] HodgeJet g k :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((toFormL2 g k).prod ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
      (((toFormL2 g (k + 1)).comp (exteriorDerivativeLinearMap (IM := I) k)).prod
        ((toFormL2 g (k - 1)).comp (codifferentialInDegree g k)))))

/-- The value component is the actual smooth L2 embedding. -/
theorem smoothHodgeJet_value (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    (smoothHodgeJet g k α).fst = toFormL2 g k α := rfl

/-- The derivative component uses the actual exterior derivative. -/
theorem smoothHodgeJet_d (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    (smoothHodgeJet g k α).snd.fst = toFormL2 g (k + 1) (exteriorDerivative α) := rfl

/-- The codifferential component uses the actual geometric operator. -/
theorem smoothHodgeJet_delta (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    (smoothHodgeJet g k α).snd.snd = toFormL2 g (k - 1) (codifferentialInDegree g k α) := rfl

/-- Closure of the actual joint smooth graph in the Hilbert direct sum. -/
def hodgeGraphSubmodule (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Submodule ℝ (HodgeJet g k) := (LinearMap.range (smoothHodgeJet g k)).topologicalClosure

/-- The Hilbert space given by the minimal joint smooth d/delta graph completion. -/
abbrev FormH1 (g : SmoothRiemannianMetric I M) (k : ℕ) := hodgeGraphSubmodule g k

instance (g : SmoothRiemannianMetric I M) (k : ℕ) : CompleteSpace (FormH1 g k) :=
  inferInstanceAs (CompleteSpace (LinearMap.range (smoothHodgeJet g k)).topologicalClosure)

/-- Canonical linear map from actual smooth forms into the joint completion. -/
def toFormH1 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] FormH1 g k :=
  (smoothHodgeJet g k).codRestrict (hodgeGraphSubmodule g k)
    (fun α => (LinearMap.range (smoothHodgeJet g k)).le_topologicalClosure ⟨α, rfl⟩)

/-- The continuous L2 value projection, proved injective below. -/
def FormH1.value (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FormH1 g k →L[ℝ] FormL2 g k :=
  (WithLp.fstL 2 ℝ _ _).comp (hodgeGraphSubmodule g k).subtypeL

/-- The continuous exterior-derivative projection of the joint completion. -/
def FormH1.d (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FormH1 g k →L[ℝ] FormL2 g (k + 1) :=
  (WithLp.fstL 2 ℝ _ _).comp
    ((WithLp.sndL 2 ℝ _ _).comp (hodgeGraphSubmodule g k).subtypeL)

/-- The continuous codifferential projection of the joint completion. -/
def FormH1.delta (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FormH1 g k →L[ℝ] FormL2 g (k - 1) :=
  (WithLp.sndL 2 ℝ _ _).comp
    ((WithLp.sndL 2 ℝ _ _).comp (hodgeGraphSubmodule g k).subtypeL)

/-- Actual smooth forms are a joint core by density in this particular completion. -/
theorem toFormH1_denseRange (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DenseRange (toFormH1 g k) := by
  change DenseRange (Set.inclusion (show Set.range (smoothHodgeJet g k) ⊆
    closure (Set.range (smoothHodgeJet g k)) from subset_closure) ∘
    Set.rangeFactorization (smoothHodgeJet g k))
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

/-- The smooth joint norm is exactly the actual geometric first-order energy. -/
theorem toFormH1_norm_sq (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    ‖toFormH1 g k α‖^2 = l2Pairing g k α α +
      (l2Pairing g (k + 1) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g (k - 1) (codifferentialInDegree g k α) (codifferentialInDegree g k α)) := by
  change ‖smoothHodgeJet g k α‖^2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    smoothHodgeJet_value, smoothHodgeJet_d, smoothHodgeJet_delta,
    toFormL2_norm_sq, toFormL2_norm_sq, toFormL2_norm_sq]

/-- The joint completion lies in the actual closed exterior-derivative graph. -/
theorem FormH1.mem_exteriorDerivative_graph (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u : FormH1 g k) :
    (value g k u, d g k u) ∈ (exteriorDerivativeL2 g k).graph := by
  have hc : IsClosed {z : HodgeJet g k |
      (z.fst, z.snd.fst) ∈ (exteriorDerivativeL2 g k).graph} :=
    (exteriorDerivativeL2_isClosed g k).preimage
      ((WithLp.continuous_fst ..).prodMk ((WithLp.continuous_fst ..).comp
        (WithLp.continuous_snd ..)))
  have hs : Set.range (smoothHodgeJet g k) ⊆ {z : HodgeJet g k |
      (z.fst, z.snd.fst) ∈ (exteriorDerivativeL2 g k).graph} := by
    rintro _ ⟨α, rfl⟩
    rw [Set.mem_ofPred_eq, smoothHodgeJet_value, smoothHodgeJet_d]
    exact (LinearPMap.mem_graph_iff _).2
      ⟨⟨toFormL2 g k α, toFormL2_mem_exteriorDerivativeL2_domain g α⟩,
        rfl, exteriorDerivativeL2_apply g α _⟩
  exact closure_minimal hs hc u.property

/-- The joint completion lies in the actual closed codifferential graph. -/
theorem FormH1.mem_codifferential_graph (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u : FormH1 g k) :
    (value g k u, delta g k u) ∈ (codifferentialL2InDegree g k).graph := by
  have hc : IsClosed {z : HodgeJet g k |
      (z.fst, z.snd.snd) ∈ (codifferentialL2InDegree g k).graph} :=
    (codifferentialL2InDegree_isClosed g k).preimage
      ((WithLp.continuous_fst ..).prodMk ((WithLp.continuous_snd ..).comp
        (WithLp.continuous_snd ..)))
  have hs : Set.range (smoothHodgeJet g k) ⊆ {z : HodgeJet g k |
      (z.fst, z.snd.snd) ∈ (codifferentialL2InDegree g k).graph} := by
    rintro _ ⟨α, rfl⟩
    rw [Set.mem_ofPred_eq, smoothHodgeJet_value, smoothHodgeJet_delta]
    exact (LinearPMap.mem_graph_iff _).2
      ⟨⟨toFormL2 g k α, toFormL2_mem_codifferentialL2InDegree_domain g α⟩,
        rfl, codifferentialL2InDegree_apply g α _⟩
  exact closure_minimal hs hc u.property

/-- The joint completion has a faithful L2 value realization. -/
theorem FormH1.value_injective (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (value g k) := by
  apply (value g k).ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hv : value g k u = 0 := hu
  have hd := (exteriorDerivativeL2 g k).graph_fst_eq_zero_snd
    (mem_exteriorDerivative_graph g k u) hv
  have hc := (codifferentialL2InDegree g k).graph_fst_eq_zero_snd
    (mem_codifferential_graph g k u) hv
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hv
  · apply (WithLp.equiv 2 _).injective
    exact Prod.ext hd hc

/-- The L2 value of an embedded smooth form is its actual L2 embedding. -/
theorem FormH1.value_toFormH1 (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) : value g k (toFormH1 g k α) = toFormL2 g k α := rfl

/-- The completed derivative agrees with the actual smooth operator. -/
theorem FormH1.d_toFormH1 (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    d g k (toFormH1 g k α) = toFormL2 g (k + 1) (exteriorDerivative α) := rfl

/-- The completed codifferential agrees with the actual smooth operator. -/
theorem FormH1.delta_toFormH1 (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) :
    delta g k (toFormH1 g k α) = toFormL2 g (k - 1) (codifferentialInDegree g k α) := rfl

/-- The joint completed norm is the sum of the actual three squared L2 norms. -/
theorem FormH1.norm_sq (g : SmoothRiemannianMetric I M) {k : ℕ} (u : FormH1 g k) :
    ‖u‖^2 = ‖value g k u‖^2 + (‖d g k u‖^2 + ‖delta g k u‖^2) := by
  change ‖(u : HodgeJet g k)‖^2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- The faithful value image contains a dense smooth L2 core. -/
theorem FormH1.value_denseRange (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DenseRange (value g k) :=
  (toFormL2_denseRange g k).mono (by
    rintro _ ⟨α, rfl⟩
    exact ⟨toFormH1 g k α, rfl⟩)

/-- The map of actual smooth forms to their joint completion is injective. -/
theorem toFormH1_injective (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (toFormH1 g k) := by
  intro α β h
  apply toFormL2_injective g k
  exact congrArg (FormH1.value g k) h

end DifferentialGeometry.DifferentialForm
