import IndexTheory.Index.S00aSpinLift
import IndexTheory.Index.ChartConvexCover
import Mathlib.Tactic.Linter

/-!
# S00a: a chart-convex good cover carrying whole-overlap spin lifts

Let `M` be a compact Hausdorff smooth `4`-manifold, `V a ∋ a` open sets and `T a b` smooth
`SO(4)`-valued transition functions on `V a ∩ V b`. `exists_liftCover` produces a finite open cover
`U` of `M` with
* every nonempty finite intersection of members in one chart source, with convex chart image
  (`ChartConvexCover.exists_chartConvexCover`);
* `U i ⊆ V (c i)`;
* on every whole overlap `U i ∩ U j`, a smooth spin lift `s i j` of `T (c i) (c j)`.

Construction (small oscillation). Choose closed `K a ⊆ V a` with `a ∈ interior (K a)` and finitely
many `a ∈ F` with the interiors covering `M`. For each point `x` let `O x` be the set of `y` such
that, for `a, b ∈ F` with `x ∈ K a ∩ K b`, `y` lies in the lift domain of `T a b` based at a spin
lift of `T a b x`, and `y ∉ K a` whenever `x ∉ K a`. Refine `O x ∩ interior (K a)`. If `U i` (inside
`O (x i) ∩ interior (K (c i))`) meets `U j`, then `x i ∈ K (c i) ∩ K (c j)`, so the single formula
`liftFrom` based at `x i` lifts `T (c i) (c j)` on all of `U i ∩ U j`.
-/

noncomputable section

namespace IndexTheory.Index.S00aCover

open Set Filter
open IndexTheory.Index.Spin4 IndexTheory.Index.S00aSpinLift
open scoped Manifold ContDiff Topology

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "O4" => E4 ≃ₗᵢ[ℝ] E4
local notation "I₄" => 𝓘(ℝ, E4)

/-- A set of points satisfying a fixed premise and an open condition is open. -/
theorem isOpen_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {S : Set X}
    (hS : IsOpen S) : IsOpen {y | p → y ∈ S} := by
  by_cases hp : p
  · convert hS using 1
    ext y
    simp [hp]
  · convert isOpen_univ using 1
    ext y
    simp [hp]

/-- A spin lift of a positive orthogonal map (and `1` otherwise). -/
def baseLift (R : O4) : CliffordSpin4 := by
  classical
  exact if h : LinearMap.det R.toLinearMap = 1 then
    Classical.choose (spinTangentIsometry_surjective_positive R h) else 1

theorem baseLift_spec {R : O4} (h : LinearMap.det R.toLinearMap = 1) :
    spinTangentIsometry (baseLift R) = R := by
  simp only [baseLift, h, ↓reduceDIte]
  exact Classical.choose_spec (spinTangentIsometry_surjective_positive R h)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I₄ ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Chart-convex good cover with whole-overlap spin lifts.** -/
theorem exists_liftCover (V : M → Set M) (hV : ∀ a, IsOpen (V a)) (haV : ∀ a, a ∈ V a)
    (T : M → M → M → O4)
    (hT : ∀ a b, ContMDiffOn I₄ 𝓘(ℝ, E4 →L[ℝ] E4) ∞ (fun y => orthogonalCLM (T a b y))
      (V a ∩ V b))
    (hdet : ∀ a b, ∀ y ∈ V a ∩ V b, LinearMap.det (T a b y).toLinearMap = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set M) (c : ι → M) (s : ι → ι → M → CliffordSpin4),
      (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, U i ⊆ V (c i)) ∧
      (∀ t : Finset ι, t.Nonempty → (⋂ i ∈ t, U i).Nonempty →
        ∃ a : M, (⋂ i ∈ t, U i) ⊆ (chartAt E4 a).source ∧
          Convex ℝ (extChartAt I₄ a '' ⋂ i ∈ t, U i)) ∧
      (∀ i j, ∀ y ∈ U i ∩ U j, spinTangentIsometry (s i j y) = T (c i) (c j) y) ∧
      (∀ i j, ContMDiffOn I₄ 𝓘(ℝ, SpinMatrix) ∞
        (fun y => (spinMatrixRepresentation (s i j y) : SpinMatrix)) (U i ∩ U j)) := by
  classical
  -- closed neighbourhoods inside the coframe domains, and a finite subcover of their interiors
  have hK : ∀ a : M, ∃ K : Set M, K ∈ 𝓝 a ∧ IsClosed K ∧ K ⊆ V a :=
    fun a => exists_mem_nhds_isClosed_subset ((hV a).mem_nhds (haV a))
  choose K hKn hKc hKV using hK
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun a => interior (K a))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hKn x)⟩)
  -- lift domains based at a point
  let s0 : M → M → M → CliffordSpin4 := fun a b x => baseLift (T a b x)
  let D : M → M → M → Set M := fun a b x => V a ∩ V b ∩ liftDomain (s0 a b x) (T a b)
  have hDo : ∀ a b x, IsOpen (D a b x) := fun a b x =>
    isOpen_inter_liftDomain _ ((hV a).inter (hV b)) (hT a b)
  have hDx : ∀ a b x, x ∈ V a ∩ V b → x ∈ D a b x := fun a b x hx =>
    ⟨hx, mem_liftDomain_of_tangent _ _ (baseLift_spec (hdet a b x hx))⟩
  -- the small-oscillation neighbourhoods
  let O : M → Set M := fun x =>
    (⋂ a ∈ F, ⋂ b ∈ F, {y | x ∈ K a → x ∈ K b → y ∈ D a b x}) ∩
      ⋂ a ∈ F, {y | x ∉ K a → y ∈ (K a)ᶜ}
  have hOo : ∀ x, IsOpen (O x) := by
    intro x
    refine IsOpen.inter (isOpen_biInter_finset fun a _ => isOpen_biInter_finset fun b _ => ?_)
      (isOpen_biInter_finset fun a _ => isOpen_setOf_imp _ (hKc a).isOpen_compl)
    have h := isOpen_setOf_imp (x ∈ K a) (isOpen_setOf_imp (x ∈ K b) (hDo a b x))
    simpa only [mem_ofPred_eq] using h
  have hOx : ∀ x, x ∈ O x := by
    intro x
    refine ⟨mem_iInter₂.2 fun a _ => mem_iInter₂.2 fun b _ => ?_, mem_iInter₂.2 fun a _ => ?_⟩
    · intro ha hb
      exact hDx a b x ⟨hKV a ha, hKV b hb⟩
    · intro ha
      exact ha
  -- the refined cover
  let W : M × F → Set M := fun p => O p.1 ∩ interior (K p.2)
  have hWo : ∀ p, IsOpen (W p) := fun p => (hOo p.1).inter isOpen_interior
  have hWc : ⋃ p, W p = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨a, haF, hya⟩ : ∃ a ∈ F, y ∈ interior (K a) := by
      simpa only [mem_iUnion, exists_prop] using hF (mem_univ y)
    exact mem_iUnion.2 ⟨(y, ⟨a, haF⟩), hOx y, hya⟩
  obtain ⟨ι, hι, U, hUo, hUc, hUW, hUconv⟩ :=
    ChartConvexCover.exists_chartConvexCover (I := I₄) W hWo hWc
  choose k hk using hUW
  let x : ι → M := fun i => (k i).1
  let c : ι → M := fun i => ((k i).2 : M)
  have hcF : ∀ i, c i ∈ F := fun i => (k i).2.2
  have hUO : ∀ i, U i ⊆ O (x i) := fun i => (hk i).trans inter_subset_left
  have hUK : ∀ i, U i ⊆ K (c i) :=
    fun i => (hk i).trans (inter_subset_right.trans interior_subset)
  -- the key point: a member meeting another sees both coframe neighbourhoods at its base point
  have hbase : ∀ i j, ∀ y ∈ U i ∩ U j, y ∈ D (c i) (c j) (x i) := by
    intro i j y hy
    have hyO := hUO i hy.1
    have hmem : ∀ l, y ∈ U l → l = i ∨ l = j → x i ∈ K (c l) := by
      intro l hyl _
      by_contra hn
      have h2 := mem_iInter₂.1 hyO.2 (c l) (hcF l) hn
      exact h2 (hUK l hyl)
    exact mem_iInter₂.1 (mem_iInter₂.1 hyO.1 (c i) (hcF i)) (c j) (hcF j)
      (hmem i hy.1 (Or.inl rfl)) (hmem j hy.2 (Or.inr rfl))
  refine ⟨ι, hι, U, c, fun i j => liftFrom (s0 (c i) (c j) (x i)) (T (c i) (c j)), hUo,
    fun y => ?_, fun i => (hUK i).trans (hKV (c i)), hUconv, ?_, ?_⟩
  · have hy : y ∈ ⋃ i, U i := by rw [hUc]; exact mem_univ y
    exact mem_iUnion.1 hy
  · intro i j y hy
    have hD := hbase i j y hy
    exact liftFrom_tangent _ _ (hdet _ _ y hD.1) hD.2
  · intro i j y hy
    have hD := hbase i j y hy
    have hTy := ((hT (c i) (c j)) y hD.1).contMDiffAt
      (((hV (c i)).inter (hV (c j))).mem_nhds hD.1)
    exact (contMDiffAt_liftFrom _ hTy hD.2).contMDiffWithinAt

end IndexTheory.Index.S00aCover

#lint- only unusedArguments simpNF checkType synTaut
