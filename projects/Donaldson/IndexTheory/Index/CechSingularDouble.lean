import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary
import Mathlib.Tactic.Linter

/-!
# S00a, G4 (part 1): the Čech–singular double complex, combinatorial layer

Let `U : ι → Set X` be a family of subsets of a topological space `X`. We work with integer
functions on pairs `(σ, s)` of a Čech index tuple `σ : Fin (p + 1) → ι` and an ambient singular
simplex `s` of `X`; only pairs whose simplex image lies in `cov U σ` matter ("carried pairs").

* `cechD`: the Čech coboundary `(cechD c) τ s = ∑ j, (-1)^j c (τ ∘ j.succAbove) s`;
* `simplexCoboundary`: the singular coboundary `(δ f) s = ∑ j, (-1)^j f (face j s)`;
* `cechD_cechD`, `simplexCoboundary_simplexCoboundary`: both square to zero
  (`alternating_sum_sq_eq_zero`, from the simplicial identities);
* `cechD_vertD`: the two coboundaries commute;
* `exists_eq_cechD`, `exists_eq_small`: the rows are exact on carried pairs, via the contracting
  homotopy `c ↦ (τ, s) ↦ c (Fin.cons i τ) s` for an index `i` with `image s ⊆ U i`.
-/

noncomputable section

open CategoryTheory DifferentialGeometry.Topology Set
open scoped Simplicial

namespace IndexTheory.Index.CechSingular

universe u v

/-! ### Alternating sums of faces square to zero -/

/-- For any family of face maps satisfying the simplicial identity `∂ᵢ ∂ⱼ₊₁ = ∂ⱼ ∂ᵢ` (`i ≤ j`),
the alternating coboundary of integer functions squares to zero. -/
theorem alternating_sum_sq_eq_zero {F : ℕ → Type*} (face : ∀ n, Fin (n + 2) → F (n + 1) → F n)
    (hface : ∀ n (i j : Fin (n + 2)), i ≤ j → ∀ x,
      face n i (face (n + 1) j.succ x) = face n j (face (n + 1) i.castSucc x))
    (n : ℕ) (f : F n → ℤ) (x : F (n + 2)) :
    ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) *
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * f (face n k (face (n + 1) j x)) = 0 := by
  set t : Fin (n + 3) × Fin (n + 2) → ℤ := fun p =>
    (-1 : ℤ) ^ (p.1 : ℕ) * ((-1 : ℤ) ^ (p.2 : ℕ) * f (face n p.2 (face (n + 1) p.1 x))) with ht
  have hsum : ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) *
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * f (face n k (face (n + 1) j x)) = ∑ p, t p := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.mul_sum, ht]
  rw [hsum]
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => (p.1 : ℕ) ≤ p.2)
  rw [← Finset.sum_add_sum_compl S, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun p => (⟨p.2 + 1, by omega⟩, ⟨min p.1 (n + 1), by omega⟩))
    (fun p => (⟨p.2, by omega⟩, ⟨p.1 - 1, by omega⟩)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hp ⊢
    simp only [not_le]
    omega
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_le] at hp ⊢
    omega
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have := p.2.isLt
    ext
    · simp only
      omega
    · simp
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, not_le] at hp
    ext <;> simp <;> omega
  · rintro ⟨j, k⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hj : (j : ℕ) < n + 2 := lt_of_le_of_lt hp k.isLt
    have hmin : min (j : ℕ) (n + 1) = j := min_eq_left (by omega)
    have hface' := hface n ⟨j, hj⟩ k (by simpa [Fin.le_def] using hp) x
    have e1 : (⟨(k : ℕ) + 1, by omega⟩ : Fin (n + 3)) = k.succ := Fin.ext rfl
    have e2 : (⟨min (j : ℕ) (n + 1), by omega⟩ : Fin (n + 2)) = ⟨j, hj⟩ := Fin.ext hmin
    have e3 : (Fin.castSucc (⟨j, hj⟩ : Fin (n + 2))) = j := Fin.ext rfl
    simp only [ht, e1, e2]
    rw [hface', e3]
    simp only [Fin.val_succ, pow_succ]
    ring

/-- The simplicial identity for the coface maps `Fin.succAbove`. -/
theorem succAbove_succAbove_comm {n : ℕ} (i j : Fin (n + 2)) (hij : i ≤ j) (k : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [Fin.le_def] at hij
  simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all <;> omega

/-- Prepending an index commutes with deleting a later index. -/
theorem cons_comp_succ_succAbove {α : Type*} {n : ℕ} (i : α) (σ : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    (Fin.cons i σ : Fin (n + 2) → α) ∘ j.succ.succAbove = Fin.cons i (σ ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp [Fin.succ_succAbove_succ]

/-- Deleting the prepended index recovers the tuple. -/
theorem cons_comp_zero_succAbove {α : Type*} {n : ℕ} (i : α) (σ : Fin (n + 1) → α) :
    (Fin.cons i σ : Fin (n + 2) → α) ∘ (0 : Fin (n + 2)).succAbove = σ := by
  funext k
  simp

/-! ### Čech tuples -/

section Tuples

variable {X : Type u} {ι : Type v}

/-- The intersection `U (σ 0) ∩ ⋯ ∩ U (σ (n-1))` of the members indexed by a tuple. -/
def cov (U : ι → Set X) {n : ℕ} (σ : Fin n → ι) : Set X := {x | ∀ k, x ∈ U (σ k)}

/-- The Čech coboundary of an integer function of a tuple and an auxiliary argument. -/
def cechD {A : Type*} {p : ℕ} (c : (Fin (p + 1) → ι) → A → ℤ) (τ : Fin (p + 2) → ι) (a : A) :
    ℤ :=
  ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) * c (τ ∘ j.succAbove) a

/-- The Čech coboundary squares to zero. -/
theorem cechD_cechD {A : Type*} {p : ℕ} (c : (Fin (p + 1) → ι) → A → ℤ) :
    cechD (cechD c) = 0 := by
  funext τ a
  exact alternating_sum_sq_eq_zero (F := fun n => Fin (n + 1) → ι)
    (fun n j τ => τ ∘ j.succAbove)
    (fun n i j h x => funext fun k => congrArg x (succAbove_succAbove_comm i j h k)) p
    (fun σ => c σ a) τ

/-- The Čech coboundary is additive. -/
theorem cechD_sub {A : Type*} {p : ℕ} (c c' : (Fin (p + 1) → ι) → A → ℤ) :
    cechD (c - c') = cechD c - cechD c' := by
  funext τ a
  simp [cechD, mul_sub, Finset.sum_sub_distrib]

/-! ### Carried pairs -/

/-- A set lies in `cov U σ` iff it lies in every `U (σ k)`. -/
theorem subset_cov_iff (U : ι → Set X) {n : ℕ} (σ : Fin n → ι) (S : Set X) :
    S ⊆ cov U σ ↔ ∀ k, S ⊆ U (σ k) :=
  ⟨fun h k _ hx => h hx k, fun h _ hx k => h k hx⟩

/-- Reindexing a tuple can only enlarge the intersection. -/
theorem cov_comp_subset (U : ι → Set X) {m n : ℕ} (σ : Fin n → ι) (f : Fin m → Fin n) :
    cov U σ ⊆ cov U (σ ∘ f) :=
  fun _ hx k => hx (f k)

/-- Prepending an index containing the set keeps it in the intersection. -/
theorem subset_cov_cons (U : ι → Set X) {n : ℕ} {S : Set X} {i : ι} {σ : Fin n → ι}
    (hi : S ⊆ U i) (hσ : S ⊆ cov U σ) : S ⊆ cov U (Fin.cons i σ : Fin (n + 1) → ι) := by
  intro x hx k
  refine Fin.cases ?_ (fun k => ?_) k
  · exact hi hx
  · exact hσ hx k

end Tuples

/-! ### Singular simplices, their faces and images -/

variable {X : Type u} [TopologicalSpace X]

/-- The `j`-th face of an ambient singular `(q + 1)`-simplex. -/
abbrev simplexFace (q : ℕ) (j : Fin (q + 2)) (s : integralSingularSimplex (q + 1) X) :
    integralSingularSimplex q X :=
  (TopCat.toSSet.obj (TopCat.of X)).δ j s

/-- The image of an ambient singular simplex. -/
def simplexImage (q : ℕ) (s : integralSingularSimplex q X) : Set X :=
  range (integralSingularSimplexEquiv q X s)

/-- Faces have smaller images. -/
theorem simplexImage_face_subset (q : ℕ) (j : Fin (q + 2))
    (s : integralSingularSimplex (q + 1) X) :
    simplexImage q (simplexFace q j s) ⊆ simplexImage (q + 1) s := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, rfl⟩

/-- The singular coboundary of an integer function on ambient `q`-simplices. -/
def simplexCoboundary (q : ℕ) (f : integralSingularSimplex q X → ℤ)
    (s : integralSingularSimplex (q + 1) X) : ℤ :=
  ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) * f (simplexFace q j s)

/-- The singular faces satisfy the simplicial identity. -/
theorem simplexFace_simplexFace (n : ℕ) (i j : Fin (n + 2)) (h : i ≤ j)
    (x : integralSingularSimplex (n + 2) X) :
    simplexFace n i (simplexFace (n + 1) j.succ x) =
      simplexFace n j (simplexFace (n + 1) i.castSucc x) := by
  have := SimplicialObject.δ_comp_δ (TopCat.toSSet.obj (TopCat.of X)) h
  have h2 := congrArg (fun g => g x) this
  simpa using h2

/-- The singular coboundary squares to zero. -/
theorem simplexCoboundary_simplexCoboundary (q : ℕ) (f : integralSingularSimplex q X → ℤ)
    (s : integralSingularSimplex (q + 2) X) :
    simplexCoboundary (q + 1) (simplexCoboundary q f) s = 0 :=
  alternating_sum_sq_eq_zero (F := fun n => integralSingularSimplex n X)
    (fun n j s => simplexFace n j s) (fun n i j h x => simplexFace_simplexFace n i j h x) q f s

/-- The singular coboundary is additive. -/
theorem simplexCoboundary_sub (q : ℕ) (f g : integralSingularSimplex q X → ℤ) :
    simplexCoboundary q (f - g) = simplexCoboundary q f - simplexCoboundary q g := by
  funext s
  simp [simplexCoboundary, mul_sub, Finset.sum_sub_distrib]

/-- The coboundary of a constant `0`-cochain vanishes. -/
theorem simplexCoboundary_const (k : ℤ) (s : integralSingularSimplex 1 X) :
    simplexCoboundary 0 (fun _ => k) s = 0 := by
  simp [simplexCoboundary, Fin.sum_univ_two]

/-! ### The double complex -/

variable {ι : Type v}

/-- The singular (vertical) coboundary, tuple by tuple. -/
def vertD {p q : ℕ} (c : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ)
    (σ : Fin (p + 1) → ι) : integralSingularSimplex (q + 1) X → ℤ :=
  simplexCoboundary q (c σ)

/-- The vertical coboundary squares to zero. -/
theorem vertD_vertD {p q : ℕ} (c : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ) :
    vertD (vertD c) = 0 := by
  funext σ s
  exact simplexCoboundary_simplexCoboundary q (c σ) s

/-- The Čech and singular coboundaries commute. -/
theorem cechD_vertD {p q : ℕ} (c : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ) :
    cechD (vertD c) = vertD (cechD c) := by
  funext τ s
  simp only [cechD, vertD, simplexCoboundary, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The vertical coboundary is additive. -/
theorem vertD_sub {p q : ℕ} (c c' : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ) :
    vertD (c - c') = vertD c - vertD c' := by
  funext σ s
  simp only [vertD, Pi.sub_apply, simplexCoboundary_sub]

/-- The Čech coboundary respects agreement on carried pairs. -/
theorem cechD_congr (U : ι → Set X) {p q : ℕ}
    {c c' : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ}
    (h : ∀ σ s, simplexImage q s ⊆ cov U σ → c σ s = c' σ s) :
    ∀ τ s, simplexImage q s ⊆ cov U τ → cechD c τ s = cechD c' τ s := by
  intro τ s hs
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h _ _ (hs.trans (cov_comp_subset U τ _))]

/-- The singular coboundary respects agreement on carried pairs. -/
theorem vertD_congr (U : ι → Set X) {p q : ℕ}
    {c c' : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ}
    (h : ∀ σ s, simplexImage q s ⊆ cov U σ → c σ s = c' σ s) :
    ∀ σ s, simplexImage (q + 1) s ⊆ cov U σ → vertD c σ s = vertD c' σ s := by
  intro σ s hs
  unfold vertD simplexCoboundary
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h _ _ ((simplexImage_face_subset q j s).trans hs)]

/-! ### Exactness of the rows -/

open scoped Classical in
/-- The contracting homotopy of a row: prepend an index whose member contains the simplex. -/
def rowHomotopy (U : ι → Set X) {p q : ℕ}
    (c : (Fin (p + 2) → ι) → integralSingularSimplex q X → ℤ) :
    (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ :=
  fun τ s => if h : ∃ i, simplexImage q s ⊆ U i then c (Fin.cons h.choose τ) s else 0

/-- **Row exactness.** A Čech cocycle on carried pairs is a Čech coboundary on carried pairs. -/
theorem exists_eq_cechD (U : ι → Set X) {p q : ℕ}
    (c : (Fin (p + 2) → ι) → integralSingularSimplex q X → ℤ)
    (hc : ∀ τ s, simplexImage q s ⊆ cov U τ → cechD c τ s = 0) :
    ∃ b : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ,
      ∀ σ s, simplexImage q s ⊆ cov U σ → c σ s = cechD b σ s := by
  refine ⟨rowHomotopy U c, fun σ s hs => ?_⟩
  have h : ∃ i, simplexImage q s ⊆ U i := ⟨σ 0, fun x hx => hs hx 0⟩
  have hcons := hc (Fin.cons h.choose σ) s (subset_cov_cons U h.choose_spec hs)
  simp only [cechD] at hcons ⊢
  rw [Fin.sum_univ_succ, cons_comp_zero_succAbove] at hcons
  simp only [cons_comp_succ_succAbove, Fin.val_succ, Fin.val_zero, pow_zero, one_mul,
    pow_succ] at hcons
  simp only [rowHomotopy, dite_eq_left h]
  have : ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) * (-1) *
      c (Fin.cons h.choose (σ ∘ j.succAbove)) s =
      -∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) * c (Fin.cons h.choose (σ ∘ j.succAbove)) s := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this] at hcons
  linarith

/-- **Exactness at the augmentation.** A Čech `0`-cocycle on carried pairs comes from a single
function of the simplex. -/
theorem exists_eq_small (U : ι → Set X) {q : ℕ}
    (c : (Fin (0 + 1) → ι) → integralSingularSimplex q X → ℤ)
    (hc : ∀ τ s, simplexImage q s ⊆ cov U τ → cechD c τ s = 0) :
    ∃ z : integralSingularSimplex q X → ℤ,
      ∀ σ s, simplexImage q s ⊆ cov U σ → c σ s = z s := by
  classical
  refine ⟨fun s => if h : ∃ i, simplexImage q s ⊆ U i then c (fun _ => h.choose) s else 0,
    fun σ s hs => ?_⟩
  have h : ∃ i, simplexImage q s ⊆ U i := ⟨σ 0, fun x hx => hs hx 0⟩
  have hcons := hc (Fin.cons h.choose σ) s (subset_cov_cons U h.choose_spec hs)
  simp only [cechD] at hcons
  rw [Fin.sum_univ_succ, cons_comp_zero_succAbove, Fin.sum_univ_succ, Fin.sum_univ_zero,
    cons_comp_succ_succAbove] at hcons
  have e : (Fin.cons h.choose (σ ∘ (0 : Fin (0 + 1)).succAbove) : Fin (0 + 1) → ι) =
      fun _ => h.choose := by
    funext k
    rw [Fin.fin_one_eq_zero k]
    rfl
  rw [e] at hcons
  simp only [dite_eq_left h]
  norm_num at hcons
  linarith

/-- Restriction of a function of small simplices to the `0`-th Čech column. -/
def smallRestrict {q : ℕ} (z : integralSingularSimplex q X → ℤ) :
    (Fin (0 + 1) → ι) → integralSingularSimplex q X → ℤ :=
  fun _ s => z s

/-- The Čech coboundary of a restricted small function vanishes. -/
theorem cechD_smallRestrict {q : ℕ} (z : integralSingularSimplex q X → ℤ) :
    cechD (smallRestrict (ι := ι) z) = 0 := by
  funext τ s
  simp [cechD, smallRestrict, Fin.sum_univ_two]

/-- Restriction of small functions commutes with the singular coboundary. -/
theorem vertD_smallRestrict {q : ℕ} (z : integralSingularSimplex q X → ℤ) :
    vertD (smallRestrict (ι := ι) z) = smallRestrict (simplexCoboundary q z) :=
  rfl

end IndexTheory.Index.CechSingular

#lint- only unusedArguments simpNF checkType synTaut
