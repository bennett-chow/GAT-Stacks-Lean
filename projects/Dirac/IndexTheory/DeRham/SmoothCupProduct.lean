import IndexTheory.DeRham.Barycentric
import IndexTheory.DeRham.SmoothSingularCochains

/-! # The cup product on smooth singular cochains

* the affine vertex shifts `vertexShift s` (`Δ^a → Δ^N`, `v_m ↦ v_{s+m}`, defined through the
  barycentric coordinates `baryCoord`), with the front face `frontFace p q = vertexShift 0` and
  the back face `backFace p q = vertexShift p` of `Δ^{p+q}`;
* the identities between face maps and vertex shifts (proved in barycentric coordinates);
* sub-simplices `σ.sub s a h = σ.comp (vertexShift s) …` of smooth singular simplices
  (`h : s + a ≤ N`; the vertex shift maps `Δ^a` into `Δ^N`);
* the cup product `cupTo N hN f g σ = f (σ.sub 0 p _) * g (σ.sub p q _)` for `hN : p + q = N`
  (bilinear; `cup = cupTo (p + q) rfl`), the Leibniz rule
  `δ (f ∪ g) = δ f ∪ g + (-1)^p f ∪ δ g`, associativity and the unit;
* the induced bilinear cup product on smooth singular cohomology in all degrees, with
  associativity and the unit; in particular `H² × H² → H⁴`.

The target degree `N` of `cupTo` is an explicit argument (with `hN : p + q = N`), so that the
Leibniz rule and associativity can be stated without casts along `p + 1 + q = p + q + 1`.
-/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Vertex shifts -/

theorem cons_apply_val {n : ℕ} (x : ℝ) (w : Fin n → ℝ) (k : Fin (n + 1)) :
    (Fin.cons x w : Fin (n + 1) → ℝ) k =
      if h : (k : ℕ) = 0 then x else w ⟨k - 1, by have := k.isLt; omega⟩ := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.cons_succ]

theorem baryCoord_apply {a : ℕ} (y : Fin a → ℝ) (k : Fin (a + 1)) :
    baryCoord y k =
      if h : (k : ℕ) = 0 then 1 - ∑ i, y i else y ⟨k - 1, by have := k.isLt; omega⟩ :=
  cons_apply_val _ _ k

/-- Shift a vector of barycentric coordinates by `s` places (padding with zeros). -/
def shiftTo (s : ℕ) {A B : ℕ} (w : Fin A → ℝ) : Fin B → ℝ :=
  fun m => if h : s ≤ (m : ℕ) ∧ (m : ℕ) - s < A then w ⟨m - s, h.2⟩ else 0

theorem sum_shiftTo (s : ℕ) {A B : ℕ} (w : Fin A → ℝ) (h : s + A ≤ B) :
    ∑ m, (shiftTo s w : Fin B → ℝ) m = ∑ i, w i := by
  symm
  refine Fintype.sum_of_injective (fun i : Fin A => (⟨s + i, by omega⟩ : Fin B)) ?_ _ _ ?_ ?_
  · intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only at this
    omega
  · intro m hm
    simp only [shiftTo]
    rw [dite_eq_right]
    rintro ⟨h1, h2⟩
    exact hm ⟨⟨m - s, h2⟩, Fin.ext (by simp only; omega)⟩
  · intro i
    simp only [shiftTo]
    rw [dite_eq_left ⟨by omega, by omega⟩]
    congr 1
    apply Fin.ext
    simp

/-- The affine map `ℝ^a → ℝ^N` sending the vertex `v_m` of the standard `a`-simplex to the
vertex `v_{s+m}` of the standard `N`-simplex (for `s + a ≤ N`). -/
def vertexShift (s : ℕ) {a N : ℕ} (y : Fin a → ℝ) : Fin N → ℝ :=
  fun m => shiftTo s (baryCoord y) m.succ

theorem baryCoord_vertexShift (s : ℕ) {a N : ℕ} (h : s + a ≤ N) (y : Fin a → ℝ) :
    baryCoord (vertexShift s y : Fin N → ℝ) = shiftTo s (baryCoord y) :=
  baryCoord_eq_of _ _ (by rw [sum_shiftTo s _ (by omega), sum_baryCoord]) fun _ => rfl

theorem contDiff_baryCoord {k : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (baryCoord : (Fin k → ℝ) → (Fin (k + 1) → ℝ)) := by
  refine contDiff_pi.2 fun m => ?_
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m, rfl⟩
  · simp only [baryCoord, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun m _ => contDiff_apply ℝ ℝ m)
  · simp only [baryCoord, Fin.cons_succ]
    exact contDiff_apply ℝ ℝ m

theorem contDiff_vertexShift (s : ℕ) {a N : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (vertexShift s : (Fin a → ℝ) → (Fin N → ℝ)) := by
  refine contDiff_pi.2 fun m => ?_
  simp only [vertexShift, shiftTo]
  split_ifs with h
  · exact contDiff_pi.1 contDiff_baryCoord _
  · exact contDiff_const

/-! ### Identities between face maps and vertex shifts -/

theorem faceMap_comp_vertexShift_of_eq {s a N : ℕ} (i : Fin (N + 2)) (j : Fin (a + 2))
    (hij : (i : ℕ) = s + j) (h : s + a ≤ N) :
    (faceMap i ∘ vertexShift s : (Fin a → ℝ) → (Fin (N + 1) → ℝ)) =
      vertexShift s ∘ faceMap j := by
  funext y
  apply baryCoord_injective
  simp only [Function.comp_apply]
  rw [baryCoord_faceMap, baryCoord_vertexShift s h, baryCoord_vertexShift s (by omega),
    baryCoord_faceMap]
  funext m
  have := m.isLt
  have := i.isLt
  have := j.isLt
  simp only [shiftTo, insertNth_apply_eq]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp only; omega)

theorem faceMap_comp_vertexShift_of_le {s a N : ℕ} (i : Fin (N + 2)) (hi : (i : ℕ) ≤ s)
    (h : s + a ≤ N) :
    (faceMap i ∘ vertexShift s : (Fin a → ℝ) → (Fin (N + 1) → ℝ)) = vertexShift (s + 1) := by
  funext y
  apply baryCoord_injective
  simp only [Function.comp_apply]
  rw [baryCoord_faceMap, baryCoord_vertexShift s h, baryCoord_vertexShift (s + 1) (by omega)]
  funext m
  have := m.isLt
  have := i.isLt
  simp only [shiftTo, insertNth_apply_eq]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp only; omega)

theorem faceMap_comp_vertexShift_of_lt {s a N : ℕ} (i : Fin (N + 2)) (hi : s + a + 1 ≤ (i : ℕ))
    (h : s + a ≤ N) :
    (faceMap i ∘ vertexShift s : (Fin a → ℝ) → (Fin (N + 1) → ℝ)) = vertexShift s := by
  funext y
  apply baryCoord_injective
  simp only [Function.comp_apply]
  rw [baryCoord_faceMap, baryCoord_vertexShift s h, baryCoord_vertexShift s (by omega)]
  funext m
  have := m.isLt
  have := i.isLt
  simp only [shiftTo, insertNth_apply_eq]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem vertexShift_comp_faceMap_last {s a N : ℕ} (h : s + a + 1 ≤ N) :
    (vertexShift s ∘ faceMap (Fin.last (a + 1)) : (Fin a → ℝ) → (Fin N → ℝ)) =
      vertexShift s := by
  funext y
  apply baryCoord_injective
  simp only [Function.comp_apply]
  rw [baryCoord_vertexShift s h, baryCoord_faceMap, baryCoord_vertexShift s (by omega)]
  funext m
  have := m.isLt
  simp only [shiftTo, insertNth_apply_eq, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem vertexShift_comp_faceMap_zero {s a N : ℕ} (h : s + a + 1 ≤ N) :
    (vertexShift s ∘ faceMap 0 : (Fin a → ℝ) → (Fin N → ℝ)) = vertexShift (s + 1) := by
  funext y
  apply baryCoord_injective
  simp only [Function.comp_apply]
  rw [baryCoord_vertexShift s h, baryCoord_faceMap, baryCoord_vertexShift (s + 1) (by omega),
    Fin.insertNth_zero']
  funext m
  have := m.isLt
  simp only [shiftTo, cons_apply_val]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem vertexShift_comp_vertexShift {s t a b N : ℕ} (h1 : t + a ≤ b) (h2 : s + b ≤ N) :
    (vertexShift s ∘ (vertexShift t : (Fin a → ℝ) → (Fin b → ℝ)) : (Fin a → ℝ) → (Fin N → ℝ)) =
      vertexShift (s + t) := by
  funext y
  apply baryCoord_injective
  simp only [Function.comp_apply]
  rw [baryCoord_vertexShift s h2, baryCoord_vertexShift t h1,
    baryCoord_vertexShift (s + t) (by omega)]
  funext m
  have := m.isLt
  simp only [shiftTo]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp only; omega)

theorem vertexShift_zero_self {N : ℕ} :
    (vertexShift 0 : (Fin N → ℝ) → (Fin N → ℝ)) = id := by
  funext y
  apply baryCoord_injective
  rw [baryCoord_vertexShift 0 (by omega), id]
  funext m
  have := m.isLt
  simp only [shiftTo]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem mem_stdSimplexAff_iff_baryCoord {N : ℕ} (x : Fin N → ℝ) :
    x ∈ stdSimplexAff N ↔ ∀ m, 0 ≤ baryCoord x m := by
  constructor
  · rintro ⟨h0, h1⟩ m
    rw [baryCoord_apply]
    split_ifs
    · linarith
    · exact h0 _
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.succ
      rwa [baryCoord, Fin.cons_succ] at this
    · have := h 0
      rw [baryCoord, Fin.cons_zero] at this
      linarith

/-- The vertex shift maps the standard `a`-simplex into the standard `N`-simplex when
`s + a ≤ N`. -/
theorem vertexShift_mapsTo (s : ℕ) {a N : ℕ} (h : s + a ≤ N) :
    Set.MapsTo (vertexShift s : (Fin a → ℝ) → (Fin N → ℝ)) (stdSimplexAff a)
      (stdSimplexAff N) := by
  intro y hy
  rw [mem_stdSimplexAff_iff_baryCoord] at hy ⊢
  rw [baryCoord_vertexShift s h]
  intro m
  simp only [shiftTo]
  split_ifs
  · exact hy _
  · exact le_rfl

/-! ### Front and back faces -/

/-- The front `p`-face of the standard `(p+q)`-simplex, `y ↦ (y, 0, …, 0)`: the affine map
sending the vertices `v₀, …, v_p` of `Δ^p` to the vertices `v₀, …, v_p` of `Δ^{p+q}`. -/
abbrev frontFace (p q : ℕ) : (Fin p → ℝ) → (Fin (p + q) → ℝ) :=
  vertexShift 0

/-- The back `q`-face of the standard `(p+q)`-simplex: the affine map sending the vertex `v_j`
of `Δ^q` to the vertex `v_{p+j}` of `Δ^{p+q}`. -/
abbrev backFace (p q : ℕ) : (Fin q → ℝ) → (Fin (p + q) → ℝ) :=
  vertexShift p

theorem vertexShift_apply (s : ℕ) {a N : ℕ} (y : Fin a → ℝ) (m : Fin N) :
    (vertexShift s y : Fin N → ℝ) m =
      if (m : ℕ) + 1 = s then 1 - ∑ j, y j
      else if h : s ≤ (m : ℕ) ∧ (m : ℕ) - s < a then y ⟨m - s, h.2⟩ else 0 := by
  simp only [vertexShift, shiftTo, baryCoord_apply, Fin.val_succ]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp only; omega)

theorem frontFace_apply (p q : ℕ) (y : Fin p → ℝ) (m : Fin (p + q)) :
    frontFace p q y m = if h : (m : ℕ) < p then y ⟨m, h⟩ else 0 := by
  show vertexShift 0 y m = _
  rw [vertexShift_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem backFace_apply (p q : ℕ) (z : Fin q → ℝ) (m : Fin (p + q)) :
    backFace p q z m =
      if (m : ℕ) + 1 = p then 1 - ∑ j, z j
      else if h : p ≤ (m : ℕ) then z ⟨m - p, by have := m.isLt; omega⟩ else 0 := by
  have := m.isLt
  show vertexShift p z m = _
  rw [vertexShift_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem contDiff_frontFace (p q : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (frontFace p q) :=
  contDiff_vertexShift 0

theorem contDiff_backFace (p q : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (backFace p q) :=
  contDiff_vertexShift p

/-- The face maps commute with the front face: `δ_i ∘ front = front ∘ δ_i` for `i ≤ p + 1`
(`i'` is the same index, read as a face index of `Δ^{p+1}`). -/
theorem frontFace_mapsTo (p q : ℕ) :
    Set.MapsTo (frontFace p q) (stdSimplexAff p) (stdSimplexAff (p + q)) :=
  vertexShift_mapsTo 0 (by omega)

theorem backFace_mapsTo (p q : ℕ) :
    Set.MapsTo (backFace p q) (stdSimplexAff q) (stdSimplexAff (p + q)) :=
  vertexShift_mapsTo p le_rfl

theorem faceMap_comp_frontFace {p q : ℕ} (i : Fin (p + q + 2)) (i' : Fin (p + 2))
    (h : (i : ℕ) = i') :
    (faceMap i ∘ frontFace p q : (Fin p → ℝ) → (Fin (p + q + 1) → ℝ)) =
      vertexShift 0 ∘ faceMap i' :=
  faceMap_comp_vertexShift_of_eq i i' (by omega) (by omega)

/-! ### Sub-simplices of smooth singular simplices -/

section Cochains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `a`-dimensional sub-simplex of a smooth singular `N`-simplex on the vertices
`v_s, …, v_{s+a}` (for `s + a ≤ N`): the precomposition `σ ∘ vertexShift s`. -/
def SmoothSimplex.sub {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ) (h : s + a ≤ N) :
    SmoothSimplex I M a :=
  σ.comp (vertexShift s) (contDiff_vertexShift s) (vertexShift_mapsTo s h)

theorem SmoothSimplex.sub_apply {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ) (h : s + a ≤ N)
    (x : stdSimplexAff a) : (σ.sub s a h).1 x = σ.1 ⟨vertexShift s x, vertexShift_mapsTo s h x.2⟩ :=
  rfl

theorem SmoothSimplex.face_sub_of_eq {N : ℕ} (σ : SmoothSimplex I M (N + 1)) (s a : ℕ)
    (i : Fin (N + 2)) (j : Fin (a + 2)) (hij : (i : ℕ) = s + j) (h : s + a ≤ N) :
    (σ.face i).sub s a h = (σ.sub s (a + 1) (by omega)).face j :=
  SmoothSimplex.ext fun x =>
    congrArg σ.1 (Subtype.ext (congrFun (faceMap_comp_vertexShift_of_eq i j hij h) x))

theorem SmoothSimplex.face_sub_of_le {N : ℕ} (σ : SmoothSimplex I M (N + 1)) (s a : ℕ)
    (i : Fin (N + 2)) (hi : (i : ℕ) ≤ s) (h : s + a ≤ N) :
    (σ.face i).sub s a h = σ.sub (s + 1) a (by omega) :=
  SmoothSimplex.ext fun x =>
    congrArg σ.1 (Subtype.ext (congrFun (faceMap_comp_vertexShift_of_le i hi h) x))

theorem SmoothSimplex.face_sub_of_lt {N : ℕ} (σ : SmoothSimplex I M (N + 1)) (s a : ℕ)
    (i : Fin (N + 2)) (hi : s + a + 1 ≤ (i : ℕ)) (h : s + a ≤ N) :
    (σ.face i).sub s a h = σ.sub s a (by omega) :=
  SmoothSimplex.ext fun x =>
    congrArg σ.1 (Subtype.ext (congrFun (faceMap_comp_vertexShift_of_lt i hi h) x))

theorem SmoothSimplex.sub_face_last {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ)
    (h : s + a + 1 ≤ N) : (σ.sub s (a + 1) h).face (Fin.last (a + 1)) = σ.sub s a (by omega) :=
  SmoothSimplex.ext fun x =>
    congrArg σ.1 (Subtype.ext (congrFun (vertexShift_comp_faceMap_last h) x))

theorem SmoothSimplex.sub_face_zero {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ)
    (h : s + a + 1 ≤ N) : (σ.sub s (a + 1) h).face 0 = σ.sub (s + 1) a (by omega) :=
  SmoothSimplex.ext fun x =>
    congrArg σ.1 (Subtype.ext (congrFun (vertexShift_comp_faceMap_zero h) x))

theorem SmoothSimplex.sub_sub {N : ℕ} (σ : SmoothSimplex I M N) (s t a b u : ℕ)
    (hu : s + t = u) (h1 : t + a ≤ b) (h2 : s + b ≤ N) :
    (σ.sub s b h2).sub t a h1 = σ.sub u a (by omega) := by
  subst hu
  exact SmoothSimplex.ext fun x =>
    congrArg σ.1 (Subtype.ext (congrFun (vertexShift_comp_vertexShift h1 h2) x))

theorem SmoothSimplex.sub_zero_self {N : ℕ} (σ : SmoothSimplex I M N) :
    σ.sub 0 N (by omega) = σ :=
  SmoothSimplex.ext fun x =>
    congrArg σ.1 (Subtype.ext (congrFun (vertexShift_zero_self (N := N)) x))

/-! ### The cup product of smooth singular cochains -/

/-- The cup product of a `p`-cochain and a `q`-cochain, with values on `N`-simplices for
`N = p + q`: `σ ↦ f (front p-face of σ) * g (back q-face of σ)`. Keeping the target degree `N`
explicit avoids casts along `p + 1 + q = p + q + 1`; `cup = cupTo (p + q) rfl`. -/
def cupTo (N : ℕ) {p q : ℕ} (hN : p + q = N) :
    SmoothCochain I M p →ₗ[ℝ] SmoothCochain I M q →ₗ[ℝ] SmoothCochain I M N :=
  LinearMap.mk₂ ℝ (fun f g σ => f (σ.sub 0 p (by omega)) * g (σ.sub p q (by omega)))
    (fun f₁ f₂ g => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun f g₁ g₂ => by
      funext σ
      simp only [Pi.add_apply]
      ring)
    (fun c f g => by
      funext σ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

theorem cupTo_apply (N : ℕ) {p q : ℕ} (hN : p + q = N) (f : SmoothCochain I M p)
    (g : SmoothCochain I M q) (σ : SmoothSimplex I M N) :
    cupTo N hN f g σ = f (σ.sub 0 p (by omega)) * g (σ.sub p q (by omega)) :=
  rfl

/-- The cup product of smooth singular cochains,
`(f ∪ g) σ = f (σ ∘ frontFace p q) * g (σ ∘ backFace p q)`. -/
def cup {p q : ℕ} (f : SmoothCochain I M p) (g : SmoothCochain I M q) :
    SmoothCochain I M (p + q) :=
  cupTo (p + q) rfl f g

theorem cup_apply {p q : ℕ} (f : SmoothCochain I M p) (g : SmoothCochain I M q)
    (σ : SmoothSimplex I M (p + q)) :
    cup f g σ = f (σ.comp (frontFace p q) (contDiff_frontFace p q) (frontFace_mapsTo p q)) *
      g (σ.comp (backFace p q) (contDiff_backFace p q) (backFace_mapsTo p q)) :=
  rfl

theorem sum_fin_split {N : ℕ} (a b : ℕ) (h : a + b = N) (T : Fin N → ℝ) :
    ∑ i, T i = ∑ i : Fin a, T ⟨i, by have := i.isLt; omega⟩ +
      ∑ j : Fin b, T ⟨a + j, by have := j.isLt; omega⟩ := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

/-- **Leibniz rule** for the cup product: `δ (f ∪ g) = δ f ∪ g + (-1)^p f ∪ δ g`. -/
theorem smoothCoboundary_cupTo (p q N : ℕ) (hN : p + q = N) (f : SmoothCochain I M p)
    (g : SmoothCochain I M q) :
    smoothCoboundary N (cupTo N hN f g) =
      cupTo (N + 1) (by omega) (smoothCoboundary p f) g +
        (-1 : ℝ) ^ p • cupTo (N + 1) (by omega) f (smoothCoboundary q g) := by
  subst hN
  funext σ
  have hL : smoothCoboundary (p + q) (cupTo (p + q) rfl f g) σ =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          (f ((σ.sub 0 (p + 1) (by omega)).face k.castSucc) * g (σ.sub (p + 1) q (by omega))) +
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + (k : ℕ)) *
          (f (σ.sub 0 p (by omega)) * g ((σ.sub p (q + 1) (by omega)).face k.succ)) := by
    rw [smoothCoboundary_apply, sum_fin_split (N := p + q + 2) (p + 1) (q + 1) (by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have := k.isLt
      rw [cupTo_apply,
        SmoothSimplex.face_sub_of_eq σ 0 p ⟨k, by omega⟩ k.castSucc (by simp) (by omega),
        SmoothSimplex.face_sub_of_le σ p q ⟨k, by omega⟩ (by dsimp only; omega) (by omega)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have := k.isLt
      rw [cupTo_apply,
        SmoothSimplex.face_sub_of_lt σ 0 p ⟨p + 1 + k, by omega⟩ (by dsimp only; omega)
          (by omega),
        SmoothSimplex.face_sub_of_eq σ p q ⟨p + 1 + k, by omega⟩ k.succ
          (by simp only [Fin.val_succ]; omega) (by omega)]
  have hR1 : smoothCoboundary p f (σ.sub 0 (p + 1) (by omega)) =
      ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          f ((σ.sub 0 (p + 1) (by omega)).face k.castSucc) +
        (-1 : ℝ) ^ (p + 1) * f (σ.sub 0 p (by omega)) := by
    rw [smoothCoboundary_apply, Fin.sum_univ_castSucc,
      SmoothSimplex.sub_face_last σ 0 p (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last]
  have hR2 : smoothCoboundary q g (σ.sub p (q + 1) (by omega)) =
      g (σ.sub (p + 1) q (by omega)) +
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) *
          g ((σ.sub p (q + 1) (by omega)).face k.succ) := by
    rw [smoothCoboundary_apply, Fin.sum_univ_succ, SmoothSimplex.sub_face_zero σ p q (by omega)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  rw [hL, Pi.add_apply, Pi.smul_apply, cupTo_apply, cupTo_apply, hR1, hR2, smul_eq_mul]
  have h1 : ∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
        (f ((σ.sub 0 (p + 1) (by omega)).face k.castSucc) * g (σ.sub (p + 1) q (by omega))) =
      (∑ k : Fin (p + 1), (-1 : ℝ) ^ (k : ℕ) *
          f ((σ.sub 0 (p + 1) (by omega)).face k.castSucc)) *
        g (σ.sub (p + 1) q (by omega)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k : Fin (q + 1), (-1 : ℝ) ^ (p + 1 + (k : ℕ)) *
        (f (σ.sub 0 p (by omega)) * g ((σ.sub p (q + 1) (by omega)).face k.succ)) =
      (-1 : ℝ) ^ p * (f (σ.sub 0 p (by omega)) *
        ∑ k : Fin (q + 1), (-1 : ℝ) ^ ((k : ℕ) + 1) *
          g ((σ.sub p (q + 1) (by omega)).face k.succ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2]
  ring

/-- The Leibniz rule for `cup`, with the two terms on the right in degree `p + q + 1`. -/
theorem smoothCoboundary_cup {p q : ℕ} (f : SmoothCochain I M p) (g : SmoothCochain I M q) :
    smoothCoboundary (p + q) (cup f g) =
      cupTo (p + q + 1) (by omega) (smoothCoboundary p f) g +
        (-1 : ℝ) ^ p • cupTo (p + q + 1) (by omega) f (smoothCoboundary q g) :=
  smoothCoboundary_cupTo p q (p + q) rfl f g

theorem cupTo_cocycle (p q N : ℕ) (hN : p + q = N) (f : SmoothCochain I M p)
    (g : SmoothCochain I M q) (hf : smoothCoboundary p f = 0) (hg : smoothCoboundary q g = 0) :
    smoothCoboundary N (cupTo N hN f g) = 0 := by
  rw [smoothCoboundary_cupTo p q N hN, hf, hg]
  simp

theorem cupTo_coboundary_left (p q N : ℕ) (hN : p + q = N) (h : SmoothCochain I M p)
    (g : SmoothCochain I M q) (hg : smoothCoboundary q g = 0) :
    cupTo (N + 1) (by omega) (smoothCoboundary p h) g = smoothCoboundary N (cupTo N hN h g) := by
  rw [smoothCoboundary_cupTo p q N hN, hg]
  simp

theorem cupTo_coboundary_right (p q N : ℕ) (hN : p + q = N) (f : SmoothCochain I M p)
    (hf : smoothCoboundary p f = 0) (h : SmoothCochain I M q) :
    cupTo (N + 1) (by omega) f (smoothCoboundary q h) =
      (-1 : ℝ) ^ p • smoothCoboundary N (cupTo N hN f h) := by
  rw [smoothCoboundary_cupTo p q N hN, hf, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Associativity of the cup product. -/
theorem cupTo_assoc (p q r M₁ M₂ N : ℕ) (h₁ : p + q = M₁) (h₂ : q + r = M₂) (h₃ : M₁ + r = N)
    (h₄ : p + M₂ = N) (f : SmoothCochain I M p) (g : SmoothCochain I M q)
    (h : SmoothCochain I M r) :
    cupTo N h₃ (cupTo M₁ h₁ f g) h = cupTo N h₄ f (cupTo M₂ h₂ g h) := by
  subst h₁ h₂ h₃
  funext σ
  simp only [cupTo_apply]
  rw [SmoothSimplex.sub_sub σ 0 0 p (p + q) 0 (by omega) (by omega) (by omega),
    SmoothSimplex.sub_sub σ 0 p q (p + q) p (by omega) (by omega) (by omega),
    SmoothSimplex.sub_sub σ p 0 q (q + r) p (by omega) (by omega) (by omega),
    SmoothSimplex.sub_sub σ p q r (q + r) (p + q) (by omega) (by omega) (by omega)]
  ring

/-- Associativity of `cup`, with both sides in degree `p + q + r`. -/
theorem cup_assoc {p q r : ℕ} (f : SmoothCochain I M p) (g : SmoothCochain I M q)
    (h : SmoothCochain I M r) : cup (cup f g) h = cupTo (p + q + r) (by omega) f (cup g h) :=
  cupTo_assoc p q r (p + q) (q + r) (p + q + r) rfl rfl rfl (by omega) f g h

variable (I M) in
/-- The unit `1 ∈ C⁰`: the constant cochain `1`. -/
def smoothCochainOne : SmoothCochain I M 0 := fun _ => 1

theorem smoothCoboundary_one : smoothCoboundary 0 (smoothCochainOne I M) = 0 := by
  funext σ
  rw [smoothCoboundary_apply, Fin.sum_univ_two]
  simp [smoothCochainOne]

theorem cupTo_one_left (q : ℕ) (g : SmoothCochain I M q) :
    cupTo q (zero_add q) (smoothCochainOne I M) g = g := by
  funext σ
  rw [cupTo_apply, SmoothSimplex.sub_zero_self]
  exact one_mul _

theorem cupTo_one_right (p : ℕ) (f : SmoothCochain I M p) :
    cupTo p (add_zero p) f (smoothCochainOne I M) = f := by
  funext σ
  rw [cupTo_apply, SmoothSimplex.sub_zero_self]
  exact mul_one _

theorem cup_one_right {p : ℕ} (f : SmoothCochain I M p) : cup f (smoothCochainOne I M) = f :=
  cupTo_one_right p f

/-! ### The cup product on cohomology -/

/-- The cup product of cocycles, as a bilinear map of the cocycle submodules. -/
def cocycleCup (p q N : ℕ) (hN : p + q = N) :
    (smoothCoboundary (I := I) (M := M) p).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) q).ker →ₗ[ℝ]
        (smoothCoboundary (I := I) (M := M) N).ker :=
  LinearMap.mk₂ ℝ
    (fun α β => ⟨cupTo N hN (α : SmoothCochain I M p) (β : SmoothCochain I M q),
      LinearMap.mem_ker.2 (cupTo_cocycle p q N hN _ _ (LinearMap.mem_ker.1 α.2)
        (LinearMap.mem_ker.1 β.2))⟩)
    (fun α₁ α₂ β => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))
    (fun α β₁ β₂ => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))

theorem cocycleCup_coe (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) :
    (cocycleCup p q N hN α β : SmoothCochain I M N) =
      cupTo N hN (α : SmoothCochain I M p) (β : SmoothCochain I M q) :=
  rfl

private theorem cup_homologyι (k : ℕ) (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k (α : SmoothCochain I M k) := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree zero, a cocycle with zero class is zero (there are no coboundaries). -/
theorem smoothCocycleClass_zero_eq_zero (α : (smoothCoboundary (I := I) (M := M) 0).ker)
    (h : smoothCocycleClass 0 α = 0) : (α : SmoothCochain I M 0) = 0 := by
  let C := smoothCochainComplex I M
  have h' : smoothCocycleClass 0 α = smoothCocycleClass 0 0 := by
    rw [h, LinearMap.map_zero]
  have h1 : C.pOpcycles 0 (α : SmoothCochain I M 0) =
      C.pOpcycles 0 ((0 : (smoothCoboundary (I := I) (M := M) 0).ker) :
        SmoothCochain I M 0) := by
    rw [← cup_homologyι, ← cup_homologyι, h']
  have h2 := (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).1 h1
  change (α : SmoothCochain I M 0) - _ ∈
    (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range at h2
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h2
  have h3 : (α : SmoothCochain I M 0) -
      ((0 : (smoothCoboundary (I := I) (M := M) 0).ker) : SmoothCochain I M 0) = 0 := h2
  rw [ZeroMemClass.coe_zero, sub_zero] at h3
  exact h3

private theorem cocycleCup_class_left (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker) (hα : smoothCocycleClass p α = 0)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) :
    smoothCocycleClass N (cocycleCup p q N hN α β) = 0 := by
  cases p with
  | zero =>
    have hα0 : (α : SmoothCochain I M 0) = 0 := smoothCocycleClass_zero_eq_zero α hα
    have h0 : cocycleCup 0 q N hN α β = 0 := Subtype.ext (by simp [cocycleCup_coe, hα0])
    rw [h0, map_zero]
  | succ p =>
    obtain ⟨γ, hγ⟩ := (smoothCocycleClass_eq_iff p α 0).1 (by rw [hα, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hβ : smoothCoboundary q (β : SmoothCochain I M q) = 0 := LinearMap.mem_ker.1 β.2
    have hα' : (α : SmoothCochain I M (p + 1)) = smoothCoboundary p γ := by
      rw [hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : cocycleCup (p + 1) q (N' + 1) hN α β =
        ⟨smoothCoboundary N' (cupTo N' (by omega) γ (β : SmoothCochain I M q)),
          LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [cocycleCup_coe, hα']
      exact cupTo_coboundary_left p q N' (by omega) γ _ hβ
    rw [key]
    exact smoothCocycleClass_coboundary N' _

private theorem cocycleCup_class_right (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) (hβ : smoothCocycleClass q β = 0) :
    smoothCocycleClass N (cocycleCup p q N hN α β) = 0 := by
  cases q with
  | zero =>
    have hβ0 : (β : SmoothCochain I M 0) = 0 := smoothCocycleClass_zero_eq_zero β hβ
    have h0 : cocycleCup p 0 N hN α β = 0 := Subtype.ext (by simp [cocycleCup_coe, hβ0])
    rw [h0, map_zero]
  | succ q =>
    obtain ⟨γ, hγ⟩ := (smoothCocycleClass_eq_iff q β 0).1 (by rw [hβ, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hα : smoothCoboundary p (α : SmoothCochain I M p) = 0 := LinearMap.mem_ker.1 α.2
    have hβ' : (β : SmoothCochain I M (q + 1)) = smoothCoboundary q γ := by
      rw [hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : cocycleCup p (q + 1) (N' + 1) hN α β =
        (-1 : ℝ) ^ p •
          ⟨smoothCoboundary N' (cupTo N' (by omega) (α : SmoothCochain I M p) γ),
            LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [cocycleCup_coe, Submodule.coe_smul, hβ']
      exact cupTo_coboundary_right p q N' (by omega) _ hα γ
    rw [key, map_smul, smoothCocycleClass_coboundary, smul_zero]

end Cochains

/-- Descend a bilinear map along two surjective linear maps. -/
private def bilinDescend {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B']
    [AddCommGroup C] [Module ℝ C]
    (πA : A →ₗ[ℝ] A') (hA : Function.Surjective πA) (πB : B →ₗ[ℝ] B')
    (hB : Function.Surjective πB) (L : A →ₗ[ℝ] B →ₗ[ℝ] C)
    (h1 : ∀ a, πA a = 0 → ∀ b, L a b = 0) (h2 : ∀ b, πB b = 0 → ∀ a, L a b = 0) :
    A' →ₗ[ℝ] B' →ₗ[ℝ] C :=
  let L1 : (A ⧸ LinearMap.ker πA) →ₗ[ℝ] B →ₗ[ℝ] C :=
    (LinearMap.ker πA).liftQ L fun a ha =>
      LinearMap.mem_ker.2 (LinearMap.ext fun b => h1 a (LinearMap.mem_ker.1 ha) b)
  let L2 : (B ⧸ LinearMap.ker πB) →ₗ[ℝ] (A ⧸ LinearMap.ker πA) →ₗ[ℝ] C :=
    (LinearMap.ker πB).liftQ L1.flip fun b hb =>
      LinearMap.mem_ker.2 (LinearMap.ext fun x => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact h2 b (LinearMap.mem_ker.1 hb) a)
  (L2.flip.compl₂ (πB.quotKerEquivOfSurjective hB).symm.toLinearMap) ∘ₗ
    (πA.quotKerEquivOfSurjective hA).symm.toLinearMap

private theorem bilinDescend_apply {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B']
    [Module ℝ B'] [AddCommGroup C] [Module ℝ C]
    (πA : A →ₗ[ℝ] A') (hA : Function.Surjective πA) (πB : B →ₗ[ℝ] B')
    (hB : Function.Surjective πB) (L : A →ₗ[ℝ] B →ₗ[ℝ] C)
    (h1 : ∀ a, πA a = 0 → ∀ b, L a b = 0) (h2 : ∀ b, πB b = 0 → ∀ a, L a b = 0) (a : A) (b : B) :
    bilinDescend πA hA πB hB L h1 h2 (πA a) (πB b) = L a b := by
  simp only [bilinDescend, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, LinearMap.flip_apply, Submodule.liftQ_apply]

section Cohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The cup product on smooth singular cohomology, `H^p × H^q → H^N` for `p + q = N`,
induced by the cup product of cocycles. -/
def smoothCohomologyCup (p q N : ℕ) (hN : p + q = N) :
    smoothSingularCohomology I M p →ₗ[ℝ] smoothSingularCohomology I M q →ₗ[ℝ]
      smoothSingularCohomology I M N :=
  bilinDescend (smoothCocycleClass p) (smoothCocycleClass_surjective p)
    (smoothCocycleClass q) (smoothCocycleClass_surjective q)
    ((cocycleCup p q N hN).compr₂ (smoothCocycleClass N))
    (fun α hα β => cocycleCup_class_left p q N hN α hα β)
    (fun β hβ α => cocycleCup_class_right p q N hN α β hβ)

/-- The defining property: the cup product of the classes of two cocycles is the class of
their cup product. -/
theorem smoothCohomologyCup_smoothCocycleClass (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) :
    smoothCohomologyCup p q N hN (smoothCocycleClass p α) (smoothCocycleClass q β) =
      smoothCocycleClass N (cocycleCup p q N hN α β) :=
  bilinDescend_apply _ _ _ _ _ _ _ α β

/-- Associativity of the cup product on smooth singular cohomology. -/
theorem smoothCohomologyCup_assoc (p q r M₁ M₂ N : ℕ) (h₁ : p + q = M₁) (h₂ : q + r = M₂)
    (h₃ : M₁ + r = N) (h₄ : p + M₂ = N) (x : smoothSingularCohomology I M p)
    (y : smoothSingularCohomology I M q) (z : smoothSingularCohomology I M r) :
    smoothCohomologyCup M₁ r N h₃ (smoothCohomologyCup p q M₁ h₁ x y) z =
      smoothCohomologyCup p M₂ N h₄ x (smoothCohomologyCup q r M₂ h₂ y z) := by
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective p x
  obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective q y
  obtain ⟨γ, rfl⟩ := smoothCocycleClass_surjective r z
  simp only [smoothCohomologyCup_smoothCocycleClass]
  congr 1
  exact Subtype.ext (cupTo_assoc p q r M₁ M₂ N h₁ h₂ h₃ h₄ _ _ _)

variable (I M) in
/-- The unit of smooth singular cohomology: the class of the constant cocycle `1`. -/
def smoothCohomologyOne : smoothSingularCohomology I M 0 :=
  smoothCocycleClass 0 ⟨smoothCochainOne I M, LinearMap.mem_ker.2 smoothCoboundary_one⟩

theorem smoothCohomologyCup_one_left (q : ℕ) (x : smoothSingularCohomology I M q) :
    smoothCohomologyCup 0 q q (zero_add q) (smoothCohomologyOne I M) x = x := by
  obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective q x
  rw [smoothCohomologyOne, smoothCohomologyCup_smoothCocycleClass]
  congr 1
  exact Subtype.ext (cupTo_one_left q _)

theorem smoothCohomologyCup_one_right (p : ℕ) (x : smoothSingularCohomology I M p) :
    smoothCohomologyCup p 0 p (add_zero p) x (smoothCohomologyOne I M) = x := by
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective p x
  rw [smoothCohomologyOne, smoothCohomologyCup_smoothCocycleClass]
  congr 1
  exact Subtype.ext (cupTo_one_right p _)

/-- The cup product `H² × H² → H⁴` of smooth singular cohomology. -/
def smoothCohomologyCupTwoTwo :
    smoothSingularCohomology I M 2 →ₗ[ℝ] smoothSingularCohomology I M 2 →ₗ[ℝ]
      smoothSingularCohomology I M 4 :=
  smoothCohomologyCup 2 2 4 rfl

end Cohomology

end IndexTheory.DeRham
