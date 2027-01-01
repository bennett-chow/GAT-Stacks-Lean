/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Tensor.Alternating.Wedge
import DifferentialGeometry.Tensor.Alternating.Determinant
import DifferentialGeometry.Tensor.BilinearForm
import Mathlib.Tactic

/-!
# Top wedge powers of compatible two-forms

The recursive wedge includes the scalar unit in degree zero. Basis-change formulas
keep the native basis determinant explicit; they do not supply the Gram identity.
-/

noncomputable section

namespace ContinuousAlternatingMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual repeated exterior product of a two-form, including the scalar unit. -/
def twoFormWedgePower (a : V [⋀^Fin 2]→L[ℝ] ℝ) :
    (n : ℕ) → V [⋀^Fin (2 * n)]→L[ℝ] ℝ
  | 0 => constOfIsEmpty ℝ V (Fin 0) 1
  | n + 1 =>
      domDomCongr (finCongr (show 2 * n + 2 = 2 * (n + 1) by omega))
        (wedgeProduct (twoFormWedgePower a n) a (ContinuousLinearMap.mul ℝ ℝ))

/-- In dimension zero the wedge power is the genuine scalar unit. -/
@[simp] theorem twoFormWedgePower_zero_apply (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 0 → V) : twoFormWedgePower a 0 v = 1 := rfl

/-- A top-degree wedge power transforms by the actual basis determinant. -/
theorem twoFormWedgePower_apply_eq_det_mul (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (n : ℕ) (b : Module.Basis (Fin (2 * n)) ℝ V) (v : Fin (2 * n) → V) :
    twoFormWedgePower a n v = b.det v * twoFormWedgePower a n b := by
  have h := (twoFormWedgePower a n).toAlternatingMap.eq_smul_basis_det b
  have h' := congrArg (fun f => f v) h
  change twoFormWedgePower a n v =
    twoFormWedgePower a n b * b.det v at h'
  rw [h', mul_comm]

/-- Factorial normalization commutes with basis change. -/
theorem normalized_twoFormWedgePower_apply_eq_det_mul
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ)
    (b : Module.Basis (Fin (2 * n)) ℝ V) (v : Fin (2 * n) → V) :
    twoFormWedgePower a n v / (Nat.factorial n : ℝ) =
      b.det v * (twoFormWedgePower a n b / (Nat.factorial n : ℝ)) := by
  rw [twoFormWedgePower_apply_eq_det_mul a n b v, mul_div_assoc]

/-- Reversing an oriented basis changes the top wedge by its determinant sign. -/
theorem normalized_twoFormWedgePower_neg_of_det_eq_neg_one
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ)
    (b : Module.Basis (Fin (2 * n)) ℝ V) (v : Fin (2 * n) → V)
    (h : b.det v = -1) :
    twoFormWedgePower a n v / (Nat.factorial n : ℝ) =
      -(twoFormWedgePower a n b / (Nat.factorial n : ℝ)) := by
  rw [normalized_twoFormWedgePower_apply_eq_det_mul a n b v, h, neg_one_mul]

private theorem update_second {W : Type*} [Zero W] (v w : W) :
    Function.update ![v, (0 : W)] (1 : Fin 2) w = ![v, w] := by
  ext i
  fin_cases i <;> simp

/-- The algebraic bilinear form of a continuous two-form, with ordered arguments. -/
def twoFormBilin (a : V [⋀^Fin 2]→L[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun v w => a ![v, w])
    (fun v₁ v₂ w => a.toAlternatingMap.map_vecCons_add ![w] v₁ v₂)
    (fun c v w => a.toAlternatingMap.map_vecCons_smul ![w] c v)
    (fun v w₁ w₂ => by
      simpa only [update_second] using
        a.map_update_add ![v, (0 : V)] (1 : Fin 2) w₁ w₂)
    (fun c v w => by
      simpa only [update_second, smul_eq_mul] using
        a.map_update_smul ![v, (0 : V)] (1 : Fin 2) c w)

/-- The ordered bilinear evaluation is unchanged by currying. -/
theorem twoFormBilin_apply (a : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) :
    a.twoFormBilin v w = a ![v, w] := rfl

/-- Alternation forces the diagonal of the associated bilinear form to vanish. -/
@[simp] theorem twoFormBilin_self (a : V [⋀^Fin 2]→L[ℝ] ℝ) (v : V) :
    a.twoFormBilin v v = 0 :=
  a.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)

/-- The bilinear form associated to a genuine two-form is skew symmetric. -/
theorem twoFormBilin_skew (a : V [⋀^Fin 2]→L[ℝ] ℝ) (v w : V) :
    a.twoFormBilin v w = -a.twoFormBilin w v := by
  have h := a.twoFormBilin_self (v + w)
  simp only [map_add, LinearMap.add_apply, twoFormBilin_self] at h
  linarith

/-- Twisting a genuine two-form by an endomorphism, before any positivity claim. -/
def twoFormTwistedBilin (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V) :
    LinearMap.BilinForm ℝ V :=
  a.twoFormBilin.comp LinearMap.id J.toLinearMap

/-- The twisted bilinear form evaluates to the specified form on `v,Jw`. -/
@[simp] theorem twoFormTwistedBilin_apply
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V) (v w : V) :
    a.twoFormTwistedBilin J v w = a ![v, J w] := rfl

/-- Every twisted Gram determinant transforms by the square of the basis determinant. -/
theorem det_twoFormGram_eq_sq_mul
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V) (n : ℕ)
    (b : Module.Basis (Fin (2 * n)) ℝ V) (v : Fin (2 * n) → V) :
    (Matrix.of (fun i j => a ![v i, J (v j)])).det =
      b.det v ^ 2 * (Matrix.of (fun i j => a ![b i, J (b j)])).det := by
  have hm : LinearMap.BilinForm.toMatrix b (a.twoFormTwistedBilin J) =
      Matrix.of (fun i j => a ![b i, J (b j)]) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, twoFormTwistedBilin_apply,
      Matrix.of_apply]
  simpa only [hm, twoFormTwistedBilin_apply] using
    (a.twoFormTwistedBilin J).det_gram_eq_sq_mul_det_toMatrix b v

/-- Compatibility with a complex structure makes the twisted bilinear form symmetric. -/
theorem twoFormTwistedBilin_symm
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hinv : ∀ v w : V, a ![J v, J w] = a ![v, w]) (v w : V) :
    a.twoFormTwistedBilin J v w = a.twoFormTwistedBilin J w v := by
  have h : a.twoFormBilin (J v) (J (J w)) = a.twoFormBilin v (J w) :=
    hinv v (J w)
  rw [hJ, map_neg] at h
  change a.twoFormBilin v (J w) = a.twoFormBilin w (J v)
  rw [← h, a.twoFormBilin_skew (J v) w, neg_neg]


/-- The first wedge power recovers the original two-form with no extra factorial. -/
@[simp] theorem twoFormWedgePower_one (a : V [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormWedgePower a 1 = a := by
  ext v
  change wedgeProduct (constOfIsEmpty ℝ V (Fin 0) 1) a
    (ContinuousLinearMap.mul ℝ ℝ) v = a v
  rw [wedge_product_eq_alternatization]
  have ht :
      (tensorProductMap (constOfIsEmpty ℝ V (Fin 0) 1) a
        (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap =
        a.toAlternatingMap.toMultilinearMap := by
    ext w
    change 1 * a (w ∘ Fin.natAdd 0) = a w
    simp only [one_mul]
    congr 1
    ext i
    exact congrArg w (Fin.ext (by simp))
  rw [ht, AlternatingMap.coe_alternatization]
  simp only [Fintype.card_fin, AlternatingMap.smul_apply, nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

/-- The squared normalized wedge/Gram equality includes the inhabited zero-dimensional case. -/
theorem twoFormWedgePower_zero_sq_eq_gram
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (b : Module.Basis (Fin 0) ℝ V) :
    (twoFormWedgePower a 0 b / (Nat.factorial 0 : ℝ)) ^ 2 =
      (Matrix.of (fun i j : Fin 0 => a ![b i, J (b j)])).det := by
  change (1 / (Nat.factorial 0 : ℝ)) ^ 2 = _
  simp

/-- Positivity against a complex structure implies left nondegeneracy of the two-form. -/
theorem twoFormBilin_nondegenerate_left
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < a ![v, J v])
    (v : V) (hv : ∀ w : V, a.twoFormBilin v w = 0) : v = 0 := by
  by_contra h
  have hp := hpos v h
  have hz := hv (J v)
  change a ![v, J v] = 0 at hz
  linarith

/-- The two-form orthogonal complement of a specified plane. -/
def twoFormPlaneComplement (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) : Submodule ℝ V :=
  LinearMap.ker (a.twoFormBilin e) ⊓ LinearMap.ker (a.twoFormBilin f)

/-- Membership retains both actual two-form orthogonality equations. -/
@[simp] theorem mem_twoFormPlaneComplement
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f v : V) :
    v ∈ a.twoFormPlaneComplement e f ↔
      a.twoFormBilin e v = 0 ∧ a.twoFormBilin f v = 0 := Iff.rfl

/-- Projection away from a nondegenerate two-plane, expressed using the original form. -/
def twoFormPlaneProjection (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) : V →ₗ[ℝ] V :=
  LinearMap.id + (a.twoFormBilin e f)⁻¹ • (a.twoFormBilin f).smulRight e -
    (a.twoFormBilin e f)⁻¹ • (a.twoFormBilin e).smulRight f

/-- Evaluation of the plane-complement projection with its two coefficients visible. -/
@[simp] theorem twoFormPlaneProjection_apply
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f v : V) :
    a.twoFormPlaneProjection e f v =
      v + (a.twoFormBilin f v / a.twoFormBilin e f) • e -
        (a.twoFormBilin e v / a.twoFormBilin e f) • f := by
  simp [twoFormPlaneProjection, div_eq_mul_inv, smul_smul, mul_comm]

/-- The projected vector lies in the actual two-form orthogonal complement. -/
theorem twoFormPlaneProjection_mem
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f v : V) (h : a.twoFormBilin e f ≠ 0) :
    a.twoFormPlaneProjection e f v ∈ a.twoFormPlaneComplement e f := by
  rw [mem_twoFormPlaneComplement, twoFormPlaneProjection_apply]
  constructor
  · simp only [map_sub, map_add, map_smul, smul_eq_mul, twoFormBilin_self,
      mul_zero, add_zero, div_mul_cancel₀ _ h, sub_self]
  · rw [map_sub, map_add, map_smul, map_smul, twoFormBilin_self,
      twoFormBilin_skew a f e]
    simp only [smul_eq_mul, mul_zero, sub_zero, mul_neg, div_mul_cancel₀ _ h,
      add_neg_cancel]

/-- The plane-complement projection fixes every vector in the complement. -/
theorem twoFormPlaneProjection_eq_self
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f v : V)
    (h : v ∈ a.twoFormPlaneComplement e f) : a.twoFormPlaneProjection e f v = v := by
  rw [mem_twoFormPlaneComplement] at h
  simp [twoFormPlaneProjection_apply, h.1, h.2]

/-- A nondegenerate two-plane is killed by its complement projection. -/
theorem twoFormPlaneProjection_left
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (h : a.twoFormBilin e f ≠ 0) :
    a.twoFormPlaneProjection e f e = 0 := by
  rw [twoFormPlaneProjection_apply, twoFormBilin_skew a f e]
  rw [twoFormBilin_self, neg_div, div_self h]
  simp

/-- A nondegenerate two-plane is killed by its complement projection. -/
theorem twoFormPlaneProjection_right
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (h : a.twoFormBilin e f ≠ 0) :
    a.twoFormPlaneProjection e f f = 0 := by
  rw [twoFormPlaneProjection_apply, twoFormBilin_self, div_self h]
  simp

/-- The complement of a complex line is invariant under the compatible complex structure. -/
theorem twoFormPlaneComplement_invariant
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hinv : ∀ v w : V, a ![J v, J w] = a ![v, w])
    (e v : V) (hv : v ∈ a.twoFormPlaneComplement e (J e)) :
    J v ∈ a.twoFormPlaneComplement e (J e) := by
  rw [mem_twoFormPlaneComplement] at hv ⊢
  have h₁ : a.twoFormBilin (J e) (J (J v)) = a.twoFormBilin e (J v) :=
    hinv e (J v)
  rw [hJ, map_neg, hv.2, neg_zero] at h₁
  exact ⟨h₁.symm, (hinv e v).trans hv.1⟩

/-- A two-plane on which the alternating form is nonzero has independent generators. -/
theorem twoFormBilin_linearIndependent_pair
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (h : a.twoFormBilin e f ≠ 0) :
    LinearIndependent ℝ ![e, f] := by
  rw [linearIndependent_fin2]
  constructor
  · change f ≠ 0
    intro hf
    exact h (by rw [hf]; exact (a.twoFormBilin e).map_zero)
  · intro c hc
    have he : c • f = e := hc
    have hz := congrArg (fun v => a.twoFormBilin v f) he
    simp only [map_smul, LinearMap.smul_apply, twoFormBilin_self, smul_zero] at hz
    exact h hz.symm

/-- The original space splits into the nondegenerate two-plane and its form complement. -/
def twoFormPlaneDecomposition
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (h : a.twoFormBilin e f ≠ 0) :
    V ≃ₗ[ℝ] (ℝ × ℝ) × a.twoFormPlaneComplement e f where
  toFun v := ((-(a.twoFormBilin f v / a.twoFormBilin e f),
      a.twoFormBilin e v / a.twoFormBilin e f),
    ⟨a.twoFormPlaneProjection e f v, a.twoFormPlaneProjection_mem e f v h⟩)
  invFun p := p.1.1 • e + p.1.2 • f + p.2
  left_inv v := by
    change -(a.twoFormBilin f v / a.twoFormBilin e f) • e +
      (a.twoFormBilin e v / a.twoFormBilin e f) • f +
      a.twoFormPlaneProjection e f v = v
    rw [twoFormPlaneProjection_apply]
    module
  right_inv p := by
    have hp := p.2.property
    rw [mem_twoFormPlaneComplement] at hp
    ext
    · simp only [map_add, map_smul, smul_eq_mul, twoFormBilin_self, hp.2,
        twoFormBilin_skew a f e]
      field_simp
      ring
    · simp only [map_add, map_smul, smul_eq_mul, twoFormBilin_self, hp.1]
      field_simp
      ring
    · simp only [map_add, map_smul, twoFormPlaneProjection_left a e f h,
        twoFormPlaneProjection_right a e f h, smul_zero, zero_add,
        twoFormPlaneProjection_eq_self a e f p.2 p.2.property]
  map_add' v w := by
    ext <;> simp only [map_add, add_div, neg_add, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add]
  map_smul' c v := by
    ext <;> simp only [map_smul, smul_eq_mul, mul_div_assoc, mul_neg,
      Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]

/-- Removing a nondegenerate two-plane lowers the real dimension by exactly two. -/
theorem finrank_twoFormPlaneComplement [FiniteDimensional ℝ V]
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (h : a.twoFormBilin e f ≠ 0) :
    2 + Module.finrank ℝ (a.twoFormPlaneComplement e f) = Module.finrank ℝ V := by
  have hd := (a.twoFormPlaneDecomposition e f h).finrank_eq
  simpa only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd] using hd.symm

/-- In real dimension two the complete squared wedge/Gram identity holds in every basis. -/
theorem twoFormWedgePower_one_sq_eq_gram
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (b : Module.Basis (Fin 2) ℝ V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hpos : ∀ v : V, v ≠ 0 → 0 < a ![v, J v]) :
    (twoFormWedgePower a 1 b / (Nat.factorial 1 : ℝ)) ^ 2 =
      (Matrix.of (fun i j => a ![b i, J (b j)])).det := by
  let e := b 0
  have hc : a.twoFormBilin e (J e) ≠ 0 := ne_of_gt (hpos e (b.ne_zero 0))
  have hd : Fintype.card (Fin 2) = Module.finrank ℝ V :=
    (Module.finrank_eq_card_basis b).symm
  let p : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank (a.twoFormBilin_linearIndependent_pair e (J e) hc) hd
  have hp : (p : Fin 2 → V) = ![e, J e] :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hgram : (Matrix.of (fun i j => a ![p i, J (p j)])).det =
      (a.twoFormBilin e (J e)) ^ 2 := by
    rw [Matrix.det_fin_two]
    change a.twoFormBilin (p 0) (J (p 0)) * a.twoFormBilin (p 1) (J (p 1)) -
      a.twoFormBilin (p 0) (J (p 1)) * a.twoFormBilin (p 1) (J (p 0)) = _
    rw [hp]
    change a.twoFormBilin e (J e) * a.twoFormBilin (J e) (J (J e)) -
      a.twoFormBilin e (J (J e)) * a.twoFormBilin (J e) (J e) = _
    rw [hJ, map_neg, map_neg, twoFormBilin_self, twoFormBilin_self,
      twoFormBilin_skew a (J e) e]
    ring
  rw [det_twoFormGram_eq_sq_mul a J 1 p b, hgram,
    normalized_twoFormWedgePower_apply_eq_det_mul a 1 p b]
  have hw : twoFormWedgePower a 1 p / (Nat.factorial 1 : ℝ) = a.twoFormBilin e (J e) := by
    rw [twoFormWedgePower_one, hp]
    simp only [Nat.factorial_one, Nat.cast_one, div_one, twoFormBilin_apply]
  rw [hw, mul_pow]

/-- Restriction to the actual invariant complement preserves all three compatibility hypotheses. -/
theorem twoFormPlaneComplement_compatible
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hinv : ∀ v w : V, a ![J v, J w] = a ![v, w])
    (hpos : ∀ v : V, v ≠ 0 → 0 < a ![v, J v]) (e : V) :
    let W := a.twoFormPlaneComplement e (J e)
    let K : W →L[ℝ] W := J.restrict (fun v hv =>
      a.twoFormPlaneComplement_invariant J hJ hinv e v hv)
    let β := a.compContinuousLinearMap W.subtypeL
    (∀ v : W, K (K v) = -v) ∧
    (∀ v w : W, β ![K v, K w] = β ![v, w]) ∧
    (∀ v : W, v ≠ 0 → 0 < β ![v, K v]) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    exact hJ v
  · intro v w
    simp only [compContinuousLinearMap_apply]
    convert hinv v w using 1 <;>
      congr 1 <;> ext i <;> fin_cases i <;> rfl
  · intro v hv
    simp only [compContinuousLinearMap_apply]
    convert hpos v (fun hz => hv (Subtype.ext hz)) using 1
    congr 1
    ext i
    fin_cases i <;> rfl

section Pullback

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pullback by the same linear map commutes with the actual scalar wedge product. -/
theorem wedgeProduct_compContinuousLinearMap_apply {m n : ℕ}
    (g : V [⋀^Fin m]→L[ℝ] ℝ) (h : V [⋀^Fin n]→L[ℝ] ℝ)
    (L : W →L[ℝ] V) (v : Fin (m + n) → W) :
    wedgeProduct (g.compContinuousLinearMap L) (h.compContinuousLinearMap L)
        (ContinuousLinearMap.mul ℝ ℝ) v =
      wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ) (L ∘ v) := by
  rw [wedge_product_eq_alternatization, wedge_product_eq_alternatization]
  congr 1
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1

/-- Pullback commutes with every recursive wedge power, including the scalar unit. -/
theorem twoFormWedgePower_compContinuousLinearMap_apply
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (L : W →L[ℝ] V) (n : ℕ) (v : Fin (2 * n) → W) :
    twoFormWedgePower (a.compContinuousLinearMap L) n v =
      twoFormWedgePower a n (L ∘ v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have heq : twoFormWedgePower (a.compContinuousLinearMap L) n =
        (twoFormWedgePower a n).compContinuousLinearMap L := by
      ext w
      exact ih w
    simp only [twoFormWedgePower, heq, domDomCongr_apply,
      wedgeProduct_compContinuousLinearMap_apply]
    rfl

end Pullback

/-- Splitting the actual shuffle sum according to the position of its first vector.
This is the contraction step for the wedge product, with the right shuffle sign explicit. -/
theorem uncurrySum_first_vector {m n : ℕ}
    (F : V [⋀^Fin (m + 1)]→L[ℝ] V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (x : V) (w : Fin (m + 1) ⊕ Fin (n + 1) → V) (hw : w (Sum.inl 0) = x) :
    uncurrySum F w =
      uncurrySum (curryFin F x) (w ∘ Sum.map Fin.succ id) -
      uncurrySum (curryFinRight F x)
        (fun y => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
          (Sum.map id Fin.succ y))) := by
  classical
  let P : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1)) → Prop :=
    fun q => ∀ τ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)),
      Quotient.mk'' τ = q → ∃ k, τ⁻¹ (Sum.inl 0) = Sum.inl k
  let Q : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1)) → Prop :=
    fun q => ∀ τ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)),
      Quotient.mk'' τ = q → ∃ k, τ⁻¹ (Sum.inl 0) = Sum.inr k
  have hPQ : ∀ q, Q q ↔ ¬ P q := by
    intro q
    constructor
    · intro hq hp
      obtain ⟨i, hi⟩ := hq q.out (Quotient.out_eq q)
      obtain ⟨j, hj⟩ := hp q.out (Quotient.out_eq q)
      cases hi.symm.trans hj
    · intro hp
      cases hq : q.out⁻¹ (Sum.inl 0) with
      | inl i =>
          exfalso
          apply hp
          intro τ hτ
          exact shuffleLeftRestrict_subtype_of_inv q.out ⟨i, hq⟩ τ
            (hτ.trans (Quotient.out_eq q).symm)
      | inr j =>
          intro τ hτ
          exact shuffleRightRestrict_subtype_of_inv q.out ⟨j, hq⟩ τ
            (hτ.trans (Quotient.out_eq q).symm)
  have hl : (∑ q : {q // P q}, uncurrySum.summand F q.val w) =
      uncurrySum (curryFin F x) (w ∘ Sum.map Fin.succ id) := by
    rw [uncurrySum_apply, _root_.sum_apply]
    apply Fintype.sum_equiv shuffleLeftRestrict
    intro q
    have hh := summand_left_match F x w hw q.val.out
      (q.property _ (Quotient.out_eq q.val)) (shuffleLeftRestrict q).out (by
        simp only [Quotient.out_eq])
    simpa only [Quotient.out_eq] using hh
  have hr : (∑ q : {q // Q q}, uncurrySum.summand F q.val w) =
      -uncurrySum (curryFinRight F x)
        (fun y => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
          (Sum.map id Fin.succ y))) := by
    rw [uncurrySum_apply, _root_.sum_apply, ← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv shuffleRightRestrict
    intro q
    have hh := summand_right_match F x w hw q.val.out
      (q.property _ (Quotient.out_eq q.val)) (shuffleRightRestrict q).out (by
        simp only [Quotient.out_eq])
    simpa only [Quotient.out_eq] using hh
  have hnr : (∑ q : {q // ¬ P q}, uncurrySum.summand F q.val w) =
      ∑ q : {q // Q q}, uncurrySum.summand F q.val w :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight (fun q => (hPQ q).symm)) _ _ (fun _ => rfl)
  rw [uncurrySum_apply, _root_.sum_apply,
    ← Fintype.sum_subtype_add_sum_subtype P (fun q => uncurrySum.summand F q w),
    hl, hnr, hr, sub_eq_add_neg]

private theorem sum_cons_rotate {m n : ℕ}
    (T : V [⋀^(Fin (m + 1) ⊕ Fin n)]→L[ℝ] ℝ)
    (y : V) (u : Fin m → V) (v : Fin n → V) :
    T (Sum.elim (Fin.cons y u) v) =
      (-1 : ℝ) ^ m * T (Sum.elim (Fin.snoc u y) v) := by
  classical
  let σ : Equiv.Perm (Fin (m + 1) ⊕ Fin n) :=
    Equiv.sumCongr (finRotate (m + 1)) (Equiv.refl _)
  have h := T.toAlternatingMap.map_congr_perm σ (v := Sum.elim (Fin.cons y u) v)
  have hv : Sum.elim (Fin.cons y u) v ∘ σ = Sum.elim (Fin.snoc u y) v := by
    funext i
    cases i <;> simp [σ, Fin.snoc_eq_cons_rotate]
  rw [hv] at h
  simpa [σ, Equiv.Perm.sign_sumCongr, Units.smul_def, zsmul_eq_mul] using h

/-- The contraction formula for the actual scalar wedge, in two consecutive blocks. -/
theorem wedgeProduct_cons_addCases {m n : ℕ}
    (g : V [⋀^Fin (m + 1)]→L[ℝ] ℝ) (h : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (x : V) (u : Fin m → V) (v : Fin (n + 1) → V) :
    wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ) (Fin.addCases (Fin.cons x u) v) =
      wedgeProduct (curryFin g x) h (ContinuousLinearMap.mul ℝ ℝ) (Fin.addCases u v) +
      (-1 : ℝ) ^ (m + 1) *
        wedgeProduct g (curryFin h x) (ContinuousLinearMap.mul ℝ ℝ)
          (Fin.addCases (Fin.snoc u (v 0)) (Fin.tail v)) := by
  let F := (ContinuousLinearMap.mul ℝ ℝ).compContinuousAlternatingMap₂ g h
  have hc := uncurrySum_first_vector F x (Sum.elim (Fin.cons x u) v) rfl
  have hl : curryFin F x =
      (ContinuousLinearMap.mul ℝ ℝ).compContinuousAlternatingMap₂ (curryFin g x) h := by
    ext s t
    rfl
  have hr : curryFinRight F x =
      (ContinuousLinearMap.mul ℝ ℝ).compContinuousAlternatingMap₂ g (curryFin h x) := by
    ext s t
    rfl
  have hwl : Sum.elim (Fin.cons x u) v ∘ Sum.map Fin.succ id = Sum.elim u v := by
    funext i
    cases i <;> rfl
  have hwr : (fun y => Sum.elim (Fin.cons x u) v
      (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ y))) = Sum.elim (Fin.cons (v 0) u) (Fin.tail v) := by
    funext i
    cases i with
    | inl i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp [Equiv.swap_apply_of_ne_of_ne, Fin.succ_ne_zero]
    | inr i => simp [Equiv.swap_apply_of_ne_of_ne, Fin.succ_ne_zero, Fin.tail]
  rw [hl, hr, hwl, hwr] at hc
  rw [sum_cons_rotate
    (uncurrySum ((ContinuousLinearMap.mul ℝ ℝ).compContinuousAlternatingMap₂ g (curryFin h x)))
    (v 0) u (Fin.tail v)] at hc
  have eval {r s : ℕ} (k : V [⋀^Fin r]→L[ℝ] ℝ) (l : V [⋀^Fin s]→L[ℝ] ℝ)
      (b : Fin r → V) (c : Fin s → V) :
      wedgeProduct k l (ContinuousLinearMap.mul ℝ ℝ) (Fin.addCases b c) =
        uncurrySum ((ContinuousLinearMap.mul ℝ ℝ).compContinuousAlternatingMap₂ k l)
          (Sum.elim b c) := by
    rw [wedgeProduct, uncurryFinAdd, domDomCongr_apply]
    congr 1
    funext i
    cases i <;> simp
  simp only [eval]
  rw [hc, pow_succ]
  ring

/-- Contraction is a graded derivation of the actual wedge product. -/
theorem curryFin_wedgeProduct {m n : ℕ}
    (g : V [⋀^Fin (m + 1)]→L[ℝ] ℝ) (h : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (x : V) :
    curryFin (domDomCongr
        (finCongr (show (m + 1) + (n + 1) = (m + (n + 1)) + 1 by omega))
        (wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ))) x =
      wedgeProduct (curryFin g x) h (ContinuousLinearMap.mul ℝ ℝ) +
      (-1 : ℝ) ^ (m + 1) • domDomCongr
        (finCongr (show (m + 1) + n = m + (n + 1) by omega))
        (wedgeProduct g (curryFin h x) (ContinuousLinearMap.mul ℝ ℝ)) := by
  ext z
  let u : Fin m → V := fun i => z (Fin.castAdd (n + 1) i)
  let v : Fin (n + 1) → V := fun i => z (Fin.natAdd m i)
  have hz : Fin.append u v = z := Fin.append_castAdd_natAdd
  have hL : Fin.append (Fin.cons x u) v =
      Fin.cons x z ∘ finCongr (show (m + 1) + (n + 1) = (m + (n + 1)) + 1 by omega) := by
    rw [Fin.append_cons, hz]
    rfl
  have hR : Fin.append (Fin.snoc u (v 0)) (Fin.tail v) =
      z ∘ finCongr (show (m + 1) + n = m + (n + 1) by omega) := by
    rw [Fin.append_left_snoc, Fin.cons_self_tail, hz]
    rfl
  have hh := wedgeProduct_cons_addCases g h x u v
  change wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ) (Fin.append (Fin.cons x u) v) =
    wedgeProduct (curryFin g x) h (ContinuousLinearMap.mul ℝ ℝ) (Fin.append u v) +
    (-1 : ℝ) ^ (m + 1) * wedgeProduct g (curryFin h x) (ContinuousLinearMap.mul ℝ ℝ)
      (Fin.append (Fin.snoc u (v 0)) (Fin.tail v)) at hh
  rw [hL, hz, hR] at hh
  exact hh

/-- The scalar unit is a right identity for the actual wedge in every degree. -/
theorem wedgeProduct_scalar_unit {m : ℕ} (g : V [⋀^Fin m]→L[ℝ] ℝ) :
    wedgeProduct g (constOfIsEmpty ℝ V (Fin 0) 1) (ContinuousLinearMap.mul ℝ ℝ) = g := by
  ext v
  rw [wedge_product_eq_alternatization]
  have ht : (tensorProductMap g (constOfIsEmpty ℝ V (Fin 0) 1)
      (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap = g.toAlternatingMap.toMultilinearMap := by
    ext w
    change g (w ∘ Fin.castAdd 0) * 1 = g w
    rw [mul_one]
    congr 1
  rw [ht, AlternatingMap.coe_alternatization]
  simp only [Nat.factorial_zero, mul_one, Fintype.card_fin, AlternatingMap.smul_apply,
    nsmul_eq_mul, smul_eq_mul, Nat.add_zero]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]
  rfl

private theorem cast_wedge_left {m m' n : ℕ} (hm : m = m')
    (g : V [⋀^Fin m]→L[ℝ] ℝ) (h : V [⋀^Fin n]→L[ℝ] ℝ) :
    wedgeProduct (domDomCongr (finCongr hm) g) h (ContinuousLinearMap.mul ℝ ℝ) =
      domDomCongr (finCongr (congrArg (fun k => k + n) hm))
        (wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ)) := by
  subst hm
  rfl

private theorem cast_wedge_right {m n n' : ℕ} (hn : n = n')
    (g : V [⋀^Fin m]→L[ℝ] ℝ) (h : V [⋀^Fin n]→L[ℝ] ℝ) :
    wedgeProduct g (domDomCongr (finCongr hn) h) (ContinuousLinearMap.mul ℝ ℝ) =
      domDomCongr (finCongr (congrArg (fun k => m + k) hn))
        (wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ)) := by
  subst hn
  rfl

private theorem cast_curry {m n : ℕ} (hn : m = n)
    (g : V [⋀^Fin (m + 1)]→L[ℝ] ℝ) (x : V) :
    curryFin (domDomCongr (finCongr (congrArg Nat.succ hn)) g) x =
      domDomCongr (finCongr hn) (curryFin g x) := by
  subst hn
  rfl

private theorem cast_cast {m n p : ℕ} (h₁ : m = n) (h₂ : n = p)
    (g : V [⋀^Fin m]→L[ℝ] ℝ) :
    domDomCongr (finCongr h₂) (domDomCongr (finCongr h₁) g) =
      domDomCongr (finCongr (h₁.trans h₂)) g := by
  subst h₁
  subst h₂
  rfl

/-- Appending another copy of the two-form associates with an arbitrary left factor. -/
theorem wedge_twoFormWedgePower_succ {m : ℕ}
    (g : V [⋀^Fin m]→L[ℝ] ℝ) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    domDomCongr (finCongr (show (m + 2 * n) + 2 = m + 2 * (n + 1) by omega))
      (wedgeProduct (wedgeProduct g (twoFormWedgePower a n) (ContinuousLinearMap.mul ℝ ℝ))
        a (ContinuousLinearMap.mul ℝ ℝ)) =
    wedgeProduct g (twoFormWedgePower a (n + 1)) (ContinuousLinearMap.mul ℝ ℝ) := by
  rw [twoFormWedgePower, cast_wedge_right]
  have hh :
      wedgeProduct (wedgeProduct g (twoFormWedgePower a n) (ContinuousLinearMap.mul ℝ ℝ))
        a (ContinuousLinearMap.mul ℝ ℝ) =
      domDomCongr (finCongr (show m + (2 * n + 2) = (m + 2 * n) + 2 by omega))
        (wedgeProduct g (wedgeProduct (twoFormWedgePower a n) a (ContinuousLinearMap.mul ℝ ℝ))
          (ContinuousLinearMap.mul ℝ ℝ)) := (wedge_mul_assoc g (twoFormWedgePower a n) a).symm
  rw [hh, cast_cast]

/-- An even-degree wedge power commutes with a one-form without a sign change. -/
theorem twoFormWedgePower_wedge_oneForm
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) (g : V [⋀^Fin 1]→L[ℝ] ℝ) :
    wedgeProduct (twoFormWedgePower a n) g (ContinuousLinearMap.mul ℝ ℝ) =
      domDomCongr (finCongr (show 1 + 2 * n = 2 * n + 1 by omega))
        (wedgeProduct g (twoFormWedgePower a n) (ContinuousLinearMap.mul ℝ ℝ)) := by
  rw [wedge_antisymm]
  have he : (-1 : ℝ) ^ ((2 * n) * 1) = 1 := by
    rw [Nat.mul_one, pow_mul, neg_one_sq, one_pow]
  rw [he, one_smul]
  rfl

/-- Contracting the actual repeated two-form wedge produces its exact multiplicity. -/
theorem curryFin_twoFormWedgePower
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) (x : V) :
    curryFin (domDomCongr
      (finCongr (show 2 * (n + 1) = (2 * n + 1) + 1 by omega))
      (twoFormWedgePower a (n + 1))) x =
      (n + 1 : ℝ) • domDomCongr (finCongr (show 1 + 2 * n = 2 * n + 1 by omega))
        (wedgeProduct (curryFin a x) (twoFormWedgePower a n) (ContinuousLinearMap.mul ℝ ℝ)) := by
  induction n with
  | zero =>
      rw [twoFormWedgePower_one]
      simp only [Nat.cast_zero, zero_add, one_smul]
      change curryFin a x =
        wedgeProduct (curryFin a x) (constOfIsEmpty ℝ V (Fin 0) 1)
          (ContinuousLinearMap.mul ℝ ℝ)
      rw [wedgeProduct_scalar_unit]
  | succ n ih =>
      let G := domDomCongr
        (finCongr (show 2 * (n + 1) = (2 * n + 1) + 1 by omega))
        (twoFormWedgePower a (n + 1))
      have hs := curryFin_wedgeProduct (m := 2 * n + 1) (n := 1) G a x
      have he : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
        rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
      dsimp only [G] at hs
      rw [he, one_smul, ih] at hs
      simp only [smul_wedge, cast_wedge_left, cast_cast] at hs
      rw [twoFormWedgePower_wedge_oneForm] at hs
      simp only [cast_cast] at hs
      have ha := congrArg (domDomCongr
        (finCongr (show 1 + 2 * (n + 1) = (2 * n + 1) + (1 + 1) by omega)))
        (wedge_twoFormWedgePower_succ (curryFin a x) a n)
      rw [cast_cast] at ha
      rw [ha] at hs
      simpa only [twoFormWedgePower, cast_cast, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul] using hs

/-- The scalar unit is also a left identity, with only the degree identification. -/
theorem scalar_unit_wedgeProduct {m : ℕ} (g : V [⋀^Fin m]→L[ℝ] ℝ) :
    domDomCongr (finCongr (Nat.zero_add m))
      (wedgeProduct (constOfIsEmpty ℝ V (Fin 0) 1) g (ContinuousLinearMap.mul ℝ ℝ)) = g := by
  rw [wedge_antisymm]
  simp only [Nat.zero_mul, pow_zero, one_smul, wedgeProduct_scalar_unit,
    Fin.finAddCongr, cast_cast]
  rfl

/-- A zero-form wedges by multiplication with its genuine scalar value. -/
theorem zeroForm_wedgeProduct {m : ℕ}
    (g : V [⋀^Fin 0]→L[ℝ] ℝ) (h : V [⋀^Fin m]→L[ℝ] ℝ) :
    domDomCongr (finCongr (Nat.zero_add m))
      (wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ)) =
      g Fin.elim0 • h := by
  have hg : g = g Fin.elim0 • constOfIsEmpty ℝ V (Fin 0) 1 := by
    ext v
    change g v = g Fin.elim0 * 1
    rw [mul_one]
    congr 1
    exact Subsingleton.elim _ _
  calc
    _ = domDomCongr (finCongr (Nat.zero_add m))
        (wedgeProduct (g Fin.elim0 • constOfIsEmpty ℝ V (Fin 0) 1) h
          (ContinuousLinearMap.mul ℝ ℝ)) := congrArg
            (fun f => domDomCongr (finCongr (Nat.zero_add m))
              (wedgeProduct f h (ContinuousLinearMap.mul ℝ ℝ))) hg
    _ = _ := by rw [smul_wedge, domDomCongr_smul, scalar_unit_wedgeProduct]

/-- A one-form annihilating every input vector annihilates their whole wedge evaluation. -/
theorem oneForm_wedgeProduct_eq_zero {n : ℕ}
    (g : V [⋀^Fin 1]→L[ℝ] ℝ) (h : V [⋀^Fin n]→L[ℝ] ℝ) (v : Fin (1 + n) → V)
    (hg : ∀ i, g ![v i] = 0) :
    wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ) v = 0 := by
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply]
  have hz : ∑ σ : Equiv.Perm (Fin (1 + n)), Equiv.Perm.sign σ •
      (tensorProductMap g h (ContinuousLinearMap.mul ℝ ℝ)).toMultilinearMap.domDomCongr
        σ v = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    simp only [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe,
      tensorProductMap_apply, ContinuousLinearMap.mul_apply']
    have hv : (fun i => v (σ i)) ∘ Fin.castAdd n = ![v (σ (Fin.castAdd n 0))] := by
      funext i
      fin_cases i
      rfl
    rw [hv, hg, zero_mul, smul_zero]
  rw [hz, smul_zero]

/-- A one-form supported on the first input extracts that input from a wedge evaluation. -/
theorem oneForm_wedgeProduct_cons {n : ℕ}
    (g : V [⋀^Fin 1]→L[ℝ] ℝ) (h : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (x : V) (v : Fin (n + 1) → V) (hg : ∀ i, g ![v i] = 0) :
    domDomCongr (finCongr (show 1 + (n + 1) = (n + 1) + 1 by omega))
      (wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ)) (Fin.cons x v) =
      g ![x] * h v := by
  have hc := curryFin_wedgeProduct (m := 0) g h x
  have he := congrArg (fun f => domDomCongr (finCongr (Nat.zero_add (n + 1))) f v) hc
  simp only [domDomCongr_add, domDomCongr_smul, cast_cast, add_apply, smul_apply] at he
  rw [zeroForm_wedgeProduct] at he
  have hz : domDomCongr (finCongr (show 1 + n = n + 1 by omega))
      (wedgeProduct g (curryFin h x) (ContinuousLinearMap.mul ℝ ℝ)) v = 0 := by
    rw [domDomCongr_apply]
    apply oneForm_wedgeProduct_eq_zero
    intro i
    exact hg _
  rw [hz, smul_zero, add_zero] at he
  convert he using 1
  · simp only [curryFin_apply, domDomCongr_apply]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  · rfl

/-- First-input extraction, including the zero-degree second factor. -/
theorem oneForm_wedgeProduct_cons_all {n : ℕ}
    (g : V [⋀^Fin 1]→L[ℝ] ℝ) (h : V [⋀^Fin n]→L[ℝ] ℝ)
    (x : V) (v : Fin n → V) (hg : ∀ i, g ![v i] = 0) :
    domDomCongr (finCongr (show 1 + n = n + 1 by omega))
      (wedgeProduct g h (ContinuousLinearMap.mul ℝ ℝ)) (Fin.cons x v) =
      g ![x] * h v := by
  cases n with
  | zero =>
      have hh : h = h Fin.elim0 • constOfIsEmpty ℝ V (Fin 0) 1 := by
        ext w
        change h w = h Fin.elim0 * 1
        rw [mul_one]
        congr 1
        exact Subsingleton.elim _ _
      rw [hh, wedge_smul, wedgeProduct_scalar_unit]
      simp only [domDomCongr_smul, smul_apply, smul_eq_mul]
      change h Fin.elim0 * g (Fin.cons x v) = g ![x] * (h Fin.elim0 * 1)
      rw [mul_one, mul_comm]
      congr 1
      congr 1
      funext i
      fin_cases i
      rfl
  | succ n => exact oneForm_wedgeProduct_cons g h x v hg

/-- Evaluation on a separated plane removes exactly one two-form factor. -/
theorem twoFormWedgePower_cons_cons
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) (e f : V) (v : Fin (2 * n) → V)
    (hv : ∀ i, a ![e, v i] = 0) :
    domDomCongr (finCongr (show 2 * (n + 1) = (2 * n + 1) + 1 by omega))
      (twoFormWedgePower a (n + 1)) (Fin.cons e (Fin.cons f v)) =
      (n + 1 : ℝ) * a ![e, f] * twoFormWedgePower a n v := by
  have hc := congrArg (fun g => g (Fin.cons f v)) (curryFin_twoFormWedgePower a n e)
  simp only [curryFin_apply, smul_apply, smul_eq_mul] at hc
  rw [oneForm_wedgeProduct_cons_all] at hc
  · have hh : Fin.cons e ![f] = ![e, f] := by
      ext i
      fin_cases i <;> rfl
    simpa only [curryFin_apply, hh, mul_assoc] using hc
  · intro i
    exact hv i

/-- Adjoining the separated plane to a basis of its actual form complement. -/
def twoFormPlaneBasis {m : ℕ}
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (hc : a.twoFormBilin e f ≠ 0)
    (b : Module.Basis (Fin m) ℝ (a.twoFormPlaneComplement e f)) :
    Module.Basis (Fin (2 + m)) ℝ V :=
  (((Module.Basis.finTwoProd ℝ).prod b).map
    (a.twoFormPlaneDecomposition e f hc).symm).reindex finSumFinEquiv

/-- The adapted basis consists of the two plane generators followed by the complement basis. -/
theorem twoFormPlaneBasis_coe {m : ℕ}
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (hc : a.twoFormBilin e f ≠ 0)
    (b : Module.Basis (Fin m) ℝ (a.twoFormPlaneComplement e f)) :
    (a.twoFormPlaneBasis e f hc b : Fin (2 + m) → V) =
      Fin.append ![e, f] (fun i => (b i : V)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [twoFormPlaneBasis, Module.Basis.reindex_apply,
      finSumFinEquiv_symm_apply_castAdd, Module.Basis.map_apply,
      Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Fin.append_left]
    fin_cases j <;> simp [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
      twoFormPlaneDecomposition]
  · simp only [twoFormPlaneBasis, Module.Basis.reindex_apply,
      finSumFinEquiv_symm_apply_natAdd, Module.Basis.map_apply,
      Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      Fin.append_right]
    change (0 : ℝ) • e + (0 : ℝ) • f + (b j : V) = b j
    simp

/-- The separated basis in the consecutive-index convention used by contraction. -/
theorem twoFormPlaneBasis_reindex_coe {m : ℕ}
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (e f : V) (hc : a.twoFormBilin e f ≠ 0)
    (b : Module.Basis (Fin m) ℝ (a.twoFormPlaneComplement e f)) :
    ((a.twoFormPlaneBasis e f hc b).reindex
        (finCongr (show 2 + m = (m + 1) + 1 by omega)) : Fin ((m + 1) + 1) → V) =
      Fin.cons e (Fin.cons f (fun i => (b i : V))) := by
  funext i
  simp only [Module.Basis.reindex_apply]
  rw [twoFormPlaneBasis_coe]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · have hk : (finCongr (show 2 + m = m + 1 + 1 by omega)).symm k.succ.succ =
          Fin.natAdd 2 k := by ext; simp; omega
      rw [hk, Fin.append_right]
      rfl

private theorem det_gram_cons_of_orthogonal {m : ℕ}
    (G : LinearMap.BilinForm ℝ V) (e : V) (v : Fin m → V)
    (h : ∀ i, G e (v i) = 0) :
    (Matrix.of (fun i j : Fin (m + 1) =>
      G (Fin.cons (α := fun _ => V) e v i) (Fin.cons (α := fun _ => V) e v j))).det =
      G e e * (Matrix.of (fun i j => G (v i) (v j))).det := by
  have hh := G.det_gram_cons_eq_mul_of_orthogonal e v (fun _ => (0 : ℝ))
    (fun i => by simp only [zero_smul, Finset.sum_const_zero, zero_sub,
      map_neg, LinearMap.neg_apply, h, neg_zero])
  simpa only [zero_smul, Finset.sum_const_zero, zero_sub, map_neg,
    LinearMap.neg_apply, neg_neg] using hh

/-- The actual twisted Gram determinant splits off the square of a compatible plane area. -/
theorem det_twoFormGram_cons_cons {m : ℕ}
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hinv : ∀ v w : V, a ![J v, J w] = a ![v, w])
    (e : V) (v : Fin m → V)
    (hv : ∀ i, v i ∈ a.twoFormPlaneComplement e (J e)) :
    (Matrix.of (fun i j : Fin ((m + 1) + 1) => a.twoFormTwistedBilin J
      (Fin.cons (α := fun _ => V) e (Fin.cons (α := fun _ => V) (J e) v) i)
      (Fin.cons (α := fun _ => V) e (Fin.cons (α := fun _ => V) (J e) v) j))).det =
      a.twoFormBilin e (J e) ^ 2 *
        (Matrix.of (fun i j => a.twoFormTwistedBilin J (v i) (v j))).det := by
  have ho : ∀ i, a.twoFormTwistedBilin J e (Fin.cons (α := fun _ => V) (J e) v i) = 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change a.twoFormBilin e (J (J e)) = 0
      rw [hJ, map_neg, twoFormBilin_self, neg_zero]
    · exact (a.twoFormPlaneComplement_invariant J hJ hinv e (v j) (hv j)).1
  have ho' : ∀ i, a.twoFormTwistedBilin J (J e) (v i) = 0 := by
    intro i
    exact (a.twoFormPlaneComplement_invariant J hJ hinv e (v i) (hv i)).2
  rw [det_gram_cons_of_orthogonal _ _ _ ho, det_gram_cons_of_orthogonal _ _ _ ho']
  change a.twoFormBilin e (J e) * (a.twoFormBilin (J e) (J (J e)) * _) = _
  rw [hJ, map_neg, twoFormBilin_skew a (J e) e, neg_neg]
  ring

private theorem det_gram_reindex {m n : ℕ}
    (G : LinearMap.BilinForm ℝ V) (b : Module.Basis (Fin m) ℝ V) (e : Fin m ≃ Fin n) :
    (Matrix.of (fun i j => G (b.reindex e i) (b.reindex e j))).det =
      (Matrix.of (fun i j => G (b i) (b j))).det := by
  have h := Matrix.det_submatrix_equiv_self e.symm (Matrix.of (fun i j => G (b i) (b j)))
  convert h using 1
  congr 1
  ext i j
  simp only [Module.Basis.reindex_apply, Matrix.of_apply, Matrix.submatrix_apply]

/-- The complete compatible two-form Gram identity, in every real basis and every dimension. -/
theorem twoFormWedgePower_sq_eq_gram [FiniteDimensional ℝ V]
    (n : ℕ) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (b : Module.Basis (Fin (2 * n)) ℝ V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hinv : ∀ v w : V, a ![J v, J w] = a ![v, w])
    (hpos : ∀ v : V, v ≠ 0 → 0 < a ![v, J v]) :
    (twoFormWedgePower a n b / (Nat.factorial n : ℝ)) ^ 2 =
      (Matrix.of (fun i j => a ![b i, J (b j)])).det := by
  induction n generalizing V with
  | zero => exact twoFormWedgePower_zero_sq_eq_gram a J b
  | succ n ih =>
      let e := b 0
      have hc : a.twoFormBilin e (J e) ≠ 0 := ne_of_gt (hpos e (b.ne_zero 0))
      let W := a.twoFormPlaneComplement e (J e)
      let K : W →L[ℝ] W := J.restrict (fun v hv =>
        a.twoFormPlaneComplement_invariant J hJ hinv e v hv)
      let β := a.compContinuousLinearMap W.subtypeL
      have hcompat := a.twoFormPlaneComplement_compatible J hJ hinv hpos e
      have hdim : Module.finrank ℝ W = 2 * n := by
        have hd := a.finrank_twoFormPlaneComplement e (J e) hc
        rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hd
        dsimp only [W]
        omega
      let bw : Module.Basis (Fin (2 * n)) ℝ W :=
        (Module.finBasis ℝ W).reindex (finCongr hdim)
      have hi := ih β K bw hcompat.1 hcompat.2.1 hcompat.2.2
      let q : Module.Basis (Fin ((2 * n + 1) + 1)) ℝ V :=
        (a.twoFormPlaneBasis e (J e) hc bw).reindex (finCongr (by omega))
      have hq : (q : Fin ((2 * n + 1) + 1) → V) =
          Fin.cons e (Fin.cons (J e) (fun i => (bw i : V))) :=
        a.twoFormPlaneBasis_reindex_coe e (J e) hc bw
      let p : Module.Basis (Fin (2 * (n + 1))) ℝ V :=
        q.reindex (finCongr (by omega))
      have hw : twoFormWedgePower a (n + 1) p =
          (n + 1 : ℝ) * a.twoFormBilin e (J e) * twoFormWedgePower β n bw := by
        have hh := a.twoFormWedgePower_cons_cons n e (J e) (fun i => (bw i : V))
          (fun i => (bw i).property.1)
        rw [← hq] at hh
        rw [twoFormWedgePower_compContinuousLinearMap_apply]
        simp only [p, Module.Basis.coe_reindex]
        convert hh using 1
        · rw [domDomCongr_apply]
          congr 1
        · rw [twoFormBilin_apply]
          congr 1
      have hg : (Matrix.of (fun i j => a ![p i, J (p j)])).det =
          a.twoFormBilin e (J e) ^ 2 *
            (Matrix.of (fun i j => β ![bw i, K (bw j)])).det := by
        change (Matrix.of (fun i j => a.twoFormTwistedBilin J (p i) (p j))).det = _
        rw [show p = q.reindex (finCongr (show (2 * n + 1) + 1 = 2 * (n + 1) by omega))
          from rfl, det_gram_reindex, hq, det_twoFormGram_cons_cons a J hJ hinv]
        · congr 1
          congr 1
          ext i j
          simp only [β, compContinuousLinearMap_apply, twoFormTwistedBilin_apply]
          apply congrArg a
          ext k
          fin_cases k <;> rfl
        · intro i
          exact (bw i).property
      have hp : (twoFormWedgePower a (n + 1) p / (Nat.factorial (n + 1) : ℝ)) ^ 2 =
          (Matrix.of (fun i j => a ![p i, J (p j)])).det := by
        rw [hw, hg, ← hi, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [normalized_twoFormWedgePower_apply_eq_det_mul a (n + 1) p b,
        det_twoFormGram_eq_sq_mul a J (n + 1) p b, mul_pow, hp]

/-- Strict positivity makes the actual twisted Gram determinant nonzero in every basis. -/
theorem det_twoFormGram_ne_zero {m : ℕ}
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (b : Module.Basis (Fin m) ℝ V)
    (hpos : ∀ v : V, v ≠ 0 → 0 < a ![v, J v]) :
    (Matrix.of (fun i j => a ![b i, J (b j)])).det ≠ 0 := by
  have hg : (a.twoFormTwistedBilin J).Nondegenerate := by
    constructor <;> intro v hv <;> by_contra hn
    · exact (ne_of_gt (hpos v hn)) (hv v)
    · exact (ne_of_gt (hpos v hn)) (hv v)
  have hm : LinearMap.BilinForm.toMatrix b (a.twoFormTwistedBilin J) =
      Matrix.of (fun i j => a ![b i, J (b j)]) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, twoFormTwistedBilin_apply, Matrix.of_apply]
  simpa only [hm] using (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hg

/-- The normalized top wedge of a compatible positive form cannot vanish. -/
theorem normalized_twoFormWedgePower_ne_zero [FiniteDimensional ℝ V]
    (n : ℕ) (a : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (b : Module.Basis (Fin (2 * n)) ℝ V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hinv : ∀ v w : V, a ![J v, J w] = a ![v, w])
    (hpos : ∀ v : V, v ≠ 0 → 0 < a ![v, J v]) :
    twoFormWedgePower a n b / (Nat.factorial n : ℝ) ≠ 0 := by
  intro h
  have hh := twoFormWedgePower_sq_eq_gram n a J b hJ hinv hpos
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  exact det_twoFormGram_ne_zero a J b hpos hh.symm

private theorem continuous_cast {m n : ℕ} (h : m = n) :
    Continuous (domDomCongr (finCongr h) :
      (V [⋀^Fin m]→L[ℝ] ℝ) → (V [⋀^Fin n]→L[ℝ] ℝ)) := by
  subst h
  exact continuous_id

/-- Repeated wedge powers vary continuously with the original two-form. -/
theorem continuous_twoFormWedgePower (n : ℕ) :
    Continuous (fun a : V [⋀^Fin 2]→L[ℝ] ℝ => twoFormWedgePower a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      apply (continuous_cast (show 2 * n + 2 = 2 * (n + 1) by omega)).comp
      exact ((wedgeProductL (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp ih).clm_apply
        continuous_id

/-- Normalized top-wedge evaluation is continuous in the two-form. -/
theorem continuous_normalized_twoFormWedgePower (n : ℕ) (v : Fin (2 * n) → V) :
    Continuous (fun a : V [⋀^Fin 2]→L[ℝ] ℝ =>
      twoFormWedgePower a n v / (Nat.factorial n : ℝ)) :=
  ((continuous_eval_const v).comp (continuous_twoFormWedgePower n)).div_const _

/-- Positive compatible forms retain the sign fixed by a positive reference form. -/
theorem normalized_twoFormWedgePower_pos_of_reference [FiniteDimensional ℝ V]
    (n : ℕ) (a₀ a₁ : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V)
    (b : Module.Basis (Fin (2 * n)) ℝ V)
    (hJ : ∀ v : V, J (J v) = -v)
    (hi₀ : ∀ v w : V, a₀ ![J v, J w] = a₀ ![v, w])
    (hi₁ : ∀ v w : V, a₁ ![J v, J w] = a₁ ![v, w])
    (hp₀ : ∀ v : V, v ≠ 0 → 0 < a₀ ![v, J v])
    (hp₁ : ∀ v : V, v ≠ 0 → 0 < a₁ ![v, J v])
    (hbase : 0 < twoFormWedgePower a₀ n b / (Nat.factorial n : ℝ)) :
    0 < twoFormWedgePower a₁ n b / (Nat.factorial n : ℝ) := by
  let A : ℝ → V [⋀^Fin 2]→L[ℝ] ℝ := fun t => (1 - t) • a₀ + t • a₁
  let F : ℝ → ℝ := fun t => twoFormWedgePower (A t) n b / (Nat.factorial n : ℝ)
  have hcont : Continuous F := (continuous_normalized_twoFormWedgePower n b).comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hzero : F 0 = twoFormWedgePower a₀ n b / (Nat.factorial n : ℝ) := by
    simp [F, A]
  have hone : F 1 = twoFormWedgePower a₁ n b / (Nat.factorial n : ℝ) := by
    simp [F, A]
  have hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t ≠ 0 := by
    intro t ht
    apply normalized_twoFormWedgePower_ne_zero n (A t) J b hJ
    · intro v w
      simp only [A, add_apply, smul_apply, hi₀, hi₁]
    · intro v hv
      simp only [A, add_apply, smul_apply, smul_eq_mul]
      have h₀ := hp₀ v hv
      have h₁ := hp₁ v hv
      by_cases he : t = 1
      · simpa only [he, sub_self, zero_mul, one_mul, zero_add] using h₁
      · have ht' : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 he)
        exact add_pos_of_pos_of_nonneg (mul_pos ht' h₀) (mul_nonneg ht.1 h₁.le)
  rw [← hone]
  by_contra hh
  have hz : (0 : ℝ) ∈ Set.Icc (F 1) (F 0) :=
    ⟨le_of_not_gt hh, by rw [hzero]; exact hbase.le⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn hz
  exact hn t ht he

end ContinuousAlternatingMap

