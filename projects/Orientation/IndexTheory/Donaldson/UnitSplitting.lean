import IndexTheory.Donaldson.IntegralForm
import IndexTheory.Donaldson.Reduction
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Splitting off a vector of square one over the integers

The complement is an actual kernel submodule. The equivalence is integral and
surjective onto the whole lattice; no rational change of basis is used.
-/
namespace IndexTheory.Donaldson
noncomputable section
universe u
variable {V : Type u} [AddCommGroup V] [Module ℤ V]

attribute [local instance] Submodule.module

abbrev unitComplement (B : LinearMap.BilinForm ℤ V) (v : V) : Submodule ℤ V :=
  (B v).ker

local instance (priority := 2000) complementModule
    (B : LinearMap.BilinForm ℤ V) (v : V) : Module ℤ (unitComplement B v) :=
  Submodule.module _

local instance (priority := 2000) splittingModule
    (B : LinearMap.BilinForm ℤ V) (v : V) : Module ℤ (ℤ × unitComplement B v) :=
  Prod.instModule

def complementForm (B : LinearMap.BilinForm ℤ V) (v : V) :
    LinearMap.BilinForm ℤ (unitComplement B v) := B.restrict _

@[simp] theorem complementForm_apply (B : LinearMap.BilinForm ℤ V) (v : V)
    (x y : unitComplement B v) : complementForm B v x y = B x y := rfl

def unitRemainderAdd (B : LinearMap.BilinForm ℤ V) (v : V) (hv : B v v = 1) :
    V →+ unitComplement B v where
  toFun x := ⟨orthogonalRemainder B v x, orthogonalRemainder_orthogonal B v x hv⟩
  map_zero' := by apply Subtype.ext; simp [orthogonalRemainder]
  map_add' := by
    intro x y
    apply Subtype.ext
    change x + y - B v (x + y) • v = (x - B v x • v) + (y - B v y • v)
    simp only [map_add, add_zsmul]
    abel

def unitRemainderMap (B : LinearMap.BilinForm ℤ V) (v : V) (hv : B v v = 1) :
    V →ₗ[ℤ] unitComplement B v where
  toFun := unitRemainderAdd B v hv
  map_add' := (unitRemainderAdd B v hv).map_add
  map_smul' := by
    intro z x
    simpa only [Int.cast_id, RingHom.id_apply] using
      map_intCast_smul (unitRemainderAdd B v hv) ℤ ℤ z x

def unitSplittingEquiv (B : LinearMap.BilinForm ℤ V) (v : V) (hv : B v v = 1) :
    V ≃ₗ[ℤ] ℤ × unitComplement B v := AddEquiv.toIntLinearEquiv {
  toFun x := (B v x, unitRemainderMap B v hv x)
  invFun p := p.1 • v + p.2
  left_inv x := unit_decomposition B v x
  right_inv p := by
    rcases p with ⟨z, x⟩
    have hx : B v x = 0 := x.property
    apply Prod.ext
    · simp [hv, hx]
    · apply Subtype.ext
      simp [unitRemainderMap, unitRemainderAdd, orthogonalRemainder, hv, hx]
  map_add' := by intros; ext <;> simp
  }

theorem complementForm_isSymm (B : LinearMap.BilinForm ℤ V)
    (hB : B.IsSymm) (v : V) : (complementForm B v).IsSymm := by
  exact ⟨fun x y => hB.eq x y⟩

theorem complementForm_positiveDefinite (B : LinearMap.BilinForm ℤ V)
    (hB : PositiveDefinite B) (v : V) : PositiveDefinite (complementForm B v) := by
  intro x hx
  exact hB x (fun h => hx (Subtype.ext h))

/-- Perfectness of the full lattice descends to the integral orthogonal summand. -/
theorem complementForm_isUnimodular (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hB : IsUnimodular B) (v : V) (hv : B v v = 1) :
    IsUnimodular (complementForm B v) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply hB.1
    ext z
    have hx : B v x = 0 := x.property
    have hy : B v y = 0 := y.property
    have h := LinearMap.congr_fun hxy (unitRemainderMap B v hv z)
    simpa [complementForm, unitRemainderMap, unitRemainderAdd, orthogonalRemainder,
      hS.eq (x : V) v, hS.eq (y : V) v, hx, hy] using h
  · intro f
    obtain ⟨x, hx⟩ := hB.2 (f.comp (unitRemainderMap B v hv))
    refine ⟨unitRemainderMap B v hv x, ?_⟩
    ext y
    have hy : B v y = 0 := y.property
    have h := LinearMap.congr_fun hx (y : V)
    simpa [complementForm, unitRemainderMap, unitRemainderAdd, orthogonalRemainder, hy] using h

/-- Characteristic vectors split as an odd coefficient and a characteristic
vector of the complement. This is the step needed to preserve Elkies' bound. -/
theorem characteristic_unit_split (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (v : V) (hv : B v v = 1) (z : ℤ)
    (c : unitComplement B v) (hz : 2 ∣ z - 1)
    (hc : IsCharacteristic (complementForm B v) c) :
    IsCharacteristic B (z • v + c) := by
  intro x
  have hc' := hc (unitRemainderMap B v hv x)
  have hcv : B (c : V) v = 0 := (hS.eq _ _).trans c.property
  have hx := unit_norm_decomposition B hS v x hv
  have heven : 2 ∣ (B v x) * (B v x - 1) :=
    even_iff_two_dvd.mp (Int.even_mul_pred_self (B v x))
  have hodd : 2 ∣ (z - 1) * B v x := dvd_mul_of_dvd_left hz _
  have hsum := dvd_add (dvd_sub hodd heven) hc'
  convert hsum using 1
  simp only [complementForm_apply]
  change B (z • v + c) x - B x x =
    ((z - 1) * B v x - B v x * (B v x - 1)) +
      (B (c : V) (orthogonalRemainder B v x) -
        B (orthogonalRemainder B v x) (orthogonalRemainder B v x))
  simp [orthogonalRemainder, hcv, hv, hS.eq x v]
  ring

theorem unit_pairing_decomposition (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (v x y : V) (hv : B v v = 1) :
    B x y = B v x * B v y + complementForm B v
      (unitRemainderMap B v hv x) (unitRemainderMap B v hv y) := by
  simp [complementForm, unitRemainderMap, unitRemainderAdd,
    orthogonalRemainder, hv, hS.eq x v]
  ring

/-- Integer positivity alone makes distinct, nonopposite unit vectors
orthogonal. No real inner-product or Cauchy--Schwarz infrastructure is needed. -/
theorem unit_vectors_orthogonal (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm)
    (hP : PositiveDefinite B) (v w : V) (hv : B v v = 1) (hw : B w w = 1)
    (hne : v ≠ w) (hneg : v ≠ -w) : B v w = 0 := by
  have hm := hP (v - w) (sub_ne_zero.mpr hne)
  have hp := hP (v + w) (by intro h; exact hneg (eq_neg_of_add_eq_zero_left h))
  simp [hv, hw, hS.eq w v] at hm hp
  omega

theorem unitComplement_finrank [Module.Free ℤ V] [Module.Finite ℤ V]
    (B : LinearMap.BilinForm ℤ V) (v : V) (hv : B v v = 1) :
    Module.finrank ℤ V = 1 + Module.finrank ℤ (unitComplement B v) := by
  have he := (unitSplittingEquiv B v hv).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at he
  exact he

/-- The universal characteristic lower bound survives the integral splitting.
This supports induction once the analytic theta argument produces a unit vector. -/
theorem characteristicBound_complement [Module.Free ℤ V] [Module.Finite ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm) (v : V) (hv : B v v = 1)
    (hbound : CharacteristicBound B) : CharacteristicBound (complementForm B v) := by
  intro c hc
  have hc' := characteristic_unit_split B hS v hv 1 c (by norm_num) hc
  have h := hbound (1 • v + c) hc'
  have hcv : B (c : V) v = 0 := (hS.eq _ _).trans c.property
  have hvc : B v c = 0 := c.property
  rw [unitComplement_finrank B v hv] at h
  simp [hv, hcv, hvc] at h
  simpa [CharacteristicBound, complementForm] using h

/-- A standard complement reconstructs a standard integral lattice. -/
theorem isStandard_of_complement (B : LinearMap.BilinForm ℤ V) (hS : B.IsSymm)
    (v : V) (hv : B v v = 1) (hC : IsStandard (complementForm B v)) : IsStandard B := by
  obtain ⟨n, e, he⟩ := hC
  let f := (unitSplittingEquiv B v hv).trans
    (((LinearEquiv.refl ℤ ℤ).prodCongr e).trans
      (Fin.consLinearEquiv ℤ (fun _ : Fin (n + 1) => ℤ)))
  refine ⟨n + 1, f, ?_⟩
  intro x y
  rw [unit_pairing_decomposition B hS v x y hv, he]
  simp [f, standardForm, Fin.sum_univ_succ, unitSplittingEquiv]
  rfl

/-- The rank-zero base case needs no analytic theta argument. -/
theorem isStandard_of_finrank_zero [Module.Free ℤ V] [Module.Finite ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hzero : Module.finrank ℤ V = 0) : IsStandard B := by
  have : Subsingleton V := (Module.finrank_eq_zero_iff_of_free ℤ V).mp hzero
  refine ⟨0, LinearEquiv.ofSubsingleton V (Fin 0 → ℤ), ?_⟩
  intro x y
  have hx : x = 0 := Subsingleton.elim _ _
  simp [hx]

/-- The still-open analytic input sufficient for Elkies: in positive rank,
the theta argument must produce one actual vector of square one. -/
def ElkiesUnitVectorStatement : Prop :=
  ∀ (L : Type) [AddCommGroup L] [Module ℤ L]
    [Module.Free ℤ L] [Module.Finite ℤ L],
    ∀ B : LinearMap.BilinForm ℤ L,
      B.IsSymm → IsUnimodular B → PositiveDefinite B → CharacteristicBound B →
        0 < Module.finrank ℤ L → ∃ v : L, B v v = 1

/-- Conditional rank induction. The open unit-vector input is not asserted here;
once proved from theta analysis, no further integral-basis construction remains. -/
theorem elkies_of_unitVectorStatement (hunit : ElkiesUnitVectorStatement) :
    ElkiesStatement := by
  have main (n : ℕ) : ∀ (L : Type) [AddCommGroup L] [Module ℤ L]
      [Module.Free ℤ L] [Module.Finite ℤ L],
      ∀ B : LinearMap.BilinForm ℤ L,
        Module.finrank ℤ L = n → B.IsSymm → IsUnimodular B →
          PositiveDefinite B → CharacteristicBound B → IsStandard B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L _ _ _ _ B hr hS hU hP hC
      by_cases hn : n = 0
      · exact isStandard_of_finrank_zero B (hr.trans hn)
      · obtain ⟨v, hv⟩ := hunit L B hS hU hP hC (by omega)
        apply isStandard_of_complement B hS v hv
        have hdrop : Module.finrank ℤ (unitComplement B v) < n := by
          have := unitComplement_finrank B v hv
          omega
        exact ih _ hdrop (unitComplement B v) (complementForm B v) rfl
          (complementForm_isSymm B hS v) (complementForm_isUnimodular B hS hU v hv)
          (complementForm_positiveDefinite B hP v) (characteristicBound_complement B hS v hv hC)
  intro L _ _ _ _ B hS hU hP hC
  exact main (Module.finrank ℤ L) L B rfl hS hU hP hC

end
end IndexTheory.Donaldson
