import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Original nondegenerate positive metric on a finite-dimensional real fiber. -/

namespace DifferentialGeometry.Tensor0SBundle

noncomputable section

structure MetricFiberData (V : Type*) [AddCommGroup V] [Module Real V]
    [FiniteDimensional Real V] where
  flat : V ≃ₗ[Real] Module.Dual Real V
  symm : forall v w : V, flat v w = flat w v
  nonneg : forall v : V, 0 <= flat v v

namespace MetricFiberData

variable {V : Type*} [AddCommGroup V] [Module Real V] [FiniteDimensional Real V]

omit [FiniteDimensional ℝ V] in
private theorem dual_finrank_eq :
    Module.finrank Real V = Module.finrank Real (Module.Dual Real V) :=
  Subspace.dual_finrank_eq.symm

def ofFlat
    (flat : V →ₗ[Real] Module.Dual Real V)
    (hinj : Function.Injective flat)
    (hsymm : forall v w : V, flat v w = flat w v)
    (hnonneg : forall v : V, 0 <= flat v v) :
    MetricFiberData V where
  flat := LinearMap.linearEquivOfInjective flat hinj dual_finrank_eq
  symm := hsymm
  nonneg := hnonneg

def ofBilinForm (B : LinearMap.BilinForm ℝ V) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) : MetricFiberData V :=
  ofFlat B
    (LinearMap.ker_eq_bot.mp
      (LinearMap.separatingLeft_iff_ker_eq_bot.mp
        (LinearMap.BilinForm.separatingLeft_of_anisotropic hpos.anisotropic)))
    hsymm.eq hpos.nonneg

def inner (D : MetricFiberData V) (v w : V) : Real :=
  D.flat v w

@[simp] theorem ofBilinForm_inner (B : LinearMap.BilinForm ℝ V) (hsymm : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) (v w : V) :
    (ofBilinForm B hsymm hpos).inner v w = B v w := rfl

def sharp (D : MetricFiberData V) : Module.Dual Real V ≃ₗ[Real] V :=
  D.flat.symm

@[simp] theorem inner_apply (D : MetricFiberData V) (v w : V) :
    D.inner v w = D.flat v w := by
  rfl

theorem inner_comm (D : MetricFiberData V) (v w : V) :
    D.inner v w = D.inner w v := by
  exact D.symm v w

theorem inner_nonneg (D : MetricFiberData V) (v : V) :
    0 <= D.inner v v := by
  exact D.nonneg v

theorem inner_self_eq_zero_iff (D : MetricFiberData V) (v : V) :
    D.inner v v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hvw : forall w : V, D.inner v w = 0 := by
      intro w
      by_contra hne
      let a := D.inner v w
      let b := D.inner w w
      let t := -((b + 1) / (2 * a))
      have ha : a ≠ 0 := hne
      have hquad : 0 <= D.inner (w + t • v) (w + t • v) :=
        D.inner_nonneg (w + t • v)
      have hcalc : D.inner (w + t • v) (w + t • v) = -1 := by
        have hexpand :
            D.inner (w + t • v) (w + t • v) =
              b + 2 * t * a + t * t * D.inner v v := by
          unfold inner a b
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul]
          rw [D.symm w v]
          simp [inner]
          ring_nf
        rw [hexpand, hv]
        unfold t b a
        field_simp [ha]
        ring
      linarith
    have hflat : D.flat v = 0 := by
      ext w
      exact hvw w
    exact D.flat.injective (by simpa using hflat)
  · intro hv
    simp [hv, inner]

theorem inner_pos_of_ne_zero (D : MetricFiberData V) {v : V} (hv : v ≠ 0) :
    0 < D.inner v v := by
  have hnonneg := D.inner_nonneg v
  have hne : D.inner v v ≠ 0 := by
    intro hzero
    exact hv ((D.inner_self_eq_zero_iff v).1 hzero)
  exact lt_of_le_of_ne' hnonneg hne

@[reducible] def toCore (D : MetricFiberData V) : InnerProductSpace.Core Real V where
  inner := fun v w => D.inner v w
  conj_inner_symm := by
    intro x y
    exact D.symm y x
  re_inner_nonneg := by
    intro x
    simpa using D.inner_nonneg x
  add_left := by
    intro x y z
    simp [MetricFiberData.inner, map_add]
  smul_left := by
    intro x y r
    simp [MetricFiberData.inner, smul_eq_mul]
  definite := by
    intro x hx
    exact (D.inner_self_eq_zero_iff x).1 (by simpa using hx)

theorem toCore_inner (D : MetricFiberData V) (v w : V) :
    letI : InnerProductSpace.Core Real V := D.toCore
    letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup
    letI : InnerProductSpace Real V :=
      @InnerProductSpace.ofCore Real V _ _ _ D.toCore.toCore
    Inner.inner Real v w = D.inner v w := by
  change D.toCore.inner v w = D.inner v w
  rfl

variable {W : Type*} [AddCommGroup W] [Module Real W] [FiniteDimensional Real W]

theorem exists_metric_linearEquiv
    (DV : MetricFiberData V) (DW : MetricFiberData W)
    (hfin : Module.finrank ℝ V = Module.finrank ℝ W) :
    ∃ e : V ≃ₗ[ℝ] W, ∀ v w, DW.inner (e v) (e w) = DV.inner v w := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module Real V := inferInstance
  let addW : AddCommGroup W := inferInstance
  let modW : Module Real W := inferInstance
  let : InnerProductSpace.Core Real V := DV.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real V _ addV modV DV.toCore
  let : AddCommGroup V := addV
  let : Module Real V := modV
  let : InnerProductSpace Real V :=
    @InnerProductSpace.ofCore Real V _ _ _ DV.toCore.toCore
  let : InnerProductSpace.Core Real W := DW.toCore
  let : NormedAddCommGroup W :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real W _ addW modW DW.toCore
  let : AddCommGroup W := addW
  let : Module Real W := modW
  let : InnerProductSpace Real W :=
    @InnerProductSpace.ofCore Real W _ _ _ DW.toCore.toCore
  let bV := stdOrthonormalBasis Real V
  let bW := stdOrthonormalBasis Real W
  let e : V ≃ₗᵢ[Real] W := bV.equiv bW (finCongr hfin)
  refine ⟨e.toLinearEquiv, ?_⟩
  intro v w
  change Inner.inner Real (e v) (e w) = Inner.inner Real v w
  exact e.inner_map_map v w

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def ofInnerProductSpace : MetricFiberData F :=
  ofFlat
    { toFun := fun v => (innerSL ℝ v).toLinearMap
      map_add' := by
        intro v w
        ext z
        exact inner_add_left v w z
      map_smul' := by
        intro c v
        ext z
        exact real_inner_smul_left v z c }
    (by
      intro v w h
      apply ext_inner_right ℝ
      intro z
      exact congrArg (fun f : Module.Dual ℝ F => f z) h)
    (fun v w => (real_inner_comm v w).symm)
    (fun v => real_inner_self_nonneg)

@[simp] theorem ofInnerProductSpace_inner (v w : F) :
    (ofInnerProductSpace (F := F)).inner v w = Inner.inner ℝ v w := rfl

end InnerProductSpace

end MetricFiberData

end

end DifferentialGeometry.Tensor0SBundle
