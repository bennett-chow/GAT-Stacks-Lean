import IndexTheory.Index.OrbitLineZeroTrivialization
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineDuality
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineMultiplication
variable {X : Type*} [MulAction Circle X] [IsCancelSMul Circle X]

/-- Actual opposite-character product, in the original weight-zero fiber. -/
def zeroProduct (n : ℤ) (q : QuotientBase (X := X)) (s : Line n q) (t : Line (-n) q) :
    Line 0 q where
  toFun x := s x*t x
  map_smul' z x := by
    rw [map_smulₛₗ,map_smulₛₗ]
    change ((z:ℂ)^n*s x)*((z:ℂ)^(-n)*t x)=((z:ℂ)^(0:ℤ))*(s x*t x)
    calc
      _ = ((z:ℂ)^n*(z:ℂ)^(-n))*(s x*t x) := by ring
      _ = _ := by rw [← zpow_add₀ z.coe_ne_zero,add_neg_cancel]

omit [IsCancelSMul Circle X] in
@[simp] theorem zeroProduct_apply (n : ℤ) (q : QuotientBase (X := X))
    (s : Line n q) (t : Line (-n) q) (x : Fiber q) : zeroProduct n q s t x=s x*t x := rfl

/-- The canonical opposite-weight pairing uses the proved zero-character
trivialization. Its value is independent of every orbit representative. -/
def pairing (n : ℤ) (q : QuotientBase (X := X)) (s : Line n q) (t : Line (-n) q) : ℂ :=
  OrbitLineZeroTrivialization.zeroEquiv q (zeroProduct n q s t)

theorem pairing_apply (n : ℤ) (q : QuotientBase (X := X))
    (s : Line n q) (t : Line (-n) q) (x : Fiber q) : pairing n q s t=s x*t x := by
  rw [pairing,OrbitLineZeroTrivialization.zeroEquiv_apply q _ x,zeroProduct_apply]

/-- Genuine algebraic duality map on the original equivariant-function fibers. -/
def dualMap (n : ℤ) (q : QuotientBase (X := X)) :
    Line (-n) q →ₗ[ℂ] Module.Dual ℂ (Line n q) where
  toFun t := {
    toFun s := pairing n q s t
    map_add' := by
      intro s r
      simp only [pairing_apply n q _ _ ⟨q.out,Quotient.out_eq q⟩]
      exact add_mul _ _ _
    map_smul' := by
      intro a s
      simp only [pairing_apply n q _ _ ⟨q.out,Quotient.out_eq q⟩]
      change (a*s ⟨q.out,Quotient.out_eq q⟩)*t ⟨q.out,Quotient.out_eq q⟩=
        a*(s ⟨q.out,Quotient.out_eq q⟩*t ⟨q.out,Quotient.out_eq q⟩)
      ring }
  map_add' := by
    intro t r
    ext s
    simp only [LinearMap.add_apply,pairing_apply n q _ _ ⟨q.out,Quotient.out_eq q⟩]
    exact mul_add _ _ _
  map_smul' := by
    intro a t
    ext s
    simp only [LinearMap.smul_apply,pairing_apply n q _ _ ⟨q.out,Quotient.out_eq q⟩]
    change s ⟨q.out,Quotient.out_eq q⟩*(a*t ⟨q.out,Quotient.out_eq q⟩)=
      a*(s ⟨q.out,Quotient.out_eq q⟩*t ⟨q.out,Quotient.out_eq q⟩)
    ring

theorem dualMap_bijective (n : ℤ) (q : QuotientBase (X := X)) :
    Function.Bijective (dualMap n q) := by
  let x : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  let e := evaluation n q x
  let d := evaluation (-n) q x
  have hs (s : Line n q) : s=(s x) • e.symm 1 := by
    apply e.injective
    simp [e]
  constructor
  · intro t r h
    apply d.injective
    change t x=r x
    have h' := LinearMap.congr_fun h (e.symm 1)
    change pairing n q (e.symm 1) t=pairing n q (e.symm 1) r at h'
    simpa only [pairing_apply n q _ _ x,show (e.symm 1) x=1 from e.apply_symm_apply 1,one_mul] using h'
  · intro f
    refine ⟨d.symm (f (e.symm 1)),?_⟩
    ext s
    change pairing n q s (d.symm (f (e.symm 1)))=f s
    rw [pairing_apply n q _ _ x]
    change s x*d (d.symm (f (e.symm 1)))=f s
    rw [d.apply_symm_apply]
    conv_rhs => rw [hs s]
    exact (map_smul f (s x) (e.symm 1)).symm

/-- Canonical algebraic dual identification. No normed tensor/dual total-space
structure or integral Chern sign is asserted here. -/
def dualEquiv (n : ℤ) (q : QuotientBase (X := X)) :
    Line (-n) q ≃ₗ[ℂ] Module.Dual ℂ (Line n q) :=
  LinearEquiv.ofBijective (dualMap n q) (dualMap_bijective n q)

theorem dualEquiv_apply (n : ℤ) (q : QuotientBase (X := X))
    (t : Line (-n) q) (s : Line n q) (x : Fiber q) : dualEquiv n q t s=s x*t x :=
  pairing_apply n q s t x

/-- The perfect pairing commutes with actual equivariant restriction of the
original function fibers. -/
theorem pairing_restrict {Y : Type*} [MulAction Circle Y] [IsCancelSMul Circle Y]
    (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y)
    (n : ℤ) (q : QuotientBase (X := Y))
    (s : Line n (OrbitLinePullback.baseMap j hj q))
    (t : Line (-n) (OrbitLinePullback.baseMap j hj q)) :
    pairing n q (OrbitLinePullback.restrict j hj n q s)
      (OrbitLinePullback.restrict j hj (-n) q t)=
    pairing n (OrbitLinePullback.baseMap j hj q) s t := by
  let y : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  rw [pairing_apply n q _ _ y,
    pairing_apply n (OrbitLinePullback.baseMap j hj q) _ _ (OrbitLinePullback.fiberMap j hj q y)]
  rfl

end IndexTheory.Index.OrbitLineDuality
#lint- only unusedArguments simpNF synTaut
