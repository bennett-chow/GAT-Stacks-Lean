import IndexTheory.Index.OrbitLineMultiplication

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineTensorNaturality
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineMultiplication
open scoped TensorProduct
variable {X Y : Type*} [MulAction Circle X] [MulAction Circle Y]
  [IsCancelSMul Circle X] [IsCancelSMul Circle Y]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y)

omit [IsCancelSMul Circle X] [IsCancelSMul Circle Y] in
/-- Genuine function restriction preserves pointwise multiplication, including
the original integer character weights. -/
theorem restrict_product (n m : ℤ) (q : QuotientBase (X := Y))
    (s : Line (X := X) n (OrbitLinePullback.baseMap j hj q))
    (t : Line (X := X) m (OrbitLinePullback.baseMap j hj q)) :
    OrbitLinePullback.restrict j hj (n+m) q (product n m _ s t)=
      product n m q (OrbitLinePullback.restrict j hj n q s)
        (OrbitLinePullback.restrict j hj m q t) := rfl

/-- The tensor identification commutes with the SAME actual equivariant line
restriction used in ambient, retained and Hopf comparisons. -/
theorem tensor_naturality (n m : ℤ) (q : QuotientBase (X := Y)) :
    (OrbitLinePullback.restrict j hj (n+m) q).toLinearMap.comp
      (tensorEquiv n m (OrbitLinePullback.baseMap j hj q)).toLinearMap=
    (tensorEquiv n m q).toLinearMap.comp
      (TensorProduct.map (OrbitLinePullback.restrict j hj n q).toLinearMap
        (OrbitLinePullback.restrict j hj m q).toLinearMap) := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  change _=tensorEquiv n m q
    (TensorProduct.map (OrbitLinePullback.restrict j hj n q).toLinearMap
      (OrbitLinePullback.restrict j hj m q).toLinearMap (s ⊗ₜ[ℂ] t))
  rw [TensorProduct.map_tmul]
  exact restrict_product j hj n m q s t

end IndexTheory.Index.OrbitLineTensorNaturality
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.OrbitLineTensorNaturality.tensor_naturality
#print axioms IndexTheory.Index.OrbitLineTensorNaturality.tensor_naturality
#lint- only unusedArguments simpNF synTaut
