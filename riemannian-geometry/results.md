[GAT Stacks Lean](../README.md) · [Riemannian Geometry](README.md) · [Proofs by subject](https://ricciflow.org/threetheorems/lean-proofs/#lean-riemannian-geometry)

# Riemannian Geometry in Lean

A multilinear map factors through a tensor product. Alternating maps give differential forms, whose exterior derivative is independent of the chart. Applying the derivative twice gives zero.

## Free spaces and tensor products

<a name="lean-free-vector-space"></a>

### [The basis of the free vector space](https://ricciflow.org/threetheorems/foundations/tensor-products/#free-vector-space)

**Complete Lean formalization**

Mathlib · Johannes Hölzl

For finitely supported functions, the functions supported at one point with value one form a basis.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Finsupp/VectorSpace.lean#L116) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-free-vector-space)

- [`basisSingleOne`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Finsupp/VectorSpace.lean#L116) in `VectorSpace.lean`
- [`coe_basisSingleOne`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Finsupp/VectorSpace.lean#L120) in `VectorSpace.lean`

<a name="lean-free-vector-space-universal"></a>

### [Extending a map from a set](https://ricciflow.org/threetheorems/foundations/tensor-products/#free-vector-space-universal)

**Complete Lean formalization**

Mathlib · Johannes Hölzl

The equivalence between functions on the set and linear maps out of the free vector space gives existence and uniqueness.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Finsupp/LSum.lean#L149) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-free-vector-space-universal)

- [`lift`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Finsupp/LSum.lean#L149) in `LSum.lean`
- [`lift_symm_apply`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Finsupp/LSum.lean#L153) in `LSum.lean`

<a name="lean-tensor-product-universal-property"></a>

### [The tensor product](https://ricciflow.org/threetheorems/foundations/tensor-products/#tensor-product-universal-property)

**Definition in Lean**

Mathlib · Kenny Lau and Mario Carneiro

The construction starts with pairs of vectors. Its relations make the canonical map bilinear, and the lift gives the universal property.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Definition in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L72) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-tensor-product-universal-property)

- [`TensorProduct`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L72) in `Defs.lean`
- [`lift.equiv`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L187) in `Basic.lean`

<a name="lean-tensor-product-existence"></a>

### [Existence of a tensor product](https://ricciflow.org/threetheorems/foundations/tensor-products/#tensor-product-existence)

**Complete Lean formalization**

Mathlib · Kenny Lau and Mario Carneiro

Lean constructs the tensor product and identifies maps out of it with bilinear maps. Evaluating a lift on a pure tensor recovers the original map.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L187) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-tensor-product-existence)

- [`lift.equiv`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L187) in `Basic.lean`
- [`TensorProduct`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L72) in `Defs.lean`
- [`lift.tmul`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L125) in `Basic.lean`
- [`lift.unique`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L138) in `Basic.lean`

<a name="lean-pure-tensors-span"></a>

### [Writing a tensor as a finite sum](https://ricciflow.org/threetheorems/foundations/tensor-products/#pure-tensors-span)

**Complete Lean formalization**

Mathlib · Jz Pan, building on work by Kenny Lau and Mario Carneiro

The two finite lists of vectors in the conclusion give a sum of pure tensors equal to the given tensor.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Finiteness.lean#L180) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-pure-tensors-span)

- [`exists_sum_tmul_eq`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Finiteness.lean#L180) in `Finiteness.lean`
- [`span_tmul_eq_top`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L423) in `Defs.lean`

<a name="lean-tensor-product-basis"></a>

### [A basis of pure tensors](https://ricciflow.org/threetheorems/foundations/tensor-products/#tensor-product-basis)

**Complete Lean formalization**

Mathlib · Jakob von Raumer

Each pair of basis vectors determines one basis element of the tensor product.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L36) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-tensor-product-basis)

- [`tensorProduct`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L36) in `Basis.lean`
- [`tensorProduct_apply`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basis.lean#L43) in `Basis.lean`

<a name="lean-tensor-product-dimension"></a>

### [Dimension of a tensor product](https://ricciflow.org/threetheorems/foundations/tensor-products/#tensor-product-dimension)

**Complete Lean formalization**

Mathlib · Mario Carneiro, Johannes Hölzl, Sander Dahmen, Kim Morrison, Chris Hughes and Anne Baanen

Taking the same scalar field in both factors gives the product of their dimensions.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L367) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-tensor-product-dimension)

- [`Module.finrank_tensorProduct`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L367) in `Constructions.lean`

<a name="lean-tensor-product-linear-maps"></a>

### [Tensor products of linear maps](https://ricciflow.org/threetheorems/foundations/tensor-products/#tensor-product-linear-maps)

**Complete Lean formalization**

Mathlib · Kenny Lau and Mario Carneiro

Values on pure tensors determine the map. The construction respects composition and identity maps.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L58) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-tensor-product-linear-maps)

- [`map_tmul`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L58) in `Map.lean`
- [`ext`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L163) in `Basic.lean`
- [`map_comp`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L104) in `Map.lean`
- [`map_id`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L129) in `Map.lean`

<a name="lean-tensor-associator-symmetry"></a>

### [Associativity and symmetry of tensor products](https://ricciflow.org/threetheorems/foundations/tensor-products/#tensor-associator-symmetry)

**Complete Lean formalization**

Mathlib · Kenny Lau and Mario Carneiro

The two linear equivalences change the parentheses and exchange the factors, respectively.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L140) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-tensor-associator-symmetry)

- [`assoc`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L140) in `Associator.lean`
- [`comm`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L263) in `Basic.lean`

<a name="lean-iterated-tensor-product"></a>

### [Indexed tensor products](https://ricciflow.org/threetheorems/foundations/tensor-products/#iterated-tensor-product)

**Definition in Lean**

Mathlib · Frédéric Dupuis and Eric Wieser

The quotient imposes multilinearity in each slot. The empty family gives the scalar field. Splitting the indices in two gives the binary tensor product of the two families.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Definition in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L102) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-iterated-tensor-product)

- [`PiTensorProduct`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L102) in `Basic.lean`
- [`tprod`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L279) in `Basic.lean`
- [`isEmptyEquiv`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L782) in `Basic.lean`
- [`tmulEquivDep`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L851) in `Basic.lean`
- [`tmulEquivDep_apply`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L868) in `Basic.lean`

<a name="lean-iterated-universal-property"></a>

### [Factoring a multilinear map](https://ricciflow.org/threetheorems/foundations/tensor-products/#iterated-universal-property)

**Complete Lean formalization**

Mathlib · Frédéric Dupuis and Eric Wieser

The linear equivalence gives the unique factorization. Its evaluation rule recovers the original multilinear map on a pure tensor.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L428) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-iterated-universal-property)

- [`lift`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L428) in `Basic.lean`
- [`lift.tprod`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/PiTensorProduct/Basic.lean#L446) in `Basic.lean`

<a name="lean-tensor-permutations-foundation"></a>

### [The signed sum of slot permutations](https://ricciflow.org/threetheorems/foundations/tensor-products/#tensor-permutations-foundation)

**Selected results formalized in Lean**

Mathlib · Eric Wieser and Zhangir Azerbayev

The construction takes the sum over permutations with their signs. This is the unnormalized operation in the reading.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Results in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L836) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-tensor-permutations-foundation)

- [`alternatization`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L836) in `Basic.lean`
- [`alternatization_coe`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L849) in `Basic.lean`

<a name="lean-symmetrization-alternation-projections"></a>

### [Alternatization of an alternating tensor](https://ricciflow.org/threetheorems/foundations/tensor-products/#symmetrization-alternation-projections)

**Selected results formalized in Lean**

Mathlib · Eric Wieser and Zhangir Azerbayev

The signed sum is alternating. Applying it to an alternating map multiplies the map by the factorial of the number of slots.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Results in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L869) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-symmetrization-alternation-projections)

- [`coe_alternatization`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L869) in `Basic.lean`
- [`alternatization`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L836) in `Basic.lean`

<a name="lean-wedge-laws-foundation"></a>

### [The norm and determinant formulas for wedge products](https://ricciflow.org/threetheorems/foundations/tensor-products/#wedge-laws-foundation)

**Selected results formalized in Lean**

Zhengyang Zhang and the DifferentialGeometry contributors, building on Yury Kudryashov’s work

Zhengyang Zhang’s determinant formula evaluates a product of covectors. The norm estimate counts shuffles. The algebraic laws are stated for continuous alternating maps.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Results in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L241) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/tensor-products/#lean-wedge-laws-foundation)

- [`norm_wedge_product_le`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L241) in `Wedge.lean`
- [`wedgeCovectors_apply_det`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/GeometricMeasure/Currents/FormsDuality.lean#L90) in `FormsDuality.lean`
- [`wedge_mul_assoc`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L2110) in `Wedge.lean`
- [`wedge_antisymm`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L2225) in `Wedge.lean`
- [`add_wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L176) in `Wedge.lean`
- [`wedge_add`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L197) in `Wedge.lean`
- [`smul_wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L212) in `Wedge.lean`
- [`wedge_smul`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L227) in `Wedge.lean`

## Alternating maps and differential forms

<a name="lean-alternation-criteria"></a>

### [Permuting the arguments of an alternating map](https://ricciflow.org/threetheorems/foundations/differential-forms/#alternation-criteria)

**Complete Lean formalization**

Mathlib · Eric Wieser and Zhangir Azerbayev

Two equal arguments give zero. A transposition reverses the sign and an arbitrary permutation contributes its sign.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L669) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-alternation-criteria)

- [`map_perm`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L669) in `Basic.lean`
- [`map_eq_zero_of_eq`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L175) in `Basic.lean`
- [`map_swap`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L666) in `Basic.lean`

<a name="lean-alternating-power-dimension"></a>

### [Dimension of an exterior power](https://ricciflow.org/threetheorems/foundations/differential-forms/#alternating-power-dimension)

**Complete Lean formalization**

Mathlib · Sophie Morel and Daniel Morrison

The dimension counts the ways of choosing the required number of basis vectors, with no repetitions.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/ExteriorPower/Basis.lean#L174) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-alternating-power-dimension)

- [`finrank_eq`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/ExteriorPower/Basis.lean#L174) in `Basis.lean`
- [`_root_.Module.Basis.exteriorPower`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/ExteriorPower/Basis.lean#L95) in `Basis.lean`

<a name="lean-wedge-product"></a>

### [The wedge product of forms](https://ricciflow.org/threetheorems/foundations/differential-forms/#wedge-product)

**Definition in Lean**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

At each point the construction wedges two continuous alternating maps and multiplies their real values.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Definition in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L155) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-wedge-product)

- [`wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L155) in `Defs.lean`
- [`wedgeProduct`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L37) in `Wedge.lean`
- [`wedge_product_def`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L50) in `Wedge.lean`

<a name="lean-wedge-well-defined"></a>

### [Smoothness of the wedge product](https://ricciflow.org/threetheorems/foundations/differential-forms/#wedge-well-defined)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

The construction includes a proof in local trivializations that the pointwise product is a smooth section.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L155) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-wedge-well-defined)

- [`wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L155) in `Defs.lean`
- [`wedgeProduct`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L37) in `Wedge.lean`
- [`wedge_product_def`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Multilinear/Alternating/Wedge.lean#L50) in `Wedge.lean`

<a name="lean-wedge-algebra"></a>

### [Algebra of the wedge product](https://ricciflow.org/threetheorems/foundations/differential-forms/#wedge-algebra)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

Additivity and scalar multiplication in each argument give bilinearity. Reindexing the arguments records the block exchange and the change of parentheses.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L393) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-wedge-algebra)

- [`wedge_comm`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L393) in `Defs.lean`
- [`wedge_assoc`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L409) in `Defs.lean`
- [`add_wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L355) in `Defs.lean`
- [`wedge_add`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L365) in `Defs.lean`
- [`smul_wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L375) in `Defs.lean`
- [`wedge_smul`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L384) in `Defs.lean`

<a name="lean-odd-form-square"></a>

### [The square of an odd form](https://ricciflow.org/threetheorems/foundations/differential-forms/#odd-form-square)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

Exchanging the two copies of a form of odd degree changes the sign, so its wedge square vanishes.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L402) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-odd-form-square)

- [`wedge_self_odd_zero`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L402) in `Defs.lean`

<a name="lean-degree-zero-wedge"></a>

### [Constants in the wedge product](https://ricciflow.org/threetheorems/foundations/differential-forms/#degree-zero-wedge)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

Multiplying either argument by a real constant multiplies the product by that constant.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L375) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-degree-zero-wedge)

- [`smul_wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L375) in `Defs.lean`
- [`wedge_smul`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Defs.lean#L384) in `Defs.lean`

<a name="lean-exterior-coordinate-formula"></a>

### [The coordinate formula for the exterior derivative](https://ricciflow.org/threetheorems/foundations/differential-forms/#exterior-coordinate-formula)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

At an interior point the chart representative of the derivative is the exterior derivative of the representative in that chart.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L229) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-exterior-coordinate-formula)

- [`exteriorDerivative_localRepresentation`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L229) in `Basic.lean`

<a name="lean-exterior-derivative-well-defined"></a>

### [Independence of the chart](https://ricciflow.org/threetheorems/foundations/differential-forms/#exterior-derivative-well-defined)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

The local formula holds in every chart containing the interior point. On a manifold without boundary these values form a smooth section.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L229) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-exterior-derivative-well-defined)

- [`exteriorDerivative_localRepresentation`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L229) in `Basic.lean`
- [`exteriorDerivative`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L421) in `Basic.lean`

<a name="lean-exterior-component-antisymmetrization"></a>

### [The alternating derivative in a vector space](https://ricciflow.org/threetheorems/foundations/differential-forms/#exterior-component-antisymmetrization)

**Complete Lean formalization**

Mathlib · Yury Kudryashov and Sam Lindauer

Omit one vector at a time, differentiate in that vector’s direction and take the alternating sum.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Theorem in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean#L199) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-exterior-component-antisymmetrization)

- [`extDeriv_apply`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean#L199) in `Basic.lean`

<a name="lean-exterior-low-degree"></a>

### [Differentiating a zero-form](https://ricciflow.org/threetheorems/foundations/differential-forms/#exterior-low-degree)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

Evaluation on one tangent vector gives the differential of the underlying function on that vector.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/ZeroForm.lean#L254) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-exterior-low-degree)

- [`exteriorDerivative_ofFunction_apply`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/ZeroForm.lean#L254) in `ZeroForm.lean`

<a name="lean-exterior-derivative-characterization"></a>

### [Linearity of the exterior derivative](https://ricciflow.org/threetheorems/foundations/differential-forms/#exterior-derivative-characterization)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

The exterior derivative respects addition and multiplication by a constant on a manifold without boundary.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L510) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-exterior-derivative-characterization)

- [`exteriorDerivative_add`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L510) in `Basic.lean`
- [`exteriorDerivative_smul`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L572) in `Basic.lean`

<a name="lean-exterior-square-zero"></a>

### [The exterior derivative squares to zero](https://ricciflow.org/threetheorems/foundations/differential-forms/#exterior-square-zero)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

On a manifold without boundary the second exterior derivative of every smooth form vanishes.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L610) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-exterior-square-zero)

- [`exteriorDerivative_sq`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L610) in `Basic.lean`

<a name="lean-exterior-leibniz"></a>

### [The graded product rule](https://ricciflow.org/threetheorems/foundations/differential-forms/#exterior-leibniz)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

Passing the derivative across the first factor contributes a minus sign exactly when that factor has odd degree.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Leibniz.lean#L574) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-exterior-leibniz)

- [`exteriorDerivative_wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Leibniz.lean#L574) in `Leibniz.lean`

<a name="lean-pullback-form-laws"></a>

### [Pullback and the exterior derivative](https://ricciflow.org/threetheorems/foundations/differential-forms/#pullback-form-laws)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

Pullback by a smooth map preserves wedge products. On manifolds without boundary it also commutes with the exterior derivative.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Pullback.lean#L568) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-pullback-form-laws)

- [`pullback_wedge`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Pullback.lean#L568) in `Pullback.lean`
- [`exteriorDerivative_pullback`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Pullback.lean#L357) in `Pullback.lean`

<a name="lean-closed-exact-forms"></a>

### [Exact forms are closed](https://ricciflow.org/threetheorems/foundations/differential-forms/#closed-exact-forms)

**Complete Lean formalization**

The DifferentialGeometry contributors, building on Yury Kudryashov’s work on forms

Writing a form as an exterior derivative reduces closedness to the vanishing of the second exterior derivative.

[GitHub repository](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f) · [Theorem in Lean](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Exact.lean#L31) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#geometry-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-closed-exact-forms)

- [`exact_closed`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Exact.lean#L31) in `Exact.lean`
- [`exteriorDerivative_sq`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/DifferentialForm/Basic.lean#L610) in `Basic.lean`

<a name="lean-interior-product"></a>

### [Inserting a tangent vector](https://ricciflow.org/threetheorems/foundations/differential-forms/#interior-product)

**Definition in Lean**

Mathlib · Eric Wieser

Fixing the first argument of an alternating map leaves an alternating map in the remaining arguments.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Definition in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Curry.lean#L33) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-interior-product)

- [`curryLeft`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Curry.lean#L33) in `Curry.lean`
- [`curryLeft_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Curry.lean#L42) in `Curry.lean`

<a name="lean-interior-product-leibniz"></a>

### [Linearity of insertion](https://ricciflow.org/threetheorems/foundations/differential-forms/#interior-product-leibniz)

**Selected results formalized in Lean**

Mathlib · Eric Wieser and Zhangir Azerbayev

Insertion respects addition and scalar multiplication. The alternating map vanishes on repeated arguments.

[GitHub repository](https://github.com/leanprover-community/mathlib4/tree/a62ec20e90380ba17a25f5695b933b08b582db6b) · [Results in Lean](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Curry.lean#L51) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#mathlib-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/differential-forms/#lean-interior-product-leibniz)

- [`curryLeft_add`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Curry.lean#L51) in `Curry.lean`
- [`curryLeft_smul`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Curry.lean#L56) in `Curry.lean`
- [`map_eq_zero_of_eq`](https://github.com/leanprover-community/mathlib4/blob/a62ec20e90380ba17a25f5695b933b08b582db6b/Mathlib/LinearAlgebra/Alternating/Basic.lean#L175) in `Basic.lean`

## The scalar Poisson equation

<a name="lean-poisson-theorem"></a>

### [The scalar Poisson equation](https://ricciflow.org/threetheorems/foundations/connection-laplacian/#poisson-theorem)

**Complete Lean formalization**

Ayush Khaitan, with the IndexTheory and DifferentialGeometry contributors

The solution of mean zero is unique when the data have mean zero on each component. The Hodge Laplacian on functions is minus the divergence of the gradient, so use the negative of the prescribed function as input.

[GitHub repository](https://github.com/bennett-chow/GAT-Stacks-Lean/tree/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms) · [Theorem in Lean](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/IndexTheory/Hodge/ZeroFormPoisson.lean#L66) · [Verify locally](#verify-locally) · [Code credits](https://ricciflow.org/acknowledgments/#project-readings) · [Return to the reading](https://ricciflow.org/threetheorems/foundations/connection-laplacian/#lean-poisson-theorem)

- [`poisson_zeroForm_existsUnique_componentwise_zero_mean`](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/IndexTheory/Hodge/ZeroFormPoisson.lean#L66) in `ZeroFormPoisson.lean`

## Earlier work

We credit the authors named in the linked Mathlib modules and the contributors who ported and maintained them. Each link fixes the source revision.

See the [DifferentialGeometry contributors](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/CITATION.cff) and [source notices](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/NOTICE). The library builds on Mathlib. The source links identify the precise revision.

The [Forms project](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/README.md) describes Ayush Khaitan’s construction of the Hodge operators and the contributions of the IndexTheory, DifferentialGeometry and Mathlib communities.

We thank the Lean and Mathlib communities and the maintainers of these libraries. See [Acknowledgments and Contributors](https://ricciflow.org/acknowledgments/).

## Verify locally

Each link identifies a source revision. In a fresh checkout with Git and Elan, use the recorded toolchain and dependencies. Choose the module containing the declaration above. These are instructions for reproducing a build. This guide reports no new build or kernel check.

### mathlib4

```sh
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
git checkout --detach a62ec20e90380ba17a25f5695b933b08b582db6b
lake exe cache get
lake build +Mathlib.LinearAlgebra.Finsupp.VectorSpace
lake build +Mathlib.LinearAlgebra.Finsupp.LSum
lake build +Mathlib.LinearAlgebra.TensorProduct.Defs
lake build +Mathlib.LinearAlgebra.TensorProduct.Basic
lake build +Mathlib.LinearAlgebra.TensorProduct.Finiteness
lake build +Mathlib.LinearAlgebra.TensorProduct.Basis
lake build +Mathlib.LinearAlgebra.Dimension.Constructions
lake build +Mathlib.LinearAlgebra.TensorProduct.Map
lake build +Mathlib.LinearAlgebra.TensorProduct.Associator
lake build +Mathlib.LinearAlgebra.PiTensorProduct.Basic
lake build +Mathlib.LinearAlgebra.Alternating.Basic
lake build +Mathlib.LinearAlgebra.ExteriorPower.Basis
lake build +Mathlib.Analysis.Calculus.DifferentialForm.Basic
lake build +Mathlib.LinearAlgebra.Alternating.Curry
```

### differential-geometry

```sh
git clone https://github.com/qinz1yang/differential-geometry.git
cd differential-geometry
git checkout --detach 260d78bde1734eea2c25ed8b015c254d680f481f
lake exe cache get
lake build +DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
lake build +DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
lake build +DifferentialGeometry.Geometry.DifferentialForm.Defs
lake build +DifferentialGeometry.Geometry.DifferentialForm.Basic
lake build +DifferentialGeometry.Geometry.DifferentialForm.ZeroForm
lake build +DifferentialGeometry.Geometry.DifferentialForm.Leibniz
lake build +DifferentialGeometry.Geometry.DifferentialForm.Pullback
lake build +DifferentialGeometry.Geometry.DifferentialForm.Exact
```

### Forms

The [source edition](https://github.com/bennett-chow/GAT-Stacks-Lean/blob/846d224ca8169c2bec0afbc5000ed096e340b6f0/projects/Forms/README.md) includes the source hashes and dependency information.

```sh
git clone https://github.com/bennett-chow/GAT-Stacks-Lean.git
cd GAT-Stacks-Lean
git checkout --detach 846d224ca8169c2bec0afbc5000ed096e340b6f0
cd projects/Forms
lake build +IndexTheory.Hodge.ZeroFormPoisson
```
