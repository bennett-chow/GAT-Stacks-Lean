import IndexTheory.Donaldson.RealLattice
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Concrete real realization of a positive unimodular integral form

The real Gram matrix and its positive square root are built from the actual
integral form. Unimodularity supplies an integral change of coordinates and
forces determinant one; no covolume or duality hypothesis is added.
-/

namespace IndexTheory.Donaldson

open Matrix Module
open scoped BigOperators MatrixOrder
noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℤ V]

/-- Unimodularity identifies integer coordinates with the coordinates of the
dual lattice. Symmetry makes this map multiplication by the Gram matrix. -/
def integralGramEquiv (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hU : IsUnimodular B) : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) :=
  (b.equivFun.symm.trans (LinearEquiv.ofBijective B hU)).trans b.dualBasis.equivFun

theorem integralGramEquiv_apply (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (x : ι → ℤ) :
    integralGramEquiv b B hU x = (LinearMap.BilinForm.toMatrix b B) *ᵥ x := by
  ext i
  change b.dualBasis.equivFun (B (b.equivFun.symm x)) i = _
  rw [Basis.dualBasis_equivFun, hS.eq]
  rw [B.apply_eq_dotProduct_toMatrix_mulVec b]
  have hx : (b.repr (b.equivFun.symm x) : ι → ℤ) = x :=
    (b.equivFun_apply _).symm.trans (b.equivFun.apply_symm_apply x)
  rw [hx, Basis.repr_self]
  rw [Finsupp.single_eq_pi_single, single_one_dotProduct]

/-- The actual integral Gram matrix is a unit over the integers. -/
theorem integralGram_isUnit (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) :
    IsUnit (LinearMap.BilinForm.toMatrix b B) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro x
  obtain ⟨y, hy⟩ := (integralGramEquiv b B hU).surjective x
  exact ⟨y, (integralGramEquiv_apply b B hS hU y).symm.trans hy⟩

/-- Positive unimodular integral Gram matrices have determinant exactly one. -/
theorem integralGram_det_eq_one (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    (LinearMap.BilinForm.toMatrix b B).det = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (integralGram_isUnit b B hS hU)
  have hp : (0 : ℤ) < (LinearMap.BilinForm.toMatrix b B).det := by
    have := (integralForm_realMatrix_posDef b B hS hP).det_pos
    rw [← Int.cast_det] at this
    exact_mod_cast this
  rcases Int.isUnit_iff.mp hu with h | h
  · exact h
  · omega

/-- Positive square root of the actual real Gram matrix. -/
def integralGramSqrt (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V) : Matrix ι ι ℝ :=
  CFC.sqrt ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ))

theorem integralGramSqrt_transpose_mul_self
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    (integralGramSqrt b B)ᵀ * integralGramSqrt b B =
      (LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ) := by
  have hA := integralForm_realMatrix_posDef b B hS hP
  have hs : (integralGramSqrt b B)ᵀ = integralGramSqrt b B := by
    simpa only [integralGramSqrt, conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg ((LinearMap.BilinForm.toMatrix b B).map
        (Int.cast : ℤ → ℝ))).posSemidef.isHermitian.eq
  rw [hs, ← sq]
  exact CFC.sq_sqrt _ hA.posSemidef.nonneg

theorem integralGramSqrt_det_eq_one
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    (integralGramSqrt b B).det = 1 := by
  rw [integralGramSqrt, (integralForm_realMatrix_posDef b B hS hP).posSemidef.det_sqrt,
    ← Int.cast_det, integralGram_det_eq_one b B hS hU hP]
  simp

/-- The square-root matrix realizes the real Gram pairing as an ordinary dot
product, with the transpose in its precise Fourier change-of-variables position. -/
theorem integralGramSqrt_dotProduct
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (x y : ι → ℝ) :
    (integralGramSqrt b B *ᵥ x) ⬝ᵥ (integralGramSqrt b B *ᵥ y) =
      x ⬝ᵥ ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ) *ᵥ y) := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec,
    integralGramSqrt_transpose_mul_self b B hS hP]

/-- Concrete embedding of the integral lattice in standard Euclidean space. -/
def integralRealization (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (v : V) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (integralGramSqrt b B *ᵥ (fun i => (b.equivFun v i : ℝ)))

theorem integralRealization_inner
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (v w : V) :
    inner ℝ (integralRealization b B v) (integralRealization b B w) = (B v w : ℝ) := by
  rw [integralRealization, integralRealization, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial]
  rw [dotProduct_comm, integralGramSqrt_dotProduct b B hS hP,
    B.apply_eq_dotProduct_toMatrix_mulVec b]
  simp only [dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Basis.equivFun_apply]

theorem integralRealization_norm_sq
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (v : V) :
    ‖integralRealization b B v‖ ^ 2 = (B v v : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, integralRealization_inner b B hS hP]

/-- The realization is injective, including rank zero. -/
theorem integralRealization_injective
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) :
    Function.Injective (integralRealization b B) := by
  intro v w hvw
  have hn : (B (v - w) (v - w) : ℝ) = 0 := by
    rw [← integralRealization_norm_sq b B hS hP]
    have hz : integralRealization b B (v - w) = 0 := by
      have hh : integralRealization b B (v - w) =
          integralRealization b B v - integralRealization b B w := by
        simp only [integralRealization, map_sub, Pi.sub_apply, Int.cast_sub]
        change WithLp.toLp 2 (integralGramSqrt b B *ᵥ
          ((fun i => (b.equivFun v i : ℝ)) - (fun i => (b.equivFun w i : ℝ)))) = _
        rw [mulVec_sub, WithLp.toLp_sub]
      rw [hh, hvw, sub_self]
    simp [hz]
  by_contra h
  have hp := hP (v - w) (sub_ne_zero.mpr h)
  exact ne_of_gt (Int.cast_pos.mpr hp : (0 : ℝ) < B (v - w) (v - w)) hn

/-- The square-root change of variables is a real linear equivalence with
determinant one. -/
def integralRealEquiv (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  (integralGramSqrt b B).toLinearEquiv (Pi.basisFun ℝ ι)
    (by rw [integralGramSqrt_det_eq_one b B hS hU hP]; exact isUnit_one)

theorem integralRealEquiv_apply (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) (x : ι → ℝ) :
    integralRealEquiv b B hS hU hP x = integralGramSqrt b B *ᵥ x := rfl

/-- Exact self-duality in real Gram coordinates: integral pairing with every
integer vector forces every coordinate to be an integer. -/
theorem integralGram_pairing_integral_iff
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) (x : ι → ℝ) :
    (∀ y : ι → ℤ, ∃ z : ℤ,
      x ⬝ᵥ ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun i => (y i : ℝ))) = z) ↔ ∃ y : ι → ℤ, x = fun i => (y i : ℝ) := by
  let A := LinearMap.BilinForm.toMatrix b B
  let R := A.map (Int.cast : ℤ → ℝ)
  have hR : Rᵀ = R := by
    ext i j
    simpa [R, A] using congrArg (Int.cast : ℤ → ℝ) (hS.eq (b j) (b i))
  constructor
  · intro h
    have hcoord : ∀ i, ∃ z : ℤ, (R *ᵥ x) i = z := by
      intro i
      obtain ⟨z, hz⟩ := h (Pi.single i 1)
      refine ⟨z, ?_⟩
      have hc : (fun j => (((Pi.single i 1 : ι → ℤ) j) : ℝ)) =
          (Pi.single i 1 : ι → ℝ) := by
        ext j
        simp [Pi.single_apply]
      change x ⬝ᵥ (R *ᵥ _) = _ at hz
      rw [hc, ← hR, dotProduct_transpose_mulVec, single_one_dotProduct] at hz
      exact hz
    choose m hm using hcoord
    obtain ⟨y, hy⟩ := (integralGramEquiv b B hU).surjective m
    have hy' : A *ᵥ y = m := (integralGramEquiv_apply b B hS hU y).symm.trans hy
    refine ⟨y, (integralForm_realMatrix_posDef b B hS hP).mulVec_injective ?_⟩
    change R *ᵥ x = R *ᵥ (fun i => (y i : ℝ))
    ext i
    rw [hm i]
    have hh := congrArg (fun z : ι → ℤ => (z i : ℝ)) hy'
    simpa only [R, mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul] using hh.symm
  · rintro ⟨y, rfl⟩ z
    refine ⟨y ⬝ᵥ (A *ᵥ z), ?_⟩
    simp only [A, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul]

/-- A real basis whose integer span is the given lattice in square-root coordinates. -/
def integralRealBasis (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    Basis ι ℝ (ι → ℝ) :=
  (Pi.basisFun ℝ ι).map (integralRealEquiv b B hS hU hP)

/-- The actual integer span of the realized real basis. -/
def integralCoordinateLattice (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    Submodule ℤ (ι → ℝ) :=
  Submodule.span ℤ (Set.range (integralRealBasis b B hS hU hP))

instance integralCoordinateLattice_discrete
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    DiscreteTopology (integralCoordinateLattice b B hS hU hP) := by
  unfold integralCoordinateLattice
  infer_instance

instance integralCoordinateLattice_isZLattice
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    IsZLattice ℝ (integralCoordinateLattice b B hS hU hP) := by
  unfold integralCoordinateLattice
  infer_instance

/-- The volume factor in the coordinate change is exactly one. -/
theorem integralCoordinateLattice_covolume
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    ZLattice.covolume (integralCoordinateLattice b B hS hU hP) = 1 := by
  unfold integralCoordinateLattice
  rw [ZLattice.covolume_eq_det _ ((integralRealBasis b B hS hU hP).restrictScalars ℤ)]
  have hm : Matrix.of ((↑) ∘ (integralRealBasis b B hS hU hP).restrictScalars ℤ) =
      (integralGramSqrt b B)ᵀ := by
    ext i j
    change ((integralRealBasis b B hS hU hP).restrictScalars ℤ i : ι → ℝ) j = _
    rw [Basis.restrictScalars_apply]
    simp [integralRealBasis, integralRealEquiv_apply, Pi.basisFun_apply]
  rw [hm, det_transpose, integralGramSqrt_det_eq_one b B hS hU hP, abs_one]

/-- The same lattice as a submodule of standard Euclidean space, using the
measure-preserving coordinate equivalence supplied by mathlib. -/
def integralEuclideanLattice (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    Submodule ℤ (EuclideanSpace ℝ ι) :=
  ZLattice.comap ℝ (integralCoordinateLattice b B hS hU hP)
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toLinearMap

instance integralEuclideanLattice_discrete
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    DiscreteTopology (integralEuclideanLattice b B hS hU hP) := by
  unfold integralEuclideanLattice
  infer_instance

instance integralEuclideanLattice_isZLattice
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    IsZLattice ℝ (integralEuclideanLattice b B hS hU hP) := by
  unfold integralEuclideanLattice
  infer_instance

theorem integralEuclideanLattice_covolume
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    ZLattice.covolume (integralEuclideanLattice b B hS hU hP) = 1 := by
  rw [integralEuclideanLattice,
    ZLattice.covolume_comap _ MeasureTheory.volume MeasureTheory.volume
      (PiLp.volume_preserving_ofLp ι), integralCoordinateLattice_covolume b B hS hU hP]

theorem mem_integralCoordinateLattice_iff
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) (x : ι → ℝ) :
    x ∈ integralCoordinateLattice b B hS hU hP ↔
      ∃ y : ι → ℤ, x = integralGramSqrt b B *ᵥ (fun i => (y i : ℝ)) := by
  let e := integralRealEquiv b B hS hU hP
  have hc : (integralRealBasis b B hS hU hP).equivFun x = e.symm x := by
    simp [integralRealBasis, Basis.map_equivFun, e]
  rw [integralCoordinateLattice, Basis.mem_span_iff_repr_mem]
  constructor
  · intro h
    choose y hy using h
    refine ⟨y, e.symm.injective ?_⟩
    change e.symm x = e.symm (e (fun i => (y i : ℝ)))
    rw [e.symm_apply_apply]
    rw [← hc]
    ext i
    exact (hy i).symm
  · rintro ⟨y, hy⟩ i
    refine ⟨y i, ?_⟩
    have he : x = e (fun i => (y i : ℝ)) := hy
    have hh : (integralRealBasis b B hS hU hP).equivFun x = fun i => (y i : ℝ) := by
      rw [hc, he, e.symm_apply_apply]
    exact (congrFun hh i).symm

/-- Membership in the concrete Euclidean lattice is exactly being the image of
an original integral vector, with no finite-index enlargement. -/
theorem mem_integralEuclideanLattice_iff
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B)
    (x : EuclideanSpace ℝ ι) :
    x ∈ integralEuclideanLattice b B hS hU hP ↔
      ∃ v : V, integralRealization b B v = x := by
  change WithLp.ofLp x ∈ integralCoordinateLattice b B hS hU hP ↔ _
  rw [mem_integralCoordinateLattice_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨b.equivFun.symm y, ?_⟩
    apply WithLp.ofLp_injective 2
    change integralGramSqrt b B *ᵥ
      (fun i => (b.equivFun (b.equivFun.symm y) i : ℝ)) = WithLp.ofLp x
    rw [b.equivFun.apply_symm_apply]
    exact hy.symm
  · rintro ⟨v, rfl⟩
    exact ⟨b.equivFun v, rfl⟩

/-- Integer coordinates followed by the usual integer-to-real embedding. -/
def integralRealCoordinates (b : Basis ι ℤ V) : V →ₗ[ℤ] (ι → ℝ) where
  toFun v i := (b.equivFun v i : ℝ)
  map_add' v w := by ext i; simp
  map_smul' z v := by ext i; simp

/-- The realization as an actual integral linear map. -/
def integralRealizationLinear (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V) :
    V →ₗ[ℤ] EuclideanSpace ℝ ι :=
  ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.restrictScalars ℤ).comp
    (((integralGramSqrt b B).toLin'.restrictScalars ℤ).comp (integralRealCoordinates b))

theorem integralRealizationLinear_apply (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (v : V) : integralRealizationLinear b B v = integralRealization b B v := rfl

/-- The original integral module is equivalent to the entire realized lattice. -/
def integralLatticeEquiv (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    V ≃ₗ[ℤ] integralEuclideanLattice b B hS hU hP :=
  LinearEquiv.ofBijective
    ((integralRealizationLinear b B).codRestrict _ (fun v =>
      (mem_integralEuclideanLattice_iff b B hS hU hP _).mpr ⟨v, rfl⟩))
    ⟨fun v w h => integralRealization_injective b B hS hP (congrArg Subtype.val h),
      fun x => by
        obtain ⟨v, hv⟩ := (mem_integralEuclideanLattice_iff b B hS hU hP x).mp x.prop
        exact ⟨v, Subtype.ext hv⟩⟩

theorem integralLatticeEquiv_apply (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) (v : V) :
    (integralLatticeEquiv b B hS hU hP v : EuclideanSpace ℝ ι) =
      integralRealization b B v := rfl

/-- The realized Euclidean lattice is exactly its integral-pairing dual. -/
theorem integralEuclideanLattice_self_dual
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B)
    (x : EuclideanSpace ℝ ι) :
    (∀ y ∈ integralEuclideanLattice b B hS hU hP,
      ∃ z : ℤ, inner ℝ x y = z) ↔ x ∈ integralEuclideanLattice b B hS hU hP := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (integralRealEquiv b B hS hU hP).surjective (WithLp.ofLp x)
    have hx : x = WithLp.toLp 2 (integralGramSqrt b B *ᵥ t) := by
      apply WithLp.ofLp_injective 2
      exact ht.symm
    have hi : ∀ y : ι → ℤ, ∃ z : ℤ,
        t ⬝ᵥ ((LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ) *ᵥ
          (fun i => (y i : ℝ))) = z := by
      intro y
      obtain ⟨z, hz⟩ := h (integralRealization b B (b.equivFun.symm y))
        ((mem_integralEuclideanLattice_iff b B hS hU hP _).mpr ⟨_, rfl⟩)
      refine ⟨z, ?_⟩
      rw [hx, integralRealization, b.equivFun.apply_symm_apply,
        EuclideanSpace.inner_toLp_toLp] at hz
      simpa only [star_trivial, dotProduct_comm,
        integralGramSqrt_dotProduct b B hS hP] using hz
    obtain ⟨y, hy⟩ := (integralGram_pairing_integral_iff b B hS hU hP t).mp hi
    change WithLp.ofLp x ∈ integralCoordinateLattice b B hS hU hP
    rw [mem_integralCoordinateLattice_iff]
    exact ⟨y, by rw [hx, hy]⟩
  · intro hx y hy
    obtain ⟨v, rfl⟩ := (mem_integralEuclideanLattice_iff b B hS hU hP x).mp hx
    obtain ⟨w, rfl⟩ := (mem_integralEuclideanLattice_iff b B hS hU hP y).mp hy
    exact ⟨B v w, integralRealization_inner b B hS hP v w⟩

/-- Equality with mathlib's actual bilinear-form dual submodule. This is also
the underlying definition of the lattice dual in the Poisson summation port. -/
theorem integralEuclideanLattice_dualSubmodule
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hU : IsUnimodular B) (hP : PositiveDefinite B) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ ι))
        (integralEuclideanLattice b B hS hU hP) =
      integralEuclideanLattice b B hS hU hP := by
  ext x
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  simpa [Submodule.mem_one, eq_comm] using
    integralEuclideanLattice_self_dual b B hS hU hP x

/-- The half-characteristic shift has exactly the shadow exponent in the
original integral coordinates. -/
theorem integralRealization_shadow_norm_sq
    (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)
    (hS : B.IsSymm) (hP : PositiveDefinite B) (c v : V) :
    ‖(1 / 2 : ℝ) • integralRealization b B c + integralRealization b B v‖ ^ 2 =
      (B ((2 : ℤ) • v + c) ((2 : ℤ) • v + c) : ℝ) / 4 := by
  have he : (1 / 2 : ℝ) • integralRealization b B c + integralRealization b B v =
      (1 / 2 : ℝ) • integralRealization b B ((2 : ℤ) • v + c) := by
    change (1 / 2 : ℝ) • integralRealizationLinear b B c + integralRealizationLinear b B v =
      (1 / 2 : ℝ) • integralRealizationLinear b B ((2 : ℤ) • v + c)
    rw [map_add, map_zsmul]
    simp only [smul_add, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_ofNat]
    norm_num
    exact add_comm _ _
  rw [he, norm_smul, mul_pow, integralRealization_norm_sq b B hS hP]
  norm_num
  ring

end
end IndexTheory.Donaldson
