/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofGraph
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofTransport

/-! Whole-proof SOURCE; not yet compiled. The imaginary pairing is recovered from
canonical J on the first argument. Self-adjointness is proved for the actual graph,
not postulated for a new complex operator. -/
noncomputable section
open Set
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance realInner : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal ℂ Y

/-- The real part of the physical pairing is preserved by the normalized real isometry. -/
theorem normalized_inner_re (T : X ≃ₗᵢ[ℝ] Y) (x y : X) :
    (⟪T x, T y⟫_ℂ).re = ⟪x, y⟫_ℝ :=
  T.inner_map_map x y

/-- The imaginary part has the sign fixed by the conjugate-first convention. -/
theorem normalized_inner_im (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (x y : X) :
    (⟪T x, T y⟫_ℂ).im = ⟪J x, y⟫_ℝ := by
  have h := normalized_inner_re T (J x) y
  rw [hT, inner_smul_left] at h
  simpa only [map_mul, Complex.conj_I, Complex.neg_re, Complex.I_re,
    neg_zero, Complex.mul_re, Complex.neg_im, Complex.I_im, zero_mul,
    neg_mul, one_mul, zero_sub, neg_neg] using h

/-- Literal Hermitian pairing transported from the same geometric J action. -/
theorem normalized_inner (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (x y : X) :
    ⟪T x, T y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) + Complex.I * (⟪J x, y⟫_ℝ : ℂ) := by
  apply Complex.ext
  · simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul,
      sub_zero, add_zero] using normalized_inner_re T x y
  · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
      add_zero, zero_add] using normalized_inner_im T J hT x y

/-- A real self-adjoint map commuting with J refines to a complex self-adjoint map. -/
theorem complex_transport_selfAdjoint [CompleteSpace X] [CompleteSpace Y]
    (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X) (hT : ∀ x, T (J x) = Complex.I • T x)
    (R : X →L[ℝ] X) (hR : IsSelfAdjoint R)
    (hRJ : ∀ x, J (R x) = R (J x)) (Rc : Y →L[ℂ] Y)
    (hRc : ∀ x, Rc (T x) = T (R x)) : IsSelfAdjoint Rc := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  obtain ⟨a, rfl⟩ := T.surjective x
  obtain ⟨b, rfl⟩ := T.surjective y
  change ⟪Rc (T a), T b⟫_ℂ = ⟪T a, Rc (T b)⟫_ℂ
  have h1 : ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ := hR.isSymmetric a b
  have h2 : ⟪R (J a), b⟫_ℝ = ⟪J a, R b⟫_ℝ := hR.isSymmetric (J a) b
  rw [hRc, hRc, normalized_inner T J hT, normalized_inner T J hT, hRJ, h1, h2]

/-- Positivity is read off from the SAME real quadratic form. -/
theorem complex_transport_nonnegative (T : X ≃ₗᵢ[ℝ] Y)
    (R : X →L[ℝ] X) (hR : ∀ x, 0 ≤ ⟪R x, x⟫_ℝ)
    (Rc : Y →L[ℂ] Y) (hRc : ∀ x, Rc (T x) = T (R x)) :
    ∀ y, 0 ≤ (⟪Rc y, y⟫_ℂ).re := by
  intro y
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [hRc, normalized_inner_re]
  exact hR x

/-- Dense domain follows by the actual surjective isometry and exact graph identity. -/
theorem transportedOperator_dense (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph)
    (hA : Dense (A.domain : Set X)) :
    Dense ((transportedOperator T J hT A hAJ).domain : Set Y) := by
  apply T.surjective.denseRange.dense_of_mapsTo T.continuous hA
  intro x hx
  apply LinearPMap.mem_domain_of_mem_graph
  exact (transportedOperator_graph_iff T J hT A hAJ x (A ⟨x, hx⟩)).mpr
    (A.mem_graph ⟨x, hx⟩)

/-- The complex graph adjoint is exactly the real graph adjoint transported by T.
The extra imaginary equality comes from testing on (Ja,Jb), already in the graph. -/
theorem transported_graph_adjoint_iff (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph) (x y : X) :
    (T x, T y) ∈ (transportedOperator T J hT A hAJ).graph.adjoint ↔
      (x, y) ∈ A.graph.adjoint := by
  rw [Submodule.mem_adjoint_iff, Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    have hc := h (T a) (T b) ((transportedOperator_graph_iff T J hT A hAJ a b).mpr hab)
    have hr := congrArg Complex.re hc
    simpa only [Complex.sub_re, Complex.zero_re, normalized_inner_re] using hr
  · intro h a' b' hab'
    obtain ⟨a, rfl⟩ := T.surjective a'
    obtain ⟨b, rfl⟩ := T.surjective b'
    have hab := (transportedOperator_graph_iff T J hT A hAJ a b).mp hab'
    have hre := h a b hab
    have him := h (J a) (J b) (hAJ a b hab)
    apply Complex.ext
    · simpa only [Complex.sub_re, Complex.zero_re, normalized_inner_re] using hre
    · simpa only [Complex.sub_im, Complex.zero_im, normalized_inner_im T J hT] using him

/-- Self-adjointness is inherited for the actual complex partial operator and its full domain. -/
theorem transportedOperator_selfAdjoint [CompleteSpace X] [CompleteSpace Y]
    (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph)
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (transportedOperator T J hT A hAJ) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
    (transportedOperator_dense T J hT A hAJ hA.dense_domain)]
  have hAg : A.graph.adjoint = A.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hA]
  ext p
  obtain ⟨x, hx⟩ := T.surjective p.1
  obtain ⟨y, hy⟩ := T.surjective p.2
  have hp : p = (T x, T y) := Prod.ext hx.symm hy.symm
  rw [hp, transported_graph_adjoint_iff, hAg, transportedOperator_graph_iff]

/-- Nonnegative quadratic form, with no boundedness assumption on the partial operator. -/
theorem transportedOperator_nonnegative (T : X ≃ₗᵢ[ℝ] Y) (J : X →L[ℝ] X)
    (hT : ∀ x, T (J x) = Complex.I • T x) (A : X →ₗ.[ℝ] X)
    (hAJ : ∀ x y, (x, y) ∈ A.graph → (J x, J y) ∈ A.graph)
    (hA : ∀ x : A.domain, 0 ≤ ⟪A x, x.val⟫_ℝ) :
    ∀ y : (transportedOperator T J hT A hAJ).domain,
      0 ≤ (⟪transportedOperator T J hT A hAJ y, y.val⟫_ℂ).re := by
  intro y
  let Ac := transportedOperator T J hT A hAJ
  obtain ⟨x, hx⟩ := T.surjective y.val
  obtain ⟨z, hz⟩ := T.surjective (Ac y)
  have hgraph : (T x, T z) ∈ Ac.graph := by rw [hx, hz]; exact Ac.mem_graph y
  have hgraphA := (transportedOperator_graph_iff T J hT A hAJ x z).mp hgraph
  obtain ⟨a, ha, haz⟩ := (A.mem_graph_iff).mp hgraphA
  change a.val = x at ha
  change A a = z at haz
  rw [← hx, ← hz, normalized_inner_re, ← ha, ← haz]
  exact hA a
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
