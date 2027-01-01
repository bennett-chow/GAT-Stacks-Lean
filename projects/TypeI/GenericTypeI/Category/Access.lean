module

public import GenericTypeI.Statements.Section04
public import GenericTypeI.Category.SmoothDependence
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Section 4: simultaneous perturbations on a regular slice (`thm:access`)

This file audits and proves the finite-dimensional core of Theorem `thm:access`
(`paper/generic-type-i.tex`, lines 585--658), conditional on the analytic bridge
`LinearizedVariationBridge` (smooth dependence of the Ricci--DeTurck flow on finitely many
initial parameters and the Fischer--Marsden adjoint identity on the terminal slice).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Bundle Filter MeasureTheory Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor.Coordinates

universe u

namespace FiniteDimensionalIFT

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]

/-- A surjective real-linear endomorphism of a finite-dimensional real normed space is a
continuous linear equivalence.  This is the linear-algebra half of the inverse function theorem:
the derivative of the observation map is a linear map `ℝ^m → ℝ^m`, and surjectivity upgrades it
to the invertible derivative required by the theorem. -/
def continuousLinearEquivOfSurjective
    (T : E →ₗ[ℝ] E) (hT : Function.Surjective T) : E ≃L[ℝ] E :=
  let b : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hT, hT⟩
  b.toContinuousLinearEquivOfContinuous (LinearMap.continuous_of_finiteDimensional T)

@[simp]
lemma continuousLinearEquivOfSurjective_apply
    (T : E →ₗ[ℝ] E) (hT : Function.Surjective T) (x : E) :
    continuousLinearEquivOfSurjective T hT x = T x := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace F] in
/-- Near a point where `f` has an invertible derivative, the Fréchet derivative of `f` stays in
the open set of continuous linear equivalences.  This is the standard openness of the set of
invertible operators, together with continuity of `x ↦ fderiv f x`. -/
theorem eventually_fderiv_mem_equiv
    {f : E → F} {a : E} (hf : ContDiffAt ℝ ∞ f a)
    (f' : E ≃L[ℝ] F) (hderiv : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∀ᶠ x in 𝓝 a, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderiv ℝ f x := by
  have hcont : ContinuousAt (fderiv ℝ f) a := hf.continuousAt_fderiv (by simp)
  have hnhds : ∀ᶠ T in 𝓝 (f' : E →L[ℝ] F),
      T ∈ Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    ContinuousLinearEquiv.nhds f'
  have hnhds' : ∀ᶠ T in 𝓝 (fderiv ℝ f a),
      T ∈ Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) := by
    rw [hderiv.fderiv]
    exact hnhds
  have h' : ∀ᶠ x in 𝓝 a,
      fderiv ℝ f x ∈ Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) :=
    hcont.eventually hnhds'
  refine h'.mono ?_
  rintro x ⟨e, he⟩
  exact ⟨e, he⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace F] in
/-- If an open partial homeomorphism `e` is `C^∞` on an open set `V ⊆ e.source` and its
derivative is invertible at every point of `V`, then its inverse is `C^∞` on `e '' V`.  This is
the inverse-function-theorem statement used for the quantitative inverse. -/
theorem contDiffOn_symm_of_contDiffOn
    (e : OpenPartialHomeomorph E F) {V : Set E} (hV : IsOpen V) (hVsub : V ⊆ e.source)
    (he : ContDiffOn ℝ ∞ e V)
    (hderiv : ∀ x ∈ V, ∃ e' : E ≃L[ℝ] F, HasFDerivAt e (e' : E →L[ℝ] F) x) :
    ContDiffOn ℝ ∞ e.symm (e '' V) := by
  have hWV : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVsub
  rw [hWV.contDiffOn_iff]
  intro y hy
  obtain ⟨x, hxV, rfl⟩ := hy
  have hxsrc : x ∈ e.source := hVsub hxV
  obtain ⟨e', he'⟩ := hderiv x hxV
  have htarget : e x ∈ e.target := e.map_source hxsrc
  have hx' : e.symm (e x) = x := e.left_inv hxsrc
  have hsmooth : ContDiffAt ℝ ∞ (e : E → F) x := he.contDiffAt (hV.mem_nhds hxV)
  have he'' : HasFDerivAt (e : E → F) (e' : E →L[ℝ] F) (e.symm (e x)) := by
    simpa [hx'] using he'
  have hsmooth' : ContDiffAt ℝ ∞ (e : E → F) (e.symm (e x)) := by
    simpa [hx'] using hsmooth
  exact e.contDiffAt_symm htarget he'' hsmooth'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace F] in
/-- Quantitative inverse function theorem, local form.  A `C^∞` map with invertible derivative at
`a` has a `C^∞` right inverse `g` on an open neighbourhood `W` of `f a`.  The inverse takes
values in a prescribed open neighbourhood of `a`, and is a left inverse on the open set where it
is constructed. -/
theorem exists_contDiffOn_right_inverse
    {f : E → F} {U : Set E} {a : E} (hU : IsOpen U) (ha : a ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (f' : E ≃L[ℝ] F) (hderiv : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ (V : Set E) (W : Set F) (g : F → E),
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ f a ∈ W ∧ V ⊆ U ∧
      ContDiffOn ℝ ∞ g W ∧ g (f a) = a ∧
      (∀ x ∈ V, g (f x) = x) ∧ (∀ y ∈ W, f (g y) = y) ∧
      (∀ y ∈ W, g y ∈ V) := by
  have hfa : ContDiffAt ℝ ∞ f a := hf.contDiffAt (hU.mem_nhds ha)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e : OpenPartialHomeomorph E F := hfa.toOpenPartialHomeomorph f hderiv hn
  have hcoe : (e : E → F) = f := by
    dsimp [e]
  have hae : a ∈ e.source := hfa.mem_toOpenPartialHomeomorph_source hderiv hn
  have hfae : f a ∈ e.target := hfa.image_mem_toOpenPartialHomeomorph_target hderiv hn
  have hev : ∀ᶠ x in 𝓝 a, ∃ e' : E ≃L[ℝ] F, (e' : E →L[ℝ] F) = fderiv ℝ f x :=
    eventually_fderiv_mem_equiv hfa f' hderiv
  obtain ⟨A, hAsub, hAopen, haA⟩ := mem_nhds_iff.mp hev
  let V : Set E := e.source ∩ U ∩ A
  let W : Set F := e '' V
  have hVopen : IsOpen V := e.open_source.inter hU |>.inter hAopen
  have hVsrc : V ⊆ e.source := fun x hx => hx.1.1
  have hVU : V ⊆ U := fun x hx => hx.1.2
  have haV : a ∈ V := ⟨⟨hae, ha⟩, haA⟩
  have hWopen : IsOpen W := e.isOpen_image_of_subset_source hVopen hVsrc
  have hfaW : f a ∈ W := by
    refine ⟨a, haV, ?_⟩
    rw [hcoe]
  have heV : ContDiffOn ℝ ∞ (e : E → F) V := by
    refine (hf.mono hVU).congr (fun x _ => ?_)
    rw [hcoe]
  have hDeriv : ∀ x ∈ V, ∃ e' : E ≃L[ℝ] F, HasFDerivAt e (e' : E →L[ℝ] F) x := by
    intro x hx
    obtain ⟨e', he'⟩ := hAsub hx.2
    have hf' : HasFDerivAt f (fderiv ℝ f x) x :=
      (hf.contDiffAt (hU.mem_nhds (hVU hx))).differentiableAt (by simp) |>.hasFDerivAt
    have heq : (e : E → F) =ᶠ[𝓝 x] f := by
      filter_upwards [e.open_source.mem_nhds (hVsrc hx)] with y hy
      rw [hcoe]
    refine ⟨e', ?_⟩
    exact (hf'.congr_of_eventuallyEq heq).congr_fderiv he'.symm
  have hWsmooth : ContDiffOn ℝ ∞ e.symm W :=
    contDiffOn_symm_of_contDiffOn e hVopen hVsrc heV hDeriv
  refine ⟨V, W, e.symm, hVopen, hWopen, haV, hfaW, hVU, hWsmooth, ?_, ?_, ?_, ?_⟩
  · simpa [hcoe] using e.left_inv hae
  · intro x hx
    simpa [hcoe] using e.left_inv (hVsrc hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hytarget : e x ∈ e.target := e.map_source (hVsrc hx)
    simpa [hcoe] using e.right_inv hytarget
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : e.symm (e x) ∈ V := by
      rw [e.left_inv (hVsrc hx)]
      exact hx
    exact hx'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace F] in
/-- Quantitative inverse function theorem on a ball: for every prescribed open neighbourhood `V`
of `a`, a `C^∞` map with invertible derivative at `a` has a `C^∞` right inverse on a ball of
radius `δ > 0` around `f a`, whose values stay in `V`. -/
theorem exists_contDiffOn_right_inverse_ball
    {f : E → F} {U V : Set E} {a : E} (hU : IsOpen U) (ha : a ∈ U)
    (hV : IsOpen V) (haV : a ∈ V)
    (hf : ContDiffOn ℝ ∞ f U) (f' : E ≃L[ℝ] F) (hderiv : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g : F → E,
      ContDiffOn ℝ ∞ g (Metric.ball (f a) δ) ∧ g (f a) = a ∧
      (∀ y ∈ Metric.ball (f a) δ, f (g y) = y) ∧
      (∀ y ∈ Metric.ball (f a) δ, g y ∈ V) := by
  obtain ⟨_V₀, W, g, _hV₀, hW, _haV₀, hfaW, _hV₀U, hgsmooth, hgfa, _hleft, hright, _hmem⟩ :=
    exists_contDiffOn_right_inverse hU ha hf f' hderiv
  have hgcont : ContinuousAt g (f a) :=
    hgsmooth.continuousOn.continuousAt (hW.mem_nhds hfaW)
  have hgfaV : g (f a) ∈ V := by rw [hgfa]; exact haV
  have hpre : g ⁻¹' V ∈ 𝓝 (f a) := hgcont.preimage_mem_nhds (hV.mem_nhds hgfaV)
  obtain ⟨δ₁, hδ₁, hballW⟩ := Metric.isOpen_iff.mp hW (f a) hfaW
  obtain ⟨δ₂, hδ₂, hballV⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, g, ?_, hgfa, ?_, ?_⟩
  · exact hgsmooth.mono fun y hy => hballW (Metric.ball_subset_ball (min_le_left _ _) hy)
  · intro y hy
    exact hright y (hballW (Metric.ball_subset_ball (min_le_left _ _) hy))
  · intro y hy
    exact hballV (Metric.ball_subset_ball (min_le_right _ _) hy)

end FiniteDimensionalIFT

namespace Adjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The Fischer--Marsden adjoint identity on the terminal slice, in the exact form needed for
surjectivity of the measurement differential.  `T v i` is the `i`-th paired scalar-curvature
integral `∫ ψ_i DR_{g(t_*)}(U(t_*,0)v) dμ_*`.  The hypothesis says: whenever a linear
combination `∑ c_i T v i` vanishes for every initial symmetric two-tensor `v`, the corresponding
combination `∑ c_i ψ_i` satisfies the adjoint equation `B = 0` of
`paper/generic-type-i.tex`, line 648.  This packages the Fischer--Marsden integration by parts
together with the density of the linearized flow variation map `U(t_*,0)` (the backward
uniqueness argument on the regular slab). -/
def FischerMarsdenAdjoint
    (g : SmoothRiemannianMetric I M) {m : ℕ}
    (ψ : Fin m → C^∞⟮I, M; ℝ⟯)
    (T : SymmTensor02Field I M →ₗ[ℝ] (Fin m → ℝ)) : Prop :=
  ∀ c : Fin m → ℝ,
    (∀ v : SymmTensor02Field I M, (∑ i, c i * T v i) = 0) →
    IsAdjointSolution (I := I) g (fun x => ∑ i, c i * ψ i x)

/-- The linear functionals `v ↦ T v i` are linearly independent when the Fischer--Marsden
adjoint identity holds and the test functions `ψ_i` are linearly independent with a nonempty
open complement of their supports.  This is exactly the adjoint-injectivity argument in
`paper/generic-type-i.tex`, lines 648--653, using
`linearIndependent_adjoint_nonzero` from `SmoothDependence.lean`. -/
theorem linearIndependent_coordinate
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {m : ℕ} (ψ : Fin m → C^∞⟮I, M; ℝ⟯)
    (hψ : LinearIndependent ℝ (fun i => (ψ i : M → ℝ)))
    (hinterior : (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty)
    (T : SymmTensor02Field I M →ₗ[ℝ] (Fin m → ℝ))
    (hT : FischerMarsdenAdjoint (I := I) g ψ T) :
    LinearIndependent ℝ (fun i : Fin m => (LinearMap.proj i).comp T) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hcne
  have hc0 : c ≠ 0 := by
    intro h
    exact hcne (by subst h; simp)
  have hzero : ∀ v : SymmTensor02Field I M, (∑ i, c i * T v i) = 0 := by
    intro v
    have hv := congrArg (fun L : SymmTensor02Field I M →ₗ[ℝ] ℝ => L v) hc
    simpa [Finset.sum_apply, LinearMap.proj_apply, smul_eq_mul] using hv
  exact linearIndependent_adjoint_nonzero (I := I) g hn ψ hψ hinterior (hT c hzero) hc0

/-- The measurement differential is surjective.  The coordinate functionals are linearly
independent by the adjoint argument, hence the dual map is injective, hence the linear map
itself is surjective on the finite-dimensional target `ℝ^m`. -/
theorem surjective_of_fischerMarsdenAdjoint
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {m : ℕ} (ψ : Fin m → C^∞⟮I, M; ℝ⟯)
    (hψ : LinearIndependent ℝ (fun i => (ψ i : M → ℝ)))
    (hinterior : (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty)
    (T : SymmTensor02Field I M →ₗ[ℝ] (Fin m → ℝ))
    (hT : FischerMarsdenAdjoint (I := I) g ψ T) :
    Function.Surjective T := by
  let b : Module.Basis (Fin m) ℝ (Fin m → ℝ) := Pi.basisFun ℝ (Fin m)
  have hcoord : LinearIndependent ℝ (fun i : Fin m => (LinearMap.proj i).comp T) :=
    linearIndependent_coordinate (I := I) g hn ψ hψ hinterior T hT
  have hcoord_apply (i : Fin m) (x : Fin m → ℝ) : b.dualBasis i x = x i := by
    rw [b.dualBasis_apply, Pi.basisFun_repr]
  have hcoord' : LinearIndependent ℝ (fun i : Fin m => T.dualMap (b.dualBasis i)) := by
    convert hcoord using 2
    ext x
    simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    simp [b]
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin m => b.dualBasis i)) = ⊤ :=
    b.dualBasis.span_eq
  have hinj : Function.Injective T.dualMap :=
    LinearMap.injective_of_linearIndependent hspan hcoord'
  exact LinearMap.dualMap_injective_iff.mp hinj

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
/-- Fidelity audit of the support hypothesis: `(interior (⋃ i, tsupport (ψ i))ᶜ).Nonempty`
gives an open set on which every test function vanishes.  This is precisely the open zero set
used in the ODE uniqueness step of `paper/generic-type-i.tex`, line 650 ("both components vanish
on the open complement of the supports"), and it confirms that the statement's `tsupport`
(closed support) is the correct reading of the paper's `supp`. -/
theorem eq_zero_of_mem_interior_compl_tsupport
    {m : ℕ} (ψ : Fin m → C^∞⟮I, M; ℝ⟯) {x : M}
    (hx : x ∈ interior (⋃ i : Fin m, tsupport (ψ i))ᶜ) (i : Fin m) :
    ψ i x = 0 := by
  have hx' : x ∉ ⋃ i : Fin m, tsupport (ψ i) := interior_subset hx
  by_contra hne
  exact hx' (Set.mem_iUnion.mpr
    ⟨i, subset_tsupport (ψ i) (Function.mem_support.mpr hne)⟩)

end Adjoint

namespace Bridge

local instance : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _

/-- The observation map of Theorem `thm:access`: the `i`-th component is the integral of the test
function `ψ_i` against the scalar curvature of `G b` at the terminal time `t_*`, with the fixed
terminal density `dμ_* = dV_{g(t_*)}` (`paper/generic-type-i.tex`, lines 586--591). -/
def accessObservation
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [mM : MeasurableSpace M] [T2Space M] [SigmaCompactSpace M]
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t_star : ℝ)
    {m : ℕ} (ψ : Fin m → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯)
    (G : (Fin m → ℝ) → ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    (Fin m → ℝ) → (Fin m → ℝ) :=
  letI := mM
  fun b i =>
    ∫ x, ψ i x * metricScalarAt (G b t_star) x
      ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
        (maximalFlowMetric g0.toMetric t_star)

/-- The linear parameter map `b ↦ ∑_j b_j • v_j` from the coefficient space `ℝ^m` to smooth
symmetric two-tensors, used in the initial metrics `g(0) + ∑_j b_j v_j`
(`paper/generic-type-i.tex`, line 589). -/
def parameterLinearMap
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    {m : ℕ} (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    (Fin m → ℝ) →ₗ[ℝ] SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M where
  toFun b := ∑ j : Fin m, b j • v j
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c b := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

/-- The initial metric family `g(0) + ∑_j b_j v_j`, as a symmetric two-tensor field. -/
def initialTensor
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {m : ℕ} (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (b : Fin m → ℝ) : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
  g0.toSymmTensor02Field + ∑ j : Fin m, b j • v j

/-- The family `G_b` of Ricci--DeTurck solutions with background the unperturbed flow, initial
metric `g(0) + ∑_j b_j v_j`, defined on `[0,t_*]`, together with uniqueness on that slab.
This is the PDE existence/uniqueness part of the analytic bridge; it is *hypothesized*, not
axiomatized. -/
def IsAccessFamily
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t_star : ℝ)
    {m : ℕ} (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (U : Set (Fin m → ℝ))
    (hpos : ∀ b ∈ U, IsPosDefTensor02 (initialTensor g0 v b))
    (G : (Fin m → ℝ) → ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    Prop :=
  ∀ b (hb : b ∈ U),
    IsRicciDeTurckWithBackground
      (fun t => maximalFlowMetric g0.toMetric t)
      ((initialTensor g0 v b).toSmoothRiemannianMetric (hpos b hb)) t_star (G b) ∧
    ∀ G' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
      IsRicciDeTurckWithBackground
        (fun t => maximalFlowMetric g0.toMetric t)
        ((initialTensor g0 v b).toSmoothRiemannianMetric (hpos b hb)) t_star G' →
      ∀ t ∈ Icc (0 : ℝ) t_star, G' t = G b t

/-- Chartwise `C^∞` smooth dependence of the Ricci--DeTurck solution on the finite-dimensional
parameter `b`, jointly in `b` and the time `t ∈ [0,t_*]`.  For every chart Gram component
`(b,t) ↦ chartGramMatrix (G b t) x₀ x i j`, the scalar function is `C^∞` on `U × [0,t_*]`.

This is the precise smooth-dependence statement used for the family `g_s = G (b s)`.  It is a
separate field of the bridge rather than part of `IsAccessFamily`, whose role is only PDE
existence and uniqueness. -/
def SmoothAccessFamily
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    (t_star : ℝ)
    {m : ℕ} (G : (Fin m → ℝ) → ℝ →
      SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (U : Set (Fin m → ℝ)) : Prop :=
  ∀ (x₀ x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
    ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × ℝ =>
        chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (G p.1 p.2) x₀ x i j)
      (U ×ˢ Icc (0 : ℝ) t_star)

/-- Compose the joint smooth dependence of `G` with a `C^∞` parameter curve `b` into `U`: the
terminal metric family `s ↦ G (b s) t_*` is chartwise `C^∞`. -/
lemma SmoothAccessFamily.comp_curve
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    {t_star : ℝ} (ht : 0 ≤ t_star)
    {m : ℕ} {G : (Fin m → ℝ) → ℝ →
      SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {U : Set (Fin m → ℝ)} (hG : SmoothAccessFamily t_star G U)
    {B : Set (Fin m → ℝ)} {b : (Fin m → ℝ) → (Fin m → ℝ)}
    (hb : ContDiffOn ℝ ∞ b B) (hmaps : MapsTo b B U) :
    ∀ (x₀ x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContDiffOn ℝ ∞
        (fun s : (Fin m → ℝ) =>
          chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (G (b s) t_star) x₀ x i j)
        B := by
  intro x₀ x i j
  have hcurve : ContDiffOn ℝ ∞ (fun s : (Fin m → ℝ) => (b s, t_star)) B :=
    hb.prodMk contDiffOn_const
  have hmaps' : MapsTo (fun s : (Fin m → ℝ) => (b s, t_star)) B
      (U ×ˢ Icc (0 : ℝ) t_star) :=
    fun s hs => ⟨hmaps hs, ht, le_rfl⟩
  simpa [Function.comp_def] using
    (hG x₀ x i j).comp hcurve hmaps'

/-- Compose the joint smooth dependence of `G` with a `C^∞` parameter curve `b` into `U`: the
full family `g_s := G (b s)` is chartwise `C^∞` jointly in `(s,t)`. -/
lemma SmoothAccessFamily.comp_curve_joint
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    {t_star : ℝ}
    {m : ℕ} {G : (Fin m → ℝ) → ℝ →
      SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {U : Set (Fin m → ℝ)} (hG : SmoothAccessFamily t_star G U)
    {B : Set (Fin m → ℝ)} {b : (Fin m → ℝ) → (Fin m → ℝ)}
    (hb : ContDiffOn ℝ ∞ b B) (hmaps : MapsTo b B U) :
    ∀ (x₀ x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContDiffOn ℝ ∞
        (fun p : (Fin m → ℝ) × ℝ =>
          chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (G (b p.1) p.2) x₀ x i j)
        (B ×ˢ Icc (0 : ℝ) t_star) := by
  intro x₀ x i j
  have hb' : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ => b p.1)
      (B ×ˢ Icc (0 : ℝ) t_star) :=
    hb.comp contDiffOn_fst (fun p hp => hp.1)
  have hΦ : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℝ => (b p.1, p.2))
      (B ×ˢ Icc (0 : ℝ) t_star) :=
    hb'.prodMk contDiffOn_snd
  have hmaps' : MapsTo (fun p : (Fin m → ℝ) × ℝ => (b p.1, p.2))
      (B ×ˢ Icc (0 : ℝ) t_star) (U ×ˢ Icc (0 : ℝ) t_star) :=
    fun p hp => ⟨hmaps hp.1, hp.2⟩
  simpa [Function.comp_def] using
    (hG x₀ x i j).comp hΦ hmaps'

/-- The initial tensor `b ↦ g0 + ∑ b_j v_j` is continuous (indeed affine-linear) into the
`C^∞` topology of symmetric two-tensors.  Continuity follows from continuity of linear maps
from a finite-dimensional space into a topological vector space. -/
lemma continuous_initialTensor
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [T2Space M]
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {m : ℕ} (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    Continuous (fun b : Fin m → ℝ => initialTensor g0 v b) := by
  have hlin : Continuous (parameterLinearMap v) :=
    (LinearMap.toContinuousLinearMap (parameterLinearMap v)).continuous
  have h : Continuous (fun b : Fin m → ℝ =>
      g0.toSymmTensor02Field + parameterLinearMap v b) :=
    continuous_const.add hlin
  simpa [initialTensor, parameterLinearMap] using h

/-- Using the `start` field of `IsAccessFamily`, the initial metric `G (b s) 0` depends
continuously on `s` in `Met I M`: its `Met.toSymmTensor02Field` is the continuous initial tensor
`g0 + ∑ b_j v_j`.  This is the metric-space continuity needed for the prescribed `C^∞`
neighbourhood statement. -/
lemma continuousOn_initialMet
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M} {t_star : ℝ}
    {m : ℕ} {v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {U : Set (Fin m → ℝ)}
    {hpos : ∀ b ∈ U, IsPosDefTensor02 (initialTensor g0 v b)}
    {G : (Fin m → ℝ) → ℝ →
      SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (hfam : IsAccessFamily g0 t_star v U hpos G)
    {B : Set (Fin m → ℝ)} {b : (Fin m → ℝ) → (Fin m → ℝ)}
    (hb : ContinuousOn b B) (hmaps : ∀ s ∈ B, b s ∈ U) :
    ContinuousOn (fun s =>
      (⟨G (b s) 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) B := by
  rw [Met.isInducing_toSymmTensor02Field.continuousOn_iff]
  have hinit : ContinuousOn (fun s => initialTensor g0 v (b s)) B :=
    (continuous_initialTensor g0 v).comp_continuousOn hb
  refine hinit.congr ?_
  intro s hs
  have hstart := (hfam (b s) (hmaps s hs)).1.start
  simp [Met.toSymmTensor02Field, hstart]

/-- The initial metric `G b 0` is the metric associated to the initial tensor
`g0 + ∑ b_j v_j`; this is exactly the `start` field of `IsAccessFamily`. -/
lemma initialMet_eq_initialTensor_toMet
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M} {t_star : ℝ}
    {m : ℕ} {v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {U : Set (Fin m → ℝ)}
    {hpos : ∀ b ∈ U, IsPosDefTensor02 (initialTensor g0 v b)}
    {G : (Fin m → ℝ) → ℝ →
      SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (hfam : IsAccessFamily g0 t_star v U hpos G) {b : Fin m → ℝ} (hb : b ∈ U) :
    (⟨G b 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) =
      (initialTensor g0 v b).toMet (hpos b hb) := by
  apply Met.ext_inner
  intro x v' w
  have hstart := (hfam b hb).1.start
  rw [hstart]
  rw [← Met.toSymmTensor02Field_apply
    ((initialTensor g0 v b).toMet (hpos b hb)) x v' w]
  simp [SymmTensor02Field.toMet_toSymmTensor02Field]

/-- At the base parameter `0`, the initial metric `G 0 0` is the original metric `g0` in `Met`.
This follows from the `start` field of `IsAccessFamily` and `initialTensor g0 v 0 = g0`. -/
lemma initialMet_zero_eq_of_access
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M} {t_star : ℝ}
    {m : ℕ} {v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {U : Set (Fin m → ℝ)}
    {hpos : ∀ b ∈ U, IsPosDefTensor02 (initialTensor g0 v b)}
    {G : (Fin m → ℝ) → ℝ →
      SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (hfam : IsAccessFamily g0 t_star v U hpos G) (h0U : (0 : Fin m → ℝ) ∈ U) :
    (⟨G 0 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) = g0 := by
  apply Met.ext_inner
  intro x v' w
  have hstart := (hfam 0 h0U).1.start
  simp [hstart, initialTensor, SymmTensor02Field.toSmoothRiemannianMetric_inner,
    Met.toSymmTensor02Field_apply]

/-- The minimal analytic bridge for `thm:access`.  For every closed connected three-manifold,
reference metric and regular time, linearly independent tests with an open complement of their
supports, it supplies:
1. the linearized measurement functional `lin` and the Fischer--Marsden adjoint identity
   `FischerMarsdenAdjoint`;
2. for every finite-dimensional initial family `v`, a parameter neighbourhood `U` on which the
   Ricci--DeTurck solutions with background `g(t)` exist and are unique (`IsAccessFamily`), and
   on which they depend chartwise smoothly on `(b,t)` (`SmoothAccessFamily`);
3. the derivative of the observation map at `0` is `lin ∘ (b ↦ ∑ b_j v_j)`.

This is exactly the analytic input of `paper/generic-type-i.tex`, lines 602--658: smooth
dependence for the strictly parabolic Ricci--DeTurck equation, the Fischer--Marsden integration by
parts, and backward uniqueness on the regular slab.  It is a `Prop` hypothesis, so the main
theorem is conditional on it. -/
def LinearizedVariationBridge : Prop :=
  ∀ (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M],
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    letI : MeasurableSpace M := borel M
    ∀ (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t_star : ℝ),
      0 < t_star → ENNReal.ofReal t_star < maximalTime g0.toMetric →
      ∀ (m : ℕ) (ψ : Fin m → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯),
        LinearIndependent ℝ (fun i => (ψ i : M → ℝ)) →
        (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty →
        ∃ lin : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M →ₗ[ℝ] (Fin m → ℝ),
          Adjoint.FischerMarsdenAdjoint
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (maximalFlowMetric g0.toMetric t_star) ψ lin ∧
          ∀ v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M,
            ∃ (U : Set (Fin m → ℝ)) (hU : IsOpen U) (h0 : (0 : Fin m → ℝ) ∈ U)
              (hpos : ∀ b ∈ U, IsPosDefTensor02 (initialTensor g0 v b))
              (G : (Fin m → ℝ) → ℝ →
                SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
              IsAccessFamily g0 t_star v U hpos G ∧
              SmoothAccessFamily t_star G U ∧
              (let obs := accessObservation g0 t_star ψ G
               ContDiffOn ℝ ∞ obs U ∧
               HasFDerivAt obs
                 (LinearMap.toContinuousLinearMap
                   (lin.comp (parameterLinearMap v))) 0)

/-- If `lin` sends the chosen directions `v_j` to the standard basis, then the derivative of the
parameterized observation map is the identity.  This is the "choose `v_j` mapping to the `j`th
standard basis vector" step of `paper/generic-type-i.tex`, line 653. -/
lemma comp_parameterLinearMap_eq_id
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    {m : ℕ} (lin : SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M →ₗ[ℝ]
      (Fin m → ℝ))
    (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    (hv : ∀ i : Fin m, lin (v i) = Pi.single i (1 : ℝ)) :
    lin.comp (parameterLinearMap v) = LinearMap.id := by
  apply LinearMap.ext
  intro b
  apply funext
  intro i
  change lin (∑ j : Fin m, b j • v j) i = b i
  rw [map_sum]
  simp only [map_smul, hv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : i ≠ j := fun h => hji h.symm
    simp [hij]
  · intro hi
    simp at hi

/-- The body of Theorem `thm:access`, with the two local instances of the statement supplied as
explicit instance arguments.  This is the same statement as `ThmAccessStatement` after its
`letI` binders. -/
private theorem thmAccess_aux
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [I1 : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [_ms : MeasurableSpace M]
    (h : LinearizedVariationBridge.{u}) :
    ∀ (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t_star : ℝ),
      0 < t_star → ENNReal.ofReal t_star < maximalTime g0.toMetric →
      ∀ (m : ℕ) (ψ : Fin m → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯),
        LinearIndependent ℝ (fun i => (ψ i : M → ℝ)) →
        (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty →
        ∃ (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
          (U : Set (Fin m → ℝ)),
          IsOpen U ∧ (0 : Fin m → ℝ) ∈ U ∧
          ∃ (hpos : ∀ b ∈ U,
              IsPosDefTensor02 (g0.toSymmTensor02Field + ∑ j : Fin m, b j • v j))
            (G : (Fin m → ℝ) → ℝ →
              SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
            (∀ (b : Fin m → ℝ) (hb : b ∈ U),
              IsRicciDeTurckWithBackground
                (fun t => maximalFlowMetric g0.toMetric t)
                ((g0.toSymmTensor02Field + ∑ j : Fin m, b j • v j).toSmoothRiemannianMetric
                  (hpos b hb))
                t_star (G b) ∧
              ∀ G', IsRicciDeTurckWithBackground
                (fun t => maximalFlowMetric g0.toMetric t)
                ((g0.toSymmTensor02Field + ∑ j : Fin m, b j • v j).toSmoothRiemannianMetric
                  (hpos b hb))
                t_star G' →
                ∀ t ∈ Icc (0 : ℝ) t_star, G' t = G b t) ∧
            let obs : (Fin m → ℝ) → (Fin m → ℝ) := fun b i =>
              ∫ x, ψ i x * metricScalarAt (G b t_star) x
                ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
                  (maximalFlowMetric g0.toMetric t_star)
            ContDiffOn ℝ (∞ : ℕ∞ω) obs U ∧
              ∃ L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ),
                HasFDerivAt obs (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) 0 := by
  intro g0 t_star htstar hT m ψ hψ hinterior
  obtain ⟨lin, hAdj, hv⟩ := h M g0 t_star htstar hT m ψ hψ hinterior
  have hsurj : Function.Surjective lin :=
    Adjoint.surjective_of_fischerMarsdenAdjoint
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (maximalFlowMetric g0.toMetric t_star)
      (by norm_num : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
      ψ hψ hinterior lin hAdj
  choose v hvspec using fun i : Fin m => hsurj (Pi.single i (1 : ℝ))
  obtain ⟨U, hU, h0U, hpos, G, hfam, _hGsmooth, hobs⟩ := hv v
  refine ⟨v, U, hU, h0U, hpos, G, hfam, ?_⟩
  dsimp only
  constructor
  · exact hobs.1
  · let L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.refl ℝ _
    have hL : (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) =
        LinearMap.toContinuousLinearMap
          (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
      ext x
      rfl
    refine ⟨L, ?_⟩
    rw [hL]
    have hlin_id : lin.comp (parameterLinearMap v) = LinearMap.id :=
      comp_parameterLinearMap_eq_id lin v hvspec
    have hder := hobs.2
    rw [hlin_id] at hder
    exact hder

/-- Theorem `thm:access` (`paper/generic-type-i.tex`, lines 585--593), proved from the explicit
analytic bridge `LinearizedVariationBridge`.  The adjoint argument
`linearIndependent_adjoint_nonzero` makes the measurement differential surjective; choosing
directions mapping to the standard basis
makes the derivative the identity; the finite-dimensional inverse function theorem then gives the
local diffeomorphism. -/
theorem thmAccess_of_linearizedVariation
    (h : LinearizedVariationBridge.{u}) : ThmAccessStatement.{u} := by
  unfold ThmAccessStatement
  intro M _top _chart _man _compact _t2 _conn
  exact thmAccess_aux (M := M)
    (I1 := IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M)
      (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (_ms := borel M) h

/-- Quantitative form of `thm:access`: after applying the inverse function theorem to the
observation map, one obtains a positive radius `δ` and a `C^∞` parameter map `b` on
`Metric.ball (obs 0) δ` such that `obs (b s) = s`, `b s` lies in the open parameter
neighbourhood `U` and in the prescribed open parameter set `V`.  The metric family
`g_s := G (b s)` is chartwise `C^∞` jointly in `(s,t)`, by the bridge's `SmoothAccessFamily`
field; in particular its terminal slice `G (b s) t_*` is chartwise `C^∞` in `s`.

The conclusion is deliberately stated in the parameter space: `V` is an open subset of
`ℝ^m`, not a `C^∞` neighbourhood of `g0` in the space of metrics.  A metric-space version would
require identifying the topology on `Met` and proving continuity of the parameterization there;
see the report for the precise scope of this weaker open-parameter statement. -/
theorem exists_prescribed_measurements
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [I1 : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [_ms : MeasurableSpace M]
    (h : LinearizedVariationBridge.{u})
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t_star : ℝ)
    (htstar : 0 < t_star)
    (hT : ENNReal.ofReal t_star < maximalTime g0.toMetric)
    (m : ℕ) (ψ : Fin m → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯)
    (hψ : LinearIndependent ℝ (fun i => (ψ i : M → ℝ)))
    (hinterior : (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty)
    (V : Set (Fin m → ℝ)) (hV : IsOpen V) (h0V : (0 : Fin m → ℝ) ∈ V) :
    ∃ (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
      (U : Set (Fin m → ℝ)) (_hU : IsOpen U) (_h0 : (0 : Fin m → ℝ) ∈ U)
      (hpos : ∀ b ∈ U, IsPosDefTensor02 (initialTensor g0 v b))
      (G : (Fin m → ℝ) → ℝ →
        SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      IsAccessFamily g0 t_star v U hpos G ∧
      SmoothAccessFamily t_star G U ∧
      let obs := accessObservation g0 t_star ψ G
      ∃ δ : ℝ, 0 < δ ∧ ∃ b : (Fin m → ℝ) → (Fin m → ℝ),
        ContDiffOn ℝ ∞ b (Metric.ball (obs 0) δ) ∧
        b (obs 0) = 0 ∧
        (∀ s ∈ Metric.ball (obs 0) δ, obs (b s) = s) ∧
        (∀ s ∈ Metric.ball (obs 0) δ, b s ∈ V) ∧
        (∀ s ∈ Metric.ball (obs 0) δ, b s ∈ U) ∧
        (let g_s : (Fin m → ℝ) → ℝ →
            SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
            fun s => G (b s)
         ∀ (x₀ x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
           ContDiffOn ℝ ∞
             (fun p : (Fin m → ℝ) × ℝ =>
               chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                 (g_s p.1 p.2) x₀ x i j)
             (Metric.ball (obs 0) δ ×ˢ Icc (0 : ℝ) t_star)) := by
  obtain ⟨lin, hAdj, hv⟩ := h M g0 t_star htstar hT m ψ hψ hinterior
  have hsurj : Function.Surjective lin :=
    Adjoint.surjective_of_fischerMarsdenAdjoint
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (maximalFlowMetric g0.toMetric t_star)
      (by norm_num : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
      ψ hψ hinterior lin hAdj
  choose v hvspec using fun i : Fin m => hsurj (Pi.single i (1 : ℝ))
  obtain ⟨U, hU, h0U, hpos, G, hfam, hGsmooth, hobs⟩ := hv v
  have hlin_id : lin.comp (parameterLinearMap v) = LinearMap.id :=
    comp_parameterLinearMap_eq_id lin v hvspec
  have hder := hobs.2
  rw [hlin_id] at hder
  let L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.refl ℝ _
  have hL : (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) =
      LinearMap.toContinuousLinearMap
        (LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
    ext x
    rfl
  have hderL : HasFDerivAt (accessObservation g0 t_star ψ G) (L : _ →L[ℝ] _) 0 := by
    rw [hL]
    exact hder
  have hVU : IsOpen (V ∩ U) := hV.inter hU
  have h0VU : (0 : Fin m → ℝ) ∈ V ∩ U := ⟨h0V, h0U⟩
  obtain ⟨δ, hδ, b, hb, hb0, hobsb, hbVU⟩ :=
    FiniteDimensionalIFT.exists_contDiffOn_right_inverse_ball
      (f := accessObservation g0 t_star ψ G) (U := U) (V := V ∩ U) (a := 0)
      hU h0U hVU h0VU hobs.1 L hderL
  have hbU : ∀ s ∈ Metric.ball (accessObservation g0 t_star ψ G 0) δ, b s ∈ U :=
    fun s hs => (hbVU s hs).2
  have hbV : ∀ s ∈ Metric.ball (accessObservation g0 t_star ψ G 0) δ, b s ∈ V :=
    fun s hs => (hbVU s hs).1
  have hgsmooth :
      ∀ (x₀ x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
        ContDiffOn ℝ ∞
          (fun p : (Fin m → ℝ) × ℝ =>
            chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
              (G (b p.1) p.2) x₀ x i j)
          (Metric.ball (accessObservation g0 t_star ψ G 0) δ ×ˢ Icc (0 : ℝ) t_star) :=
    hGsmooth.comp_curve_joint hb hbU
  refine ⟨v, U, hU, h0U, hpos, G, hfam, hGsmooth, ?_⟩
  dsimp only
  refine ⟨δ, hδ, b, hb, hb0, hobsb, hbV, hbU, ?_⟩
  exact hgsmooth

/-- Metric-space form of the quantitative corollary.  For any prescribed open `C^∞`
neighbourhood `W` of `g0` in `Met I M` (the project's `C^∞` topology on metrics), the produced
parameter ball can be shrunk so that the **initial metric** `G (b s) 0` lies in `W` for every `s`
in the target ball.  The metric element is `⟨G (b s) 0⟩ : Met I M`; by `IsAccessFamily.start`
it is the same initial metric as `(initialTensor g0 v (b s)).toMet (hpos ...)`.

The term `g_s := G (b s)` denotes the full solution family; the neighbourhood statement is about
its **initial slice** `g_s s 0`, not about the terminal slice `g_s s t_*` (the terminal slice is
generally not near `g0`). -/
theorem exists_prescribed_measurements_metric_neighborhood
    (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    [I1 : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M]
    [_ms : MeasurableSpace M]
    (h : LinearizedVariationBridge.{u})
    (g0 : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) (t_star : ℝ)
    (htstar : 0 < t_star)
    (hT : ENNReal.ofReal t_star < maximalTime g0.toMetric)
    (m : ℕ) (ψ : Fin m → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), M; ℝ⟯)
    (hψ : LinearIndependent ℝ (fun i => (ψ i : M → ℝ)))
    (hinterior : (interior (⋃ i : Fin m, tsupport (ψ i))ᶜ).Nonempty)
    (W : Set (Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) (hW : IsOpen W) (hg0W : g0 ∈ W) :
    ∃ (v : Fin m → SymmTensor02Field 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
      (U : Set (Fin m → ℝ)) (_hU : IsOpen U) (_h0 : (0 : Fin m → ℝ) ∈ U)
      (hpos : ∀ b ∈ U, IsPosDefTensor02 (initialTensor g0 v b))
      (G : (Fin m → ℝ) → ℝ →
        SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M),
      IsAccessFamily g0 t_star v U hpos G ∧
      SmoothAccessFamily t_star G U ∧
      let obs := accessObservation g0 t_star ψ G
      ∃ δ : ℝ, 0 < δ ∧ ∃ b : (Fin m → ℝ) → (Fin m → ℝ),
        ContDiffOn ℝ ∞ b (Metric.ball (obs 0) δ) ∧
        b (obs 0) = 0 ∧
        (∀ s ∈ Metric.ball (obs 0) δ, obs (b s) = s) ∧
        (∀ s ∈ Metric.ball (obs 0) δ, b s ∈ U) ∧
        (∀ s ∈ Metric.ball (obs 0) δ,
          (⟨G (b s) 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ W) ∧
        (∀ s ∈ Metric.ball (obs 0) δ, ∀ hb : b s ∈ U,
          (initialTensor g0 v (b s)).toMet (hpos (b s) hb) ∈ W) ∧
        (let g_s : (Fin m → ℝ) → ℝ →
            SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M :=
            fun s => G (b s)
         ∀ (x₀ x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
           ContDiffOn ℝ ∞
             (fun p : (Fin m → ℝ) × ℝ =>
               chartGramMatrix (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
                 (g_s p.1 p.2) x₀ x i j)
             (Metric.ball (obs 0) δ ×ˢ Icc (0 : ℝ) t_star)) := by
  obtain ⟨v, U, hU, h0, hpos, G, hfam, hGsmooth, δ, hδ, b, hb, hb0, hobsb, _hbV,
    hbU, hgsmooth⟩ :=
    exists_prescribed_measurements (M := M) (I1 := I1) (_ms := _ms)
      h g0 t_star htstar hT m ψ hψ hinterior Set.univ isOpen_univ (Set.mem_univ _)
  have hFcont : ContinuousOn (fun s =>
      (⟨G (b s) 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M))
      (Metric.ball (accessObservation g0 t_star ψ G 0) δ) :=
    continuousOn_initialMet hfam hb.continuousOn hbU
  have hG0 : (⟨G 0 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) = g0 :=
    initialMet_zero_eq_of_access hfam h0
  have hpre : IsOpen
      (Metric.ball (accessObservation g0 t_star ψ G 0) δ ∩
        (fun s =>
          (⟨G (b s) 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) ⁻¹' W) :=
    hFcont.isOpen_inter_preimage Metric.isOpen_ball hW
  have hmem : accessObservation g0 t_star ψ G 0 ∈
      Metric.ball (accessObservation g0 t_star ψ G 0) δ ∩
        (fun s =>
          (⟨G (b s) 0⟩ : Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)) ⁻¹' W := by
    refine ⟨Metric.mem_ball_self hδ, ?_⟩
    change (⟨G (b (accessObservation g0 t_star ψ G 0)) 0⟩ :
      Met 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) ∈ W
    rw [hb0, hG0]
    exact hg0W
  obtain ⟨δ', hδ', hball'⟩ := Metric.isOpen_iff.mp hpre
    (accessObservation g0 t_star ψ G 0) hmem
  refine ⟨v, U, hU, h0, hpos, G, hfam, hGsmooth, ?_⟩
  dsimp only
  refine ⟨δ', hδ', b, hb.mono (fun s hs => (hball' hs).1), hb0, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact hobsb s ((hball' hs).1)
  · intro s hs
    exact hbU s ((hball' hs).1)
  · intro s hs
    exact (hball' hs).2
  · intro s hs hb
    rw [← initialMet_eq_initialTensor_toMet hfam hb]
    exact (hball' hs).2
  · intro x₀ x i j
    exact (hgsmooth x₀ x i j).mono (fun p hp => ⟨(hball' hp.1).1, hp.2⟩)

end Bridge

/-- The analytic bridge of `thm:access`, exposed at the top level of the project namespace. -/
def LinearizedVariationBridge : Prop := Bridge.LinearizedVariationBridge.{u}

/-- Top-level form of the conditional proof of Theorem `thm:access`. -/
theorem thmAccess_of_linearizedVariation
    (h : LinearizedVariationBridge.{u}) : ThmAccessStatement.{u} :=
  Bridge.thmAccess_of_linearizedVariation h

end GenericTypeI
