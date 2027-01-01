import IndexTheory.Analysis.SignaturePontryagin4
import IndexTheory.Topology.DeRhamTwoFormPairing
import IndexTheory.Integration.ClosedStokes
import IndexTheory.DeRham.SmoothCupProduct
import IndexTheory.DeRham.SmoothSingularHomology
import IndexTheory.DeRham.SimplexIntegral

/-! # From the de Rham signature to the signature of the singular cup-product pairing

Setting: a closed oriented Riemannian four-manifold `M` modelled on `𝓘(ℝ, Euclidean4)`.

* `cupPairing μ`: the cup-product pairing `(x, y) ↦ ⟨x ∪ y, μ⟩` on smooth singular `H²`, against a
  homology class `μ ∈ H₄` (Kronecker pairing).
* `sigPos_sub_sigNeg_eq_of_linearEquiv`: signatures agree under a linear isomorphism carrying one
  bilinear form to the other (Mathlib's isometry invariance of `sigPos`, `sigNeg`).
* Inputs, as named hypotheses: (HB) `Function.Bijective (deRhamHom 2)`; (HM)
  `DeRhamCupCompatible`: `deRhamHom [α] ∪ deRhamHom [β] = deRhamHom [α ∧ β]` for closed
  `2`-forms; (HF) `IsDeRhamFundamentalClass g o μ`: `⟨deRhamHom [η], μ⟩ = ∫ η` for closed
  `4`-forms.
* `cupPairing_signature_eq_deRhamTwoFormPairing`, and with the analytic signature formula:
  `cupPairing_signature_eq_integral_metricSignatureDensity4`,
  `cupPairing_signature_eq_third_integral_pontryaginForm`.
* `deRhamIntegral : H⁴_dR → ℝ` (closed Stokes) and `deRhamFundamentalClass`, a class satisfying
  (HF) when `deRhamHom 4` is bijective and `H⁴_dR` is finite-dimensional; hence
  `cupPairing_deRhamFundamentalClass_signature_eq_third_integral_pontryaginForm`.
-/

noncomputable section

open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Signatures of isometric bilinear forms -/

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A linear isomorphism carrying one bilinear form to another identifies their quadratic forms
up to isometry. -/
def isometryEquivOfBilin (Ψ : V ≃ₗ[ℝ] W) {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {B' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (h : ∀ a b, B' (Ψ a) (Ψ b) = B a b) :
    QuadraticMap.IsometryEquiv (LinearMap.BilinMap.toQuadraticMap B)
      (LinearMap.BilinMap.toQuadraticMap B') :=
  { Ψ with map_app' := fun m => h m m }

/-- **Signatures agree under an isometry**: if `Ψ : V ≃ W` carries `B` to `B'`, then
`sigPos - sigNeg` of the associated quadratic forms agree. -/
theorem sigPos_sub_sigNeg_eq_of_linearEquiv (Ψ : V ≃ₗ[ℝ] W) {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {B' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (h : ∀ a b, B' (Ψ a) (Ψ b) = B a b) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap B) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap B) : ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap B') : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap B') : ℝ) := by
  have he : QuadraticMap.Equivalent (LinearMap.BilinMap.toQuadraticMap B)
      (LinearMap.BilinMap.toQuadraticMap B') := ⟨isometryEquivOfBilin Ψ h⟩
  rw [he.sigPos_eq, he.sigNeg_eq]

end LinearAlgebra

/-! ### The cup-product pairing against a homology class -/

section CupPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluation of degree-`k` smooth singular cohomology on a homology class `μ`:
`c ↦ ⟨c, μ⟩` (Kronecker pairing). -/
def kroneckerEval {k : ℕ} (μ : smoothSingularHomology I M k) :
    smoothSingularCohomology I M k →ₗ[ℝ] ℝ :=
  LinearMap.applyₗ μ ∘ₗ kroneckerPairing I M k

theorem kroneckerEval_apply {k : ℕ} (μ : smoothSingularHomology I M k)
    (c : smoothSingularCohomology I M k) : kroneckerEval μ c = kroneckerPairing I M k c μ := rfl

/-- The **cup-product pairing** on `H²` against a homology class `μ ∈ H₄`:
`(x, y) ↦ ⟨x ∪ y, μ⟩`. -/
def cupPairing (μ : smoothSingularHomology I M 4) :
    smoothSingularCohomology I M 2 →ₗ[ℝ] smoothSingularCohomology I M 2 →ₗ[ℝ] ℝ :=
  (smoothCohomologyCupTwoTwo (I := I) (M := M)).compr₂ (kroneckerEval μ)

theorem cupPairing_apply (μ : smoothSingularHomology I M 4)
    (x y : smoothSingularCohomology I M 2) :
    cupPairing μ x y = kroneckerPairing I M 4 (smoothCohomologyCupTwoTwo x y) μ := rfl

end CupPairing

/-! ### Closed wedge products -/

section Wedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem wedge_zero_left' {k l : ℕ} (β : DifferentialForm I M l) :
    DifferentialForm.wedge (0 : DifferentialForm I M k) β = 0 := by
  have h := smul_wedge (0 : ℝ) (0 : DifferentialForm I M k) β
  rwa [zero_smul, zero_smul] at h

theorem wedge_zero_right' {k l : ℕ} (α : DifferentialForm I M k) :
    DifferentialForm.wedge α (0 : DifferentialForm I M l) = 0 := by
  have h := wedge_smul (0 : ℝ) α (0 : DifferentialForm I M l)
  rwa [zero_smul, zero_smul] at h

theorem reindex_zero' {k l : ℕ} (e : Fin k ≃ Fin l) :
    reindex e (0 : DifferentialForm I M k) = 0 :=
  ContMDiffSection.ext fun x => by
    rw [reindex_apply, DifferentialForm.zero_apply, DifferentialForm.zero_apply]
    ext v
    rfl

variable [BoundarylessManifold I M]

/-- The wedge product of two closed `2`-forms is a closed `4`-form. -/
theorem wedge_mem_ker_exteriorDerivative
    (α β : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker) :
    DifferentialForm.wedge (α : DifferentialForm I M 2) (β : DifferentialForm I M 2) ∈
      (exteriorDerivativeLinearMap (IM := I) (M := M) 4).ker := by
  rw [LinearMap.mem_ker]
  change exteriorDerivative
    (DifferentialForm.wedge (α : DifferentialForm I M 2) (β : DifferentialForm I M 2)) = 0
  have hα : exteriorDerivative (α : DifferentialForm I M 2) = 0 := α.property
  have hβ : exteriorDerivative (β : DifferentialForm I M 2) = 0 := β.property
  have h := exteriorDerivative_wedge (α : DifferentialForm I M 2) (β : DifferentialForm I M 2)
  rw [hα, hβ, wedge_zero_left', wedge_zero_right', reindex_zero', smul_zero, add_zero] at h
  have h2 := congrArg (reindex (finCongr (Nat.add_assoc 2 2 1)).symm) h
  rw [reindex_symm_reindex, reindex_zero'] at h2
  exact h2

/-- The closed `4`-form `α ∧ β` of two closed `2`-forms. -/
def closedWedge (α β : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) 4).ker :=
  ⟨DifferentialForm.wedge (α : DifferentialForm I M 2) (β : DifferentialForm I M 2),
    wedge_mem_ker_exteriorDerivative α β⟩

end Wedge

/-! ### The two remaining compatibility inputs -/

section Hypotheses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **(HM)** Multiplicativity of the de Rham homomorphism in degrees `2 + 2`, on closed
representatives: `deRhamHom [α] ∪ deRhamHom [β] = deRhamHom [α ∧ β]`. -/
def DeRhamCupCompatible (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] : Prop :=
  ∀ α β : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker,
    smoothCohomologyCupTwoTwo (deRhamHom 2 (closedFormToDeRham 2 α))
        (deRhamHom 2 (closedFormToDeRham 2 β)) =
      deRhamHom 4 (closedFormToDeRham 4 (closedWedge α β))

end Hypotheses

section FourManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

/-- **(HF)** `μ` is a fundamental class for the de Rham integral: pairing the de Rham image of a
closed `4`-form with `μ` is its integral. -/
def IsDeRhamFundamentalClass (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) : Prop :=
  ∀ η : (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4).ker,
    kroneckerPairing 𝓘(ℝ, Euclidean4) M 4 (deRhamHom 4 (closedFormToDeRham 4 η)) μ =
      integralTopForm g o (η : DifferentialForm 𝓘(ℝ, Euclidean4) M 4)

/-! ### Assembly -/

/-- **The singular cup-product signature is the de Rham signature**, given that `deRhamHom 2` is
bijective (HB), multiplicativity (HM), and that `μ` is a de Rham fundamental class (HF). -/
theorem cupPairing_signature_eq_deRhamTwoFormPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (HB : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 2))
    (HM : DeRhamCupCompatible 𝓘(ℝ, Euclidean4) M) (HF : IsDeRhamFundamentalClass g o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) := by
  refine (sigPos_sub_sigNeg_eq_of_linearEquiv (LinearEquiv.ofBijective _ HB)
    (B := deRhamTwoFormPairing g o) (B' := cupPairing μ) ?_).symm
  intro a b
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 a
  obtain ⟨β, rfl⟩ := closedFormToDeRham_surjective 2 b
  change cupPairing μ (deRhamHom 2 (closedFormToDeRham 2 α))
    (deRhamHom 2 (closedFormToDeRham 2 β)) = _
  rw [cupPairing_apply, HM α β, HF (closedWedge α β)]
  exact (deRhamTwoFormPairing_closed g o α β).symm

/-- The singular cup-product signature equals one third of the integrated first Pontryagin form
(conditional on (HB), (HM), (HF)). -/
theorem cupPairing_signature_eq_third_integral_pontryaginForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (HB : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 2))
    (HM : DeRhamCupCompatible 𝓘(ℝ, Euclidean4) M) (HF : IsDeRhamFundamentalClass g o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) :=
  (cupPairing_signature_eq_deRhamTwoFormPairing g o μ HB HM HF).trans
    (deRham_signature_eq_third_integral_pontryaginForm g o)

/-! ### The de Rham integral on `H⁴` and the de Rham fundamental class -/

/-- Integration of closed `4`-forms. -/
def closedIntegral (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4).ker →ₗ[ℝ] ℝ where
  toFun α := integralTopForm g o (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4)
  map_add' α β := integralTopForm_add_of_compactSpace g o
    (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4) β
  map_smul' c α := integralTopForm_smul g o c (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4)

/-- Exact `4`-forms integrate to zero (closed Stokes), so the integral descends. -/
theorem closedIntegral_eq_zero_of_closedFormToDeRham_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (α : (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4).ker)
    (hα : closedFormToDeRham 4 α = 0) : closedIntegral g o α = 0 := by
  obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff 3 α 0).mp (hα.trans (map_zero _).symm)
  have he : (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4) = exteriorDerivative γ := by
    rw [hγ]
    simp
  change integralTopForm g o (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4) = 0
  rw [he]
  exact integralTopForm_exteriorDerivative_eq_zero g o γ

/-- The integral `∫ : H⁴_dR(M) → ℝ`, well defined by closed Stokes. -/
def deRhamIntegral (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4 →ₗ[ℝ] ℝ :=
  (LinearMap.ker (closedFormToDeRham (I := 𝓘(ℝ, Euclidean4)) (M := M) 4)).liftQ
      (closedIntegral g o)
      (fun α hα => LinearMap.mem_ker.mpr
        (closedIntegral_eq_zero_of_closedFormToDeRham_eq_zero g o α (LinearMap.mem_ker.mp hα))) ∘ₗ
    ((closedFormToDeRham 4).quotKerEquivOfSurjective
      (closedFormToDeRham_surjective 4)).symm.toLinearMap

theorem deRhamIntegral_closedFormToDeRham (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (α : (exteriorDerivativeLinearMap (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4).ker) :
    deRhamIntegral g o (closedFormToDeRham 4 α) =
      integralTopForm g o (α : DifferentialForm 𝓘(ℝ, Euclidean4) M 4) := by
  rw [deRhamIntegral, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rfl

omit [CompactSpace M] [T2Space M] in
/-- If `H⁴_dR(M)` is finite-dimensional and `deRhamHom 4` is bijective, smooth singular
homology `H₄(M)` is finite-dimensional (universal coefficients). -/
theorem finiteDimensional_smoothSingularHomology_four
    (HB4 : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 4))
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)] :
    FiniteDimensional ℝ (smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4) := by
  have h1 : FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 4) :=
    LinearEquiv.finiteDimensional (LinearEquiv.ofBijective _ HB4)
  have h2 : FiniteDimensional ℝ (Module.Dual ℝ (smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)) :=
    LinearEquiv.finiteDimensional (kroneckerPairingEquiv 𝓘(ℝ, Euclidean4) M 4)
  exact (Module.finite_dual_iff ℝ).mp h2

/-- **The de Rham fundamental class** `μ ∈ H₄(M; ℝ)` (smooth singular homology), characterised
*analytically*: `⟨deRhamHom 4 c, μ⟩ = ∫ c` for every `c ∈ H⁴_dR(M)`
(`kroneckerPairing_deRhamFundamentalClass`). It is the class corresponding to the functional
`∫ ∘ (deRhamHom 4)⁻¹` under universal coefficients and reflexivity of the finite-dimensional
`H₄`. A topological characterisation (orientation class) is separate work. -/
def deRhamFundamentalClass (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (HB4 : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 4))
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)] :
    smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4 :=
  haveI := finiteDimensional_smoothSingularHomology_four HB4
  (Module.evalEquiv ℝ (smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)).symm
    ((deRhamIntegral g o ∘ₗ (LinearEquiv.ofBijective _ HB4).symm.toLinearMap) ∘ₗ
      (kroneckerPairingEquiv 𝓘(ℝ, Euclidean4) M 4).symm.toLinearMap)

theorem kroneckerPairing_deRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (HB4 : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 4))
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)]
    (c : deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4) :
    kroneckerPairing 𝓘(ℝ, Euclidean4) M 4 (deRhamHom 4 c) (deRhamFundamentalClass g o HB4) =
      deRhamIntegral g o c := by
  have := finiteDimensional_smoothSingularHomology_four HB4
  unfold deRhamFundamentalClass
  rw [Module.apply_evalEquiv_symm_apply]
  have h1 : (kroneckerPairingEquiv 𝓘(ℝ, Euclidean4) M 4).symm
      (kroneckerPairing 𝓘(ℝ, Euclidean4) M 4 (deRhamHom 4 c)) = deRhamHom 4 c :=
    (kroneckerPairingEquiv 𝓘(ℝ, Euclidean4) M 4).symm_apply_apply (deRhamHom 4 c)
  have h2 : (LinearEquiv.ofBijective _ HB4).symm (deRhamHom 4 c) = c :=
    (LinearEquiv.ofBijective _ HB4).symm_apply_apply c
  change deRhamIntegral g o ((LinearEquiv.ofBijective _ HB4).symm
    ((kroneckerPairingEquiv 𝓘(ℝ, Euclidean4) M 4).symm
      (kroneckerPairing 𝓘(ℝ, Euclidean4) M 4 (deRhamHom 4 c)))) = _
  rw [h1, h2]

theorem isDeRhamFundamentalClass_deRhamFundamentalClass
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (HB4 : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 4))
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)] :
    IsDeRhamFundamentalClass g o (deRhamFundamentalClass g o HB4) := fun η =>
  (kroneckerPairing_deRhamFundamentalClass g o HB4 _).trans
    (deRhamIntegral_closedFormToDeRham g o η)

/-- **Signature of the singular cup-product pairing on the de Rham fundamental class.** Given
`deRhamHom` bijective in degrees `2` and `4`, `H⁴_dR` finite-dimensional, and multiplicativity
(HM), the signature of `(x, y) ↦ ⟨x ∪ y, μ⟩` equals `(1/3) ∫ p₁`. -/
theorem cupPairing_deRhamFundamentalClass_signature_eq_third_integral_pontryaginForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (HB2 : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 2))
    (HB4 : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 4))
    [FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, Euclidean4)) (M := M) 4)]
    (HM : DeRhamCupCompatible 𝓘(ℝ, Euclidean4) M) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing (deRhamFundamentalClass g o HB4))) :
        ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap
          (cupPairing (deRhamFundamentalClass g o HB4))) : ℝ) =
      (1 / 3) * integralTopForm g o (pontryaginForm g o) :=
  cupPairing_signature_eq_third_integral_pontryaginForm g o _ HB2 HM
    (isDeRhamFundamentalClass_deRhamFundamentalClass g o HB4)

end FourManifold

section Density

open MeasureTheory DifferentialGeometry.Integral.Measure

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

private local instance sigMeasurableSpace : MeasurableSpace M := borel M
private local instance sigBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The singular cup-product signature equals the integral of the signature curvature density
(conditional on (HB), (HM), (HF)). -/
theorem cupPairing_signature_eq_integral_metricSignatureDensity4
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (HB : Function.Bijective (deRhamHom (I := 𝓘(ℝ, Euclidean4)) (M := M) 2))
    (HM : DeRhamCupCompatible 𝓘(ℝ, Euclidean4) M) (HF : IsDeRhamFundamentalClass g o μ) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (cupPairing μ)) : ℝ) =
      ∫ x, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g :=
  (cupPairing_signature_eq_deRhamTwoFormPairing g o μ HB HM HF).trans
    (deRham_signature_eq_integral_metricSignatureDensity4 g o)

end Density

end IndexTheory.DeRham
