/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatOriginalStatement

/-! Whole-proof implementation SOURCE; no frontend has been allocated yet.
Normalize the actual physical maps on their existing real structures. In particular,
we do not replace the inherited real graph module by an unproved scalar restriction. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof

section RealNorm
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The physical factor-two identity is sufficient for exact real isometry. -/
theorem normalizedReal_norm (F : X →L[ℝ] Y)
    (hF : ∀ x, ‖F x‖ ^ 2 = 2 * ‖x‖ ^ 2) (x : X) :
    ‖((Real.sqrt 2)⁻¹ : ℝ) • F x‖ = ‖x‖ := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have heq : ((Real.sqrt 2)⁻¹ * ‖F x‖) ^ 2 = ‖x‖ ^ 2 := by
    rw [mul_pow, inv_pow, hsq, hF]
    ring
  have hn : 0 ≤ (Real.sqrt 2)⁻¹ * ‖F x‖ :=
    mul_nonneg (le_of_lt (inv_pos.mpr hs)) (norm_nonneg _)
  nlinarith [norm_nonneg x]

/-- Normalize on the inherited real modules, independent of later complex dictionaries. -/
def normalizedRealIsometry (F : X →L[ℝ] Y)
    (hF : ∀ x, ‖F x‖ ^ 2 = 2 * ‖x‖ ^ 2) : X →ₗᵢ[ℝ] Y where
  toLinearMap := ((Real.sqrt 2)⁻¹ : ℝ) • F.toLinearMap
  norm_map' := normalizedReal_norm F hF

/-- The nonzero rescaling preserves the actual onto property. -/
theorem normalizedReal_surjective (F : X →L[ℝ] Y)
    (hF : ∀ x, ‖F x‖ ^ 2 = 2 * ‖x‖ ^ 2) (hsur : Function.Surjective F) :
    Function.Surjective (normalizedRealIsometry F hF) := by
  intro y
  obtain ⟨x, hx⟩ := hsur ((Real.sqrt 2 : ℝ) • y)
  refine ⟨x, ?_⟩
  change (Real.sqrt 2)⁻¹ • F x = y
  rw [hx, smul_smul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), one_smul]

/-- The actual normalized equivalence, with no supplied inverse. -/
def normalizedRealEquiv (F : X →L[ℝ] Y)
    (hF : ∀ x, ‖F x‖ ^ 2 = 2 * ‖x‖ ^ 2) (hsur : Function.Surjective F) : X ≃ₗᵢ[ℝ] Y :=
  LinearIsometryEquiv.ofSurjective (normalizedRealIsometry F hF)
    (normalizedReal_surjective F hF hsur)

/-- The normalization is the literal scalar multiple for every vector. -/
theorem normalizedRealEquiv_apply (F : X →L[ℝ] Y)
    (hF : ∀ x, ‖F x‖ ^ 2 = 2 * ‖x‖ ^ 2) (hsur : Function.Surjective F) (x : X) :
    normalizedRealEquiv F hF hsur x = ((Real.sqrt 2)⁻¹ : ℝ) • F x := rfl
end RealNorm

section CompatibleComplex
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]

/-- Complex decomposition with explicitly supplied equality of the actual real actions. -/
theorem complex_decomposition_of_real_action
    (hR : ∀ (r : ℝ) (x : X), (r : ℂ) • x = r • x) (z : ℂ) (x : X) :
    z • x = z.re • x + z.im • (Complex.I • x) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, hR, hR]

/-- Refine real linearity using the produced graph's explicit real-action law. -/
def complexMapOfReal (U : X →L[ℝ] Y)
    (hX : ∀ (r : ℝ) (x : X), (r : ℂ) • x = r • x)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hI : ∀ x, U (Complex.I • x) = Complex.I • U x) : X →L[ℂ] Y where
  toFun := U
  map_add' := U.map_add
  map_smul' := by
    intro z x
    change U (z • x) = z • U x
    rw [complex_decomposition_of_real_action hX, U.map_add, U.map_smul,
      U.map_smul, hI, ← complex_decomposition_of_real_action hY]
  cont := U.continuous
end CompatibleComplex

section Geometry
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance realManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- The inherited real structure on the same carrier, scoped to this proof. -/
local instance realPhysicalSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)] : NormedSpace ℝ (QL2 g) :=
  NormedSpace.restrictScalars ℝ ℂ _

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
  (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ QL2 g) (F : PhysicalMap g)
  (hF : L2Laws g hg Q F)

/-- The actual physical normalization, isolated from the other domain laws. -/
def physicalNormalization : CovectorL2 g ≃ₗᵢ[ℝ] QL2 g :=
  normalizedRealEquiv F hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.1.2

/-- Literal formula for the physical normalization. -/
theorem physicalNormalization_apply (f : CovectorL2 g) :
    physicalNormalization g hg Q F hF f = ((Real.sqrt 2)⁻¹ : ℝ) • F f := rfl

/-- Canonical J is unchanged by this real normalization. -/
theorem physicalNormalization_J (f : CovectorL2 g) :
    physicalNormalization g hg Q F hF (CanonicalMinimalHodgeJOriginal.J0 g hg f) =
      Complex.I • physicalNormalization g hg Q F hF f := by
  rw [physicalNormalization_apply, physicalNormalization_apply]
  change _ • F (CanonicalCovectorJ.l2JEquiv g hg.1 f) = _
  rw [hF.2.2.2.2.2.2.2.1, smul_comm]

variable (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  [InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] QL2 g) (hG : GraphLaws g F B C H K P)

/-- Normalize the same actual graph realization on its inherited real module. -/
def domainNormalization : graphDomain B ≃ₗᵢ[ℝ] complexGraphDomain B :=
  normalizedRealEquiv K.toContinuousLinearMap hG.2.2.2.2.2.1 K.surjective

/-- Literal formula for the minimal graph normalization. -/
theorem domainNormalization_apply (u : graphDomain B) :
    domainNormalization g F B C H K P hG u = ((Real.sqrt 2)⁻¹ : ℝ) • K u := rfl

/-- The exact graph J becomes complex multiplication by i after normalization. -/
theorem domainNormalization_J (u : graphDomain B) :
    domainNormalization g F B C H K P hG (H u) =
      Complex.I • domainNormalization g F B C H K P hG u := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hreal := hG.2.2.2.1
  change s • K (H u) = Complex.I • (s • K u)
  calc
    s • K (H u) = s • (Complex.I • K u) :=
      congrArg (fun w => s • w) (hG.2.2.2.2.2.2.1 u)
    _ = (s : ℂ) • (Complex.I • K u) := (hreal s _).symm
    _ = Complex.I • ((s : ℂ) • K u) := smul_comm _ _ _
    _ = Complex.I • (s • K u) := congrArg (fun w => Complex.I • w) (hreal s _)

/-- The physical mass projection agrees with the SAME two normalized realizations. -/
theorem domainNormalization_mass (u : graphDomain B) :
    P (domainNormalization g F B C H K P hG u) =
      physicalNormalization g hg Q F hF (realize B u) := by
  have hreal := hG.2.2.2.1
  rw [domainNormalization_apply, ← hreal, P.map_smul, hG.2.2.2.2.2.2.2.2.2.2.2.1,
    physicalNormalization_apply]
  exact Complex.coe_smul _ _

/-- Numerical normalization of the original factor-two physical pairing. -/
theorem inverse_sqrt_two_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
    have hz : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  exact_mod_cast hs

/-- The scalar factor-two cancellation is checked independently of the large geometric terms. -/
theorem inverse_sqrt_two_pairing (z : ℂ) :
    star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2 * z)) = z := by
  rw [Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2) * z := by ring
    _ = z := by rw [inverse_sqrt_two_complex, one_mul]

omit [NormedAddCommGroup (QL2 g)] [InnerProductSpace ℂ (QL2 g)]
  [InnerProductSpace ℂ (complexGraphDomain B)] in
/-- Both existing names denote the literal same conjugate-first physical energy. -/
theorem realGraphEnergy_eq_complexEnergy (u v : graphDomain B) :
    PhysicalComplexCovectorOriginal.realGraphEnergy B H u v =
      CanonicalMinimalHodgeJOriginal.complexEnergy B H u v := rfl

/-- The inherited Hermitian energy has exactly unit normalization under V. -/
theorem domainNormalization_energy (u v : graphDomain B) :
    complexGraphEnergy B (domainNormalization g F B C H K P hG u)
      (domainNormalization g F B C H K P hG v) =
        CanonicalMinimalHodgeJOriginal.complexEnergy B H u v := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hreal := hG.2.2.2.1
  have hleft := hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hright := hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change complexGraphEnergy B (s • K u) (s • K v) = _
  calc
    _ = complexGraphEnergy B ((s : ℂ) • K u) ((s : ℂ) • K v) :=
      congrArg₂ (complexGraphEnergy B) (hreal s _).symm (hreal s _).symm
    _ = star (s : ℂ) * ((s : ℂ) * complexGraphEnergy B (K u) (K v)) :=
      (hleft (s : ℂ) (K u) ((s : ℂ) • K v)).trans
        (congrArg (fun z => star (s : ℂ) * z) (hright (s : ℂ) (K u) (K v)))
    _ = star (s : ℂ) * ((s : ℂ) * (2 * PhysicalComplexCovectorOriginal.realGraphEnergy B H u v)) :=
      congrArg (fun z => star (s : ℂ) * ((s : ℂ) * z)) (hG.2.2.2.2.2.2.2.1 u v)
    _ = PhysicalComplexCovectorOriginal.realGraphEnergy B H u v :=
      inverse_sqrt_two_pairing _
    _ = _ := realGraphEnergy_eq_complexEnergy g B H u v

end Geometry
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
