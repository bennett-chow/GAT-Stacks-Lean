import IndexTheory.DeRham.SmoothSingularHomology
import IndexTheory.DeRham.DeRhamHomNatural
import IndexTheory.DeRham.DeRhamStarShaped
import IndexTheory.DeRham.TopDegreeDeRham
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

open Set Function TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff

namespace IndexTheory.DeRham

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

/-- A linear map sends chains supported on `s` into `T` once it sends the single simplices
of `s` into `T`. -/
theorem finsupp_map_mem_of_mem_supported {α : Type*} {N : Type*} [AddCommGroup N] [Module ℝ N]
    (φ : (α →₀ ℝ) →ₗ[ℝ] N) {T : Submodule ℝ N} {s : Set α}
    (h : ∀ σ ∈ s, φ (Finsupp.single σ 1) ∈ T) {c : α →₀ ℝ}
    (hc : c ∈ Finsupp.supported ℝ ℝ s) : φ c ∈ T := by
  rw [Finsupp.supported_eq_span_single] at hc
  have hle : Submodule.span ℝ ((fun σ => Finsupp.single σ (1 : ℝ)) '' s) ≤ T.comap φ :=
    Submodule.span_le.2 (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact h σ hσ)
  exact hle hc

section Relative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Chains carried by `A`: real combinations of smooth simplices with image in `A`. -/
def locChainsIn (A : Set M) (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  Finsupp.supported ℝ ℝ {σ | ∀ x, σ.1 x ∈ A}

theorem single_mem_locChainsIn {A : Set M} {k : ℕ} {σ : SmoothSimplex I M k}
    (h : ∀ x, σ.1 x ∈ A) (a : ℝ) : Finsupp.single σ a ∈ locChainsIn I A k :=
  Finsupp.single_mem_supported ℝ a h

theorem smoothBoundary_mem_locChainsIn {A : Set M} {k : ℕ} {c : SmoothChain I M (k + 1)}
    (hc : c ∈ locChainsIn I A (k + 1)) : smoothBoundary k c ∈ locChainsIn I A k := by
  refine finsupp_map_mem_of_mem_supported (smoothBoundary k) (fun σ hσ => ?_) hc
  rw [smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact single_mem_locChainsIn (fun x => by rw [SmoothSimplex.face_apply]; exact hσ _) 1

variable (I) in
/-- Relative cycles of `(M, A)`: chains whose boundary is carried by `A`. -/
def locRelCycles (A : Set M) : (k : ℕ) → Submodule ℝ (SmoothChain I M k)
  | 0 => ⊤
  | k + 1 => (locChainsIn I A k).comap (smoothBoundary k)

theorem mem_locRelCycles_succ {A : Set M} {k : ℕ} {c : SmoothChain I M (k + 1)} :
    c ∈ locRelCycles I A (k + 1) ↔ smoothBoundary k c ∈ locChainsIn I A k :=
  Iff.rfl

variable (I) in
/-- Relative boundaries of `(M, A)`: boundaries plus chains carried by `A`. -/
def locRelBoundaries (A : Set M) (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  LinearMap.range (smoothBoundary (I := I) (M := M) k) ⊔ locChainsIn I A k

theorem mem_locRelBoundaries_iff {A : Set M} {k : ℕ} {c : SmoothChain I M k} :
    c ∈ locRelBoundaries I A k ↔
      ∃ b : SmoothChain I M (k + 1), ∃ a ∈ locChainsIn I A k, c = smoothBoundary k b + a := by
  rw [locRelBoundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨y, ⟨b, rfl⟩, a, ha, rfl⟩
    exact ⟨b, a, ha, rfl⟩
  · rintro ⟨b, a, ha, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, a, ha, rfl⟩

theorem locChainsIn_le_locRelCycles (A : Set M) (k : ℕ) : locChainsIn I A k ≤ locRelCycles I A k := by
  intro c hc
  cases k with
  | zero => trivial
  | succ k => exact smoothBoundary_mem_locChainsIn hc

theorem locRelBoundaries_le_locRelCycles (A : Set M) (k : ℕ) :
    locRelBoundaries I A k ≤ locRelCycles I A k := by
  refine sup_le ?_ (locChainsIn_le_locRelCycles A k)
  rintro _ ⟨b, rfl⟩
  cases k with
  | zero => trivial
  | succ k =>
    rw [mem_locRelCycles_succ, smoothBoundary_smoothBoundary]
    exact Submodule.zero_mem _

variable (I) in
/-- Relative smooth singular homology `H_k(M, A) = Z_k(M, A) / B_k(M, A)`, realised as the image
of the relative cycles in `C_k(M) / B_k(M, A)` (relative boundaries are relative cycles,
`locRelBoundaries_le_locRelCycles`). -/
abbrev locRelHomology (A : Set M) (k : ℕ) : Submodule ℝ (SmoothChain I M k ⧸ locRelBoundaries I A k) :=
  (locRelCycles I A k).map (locRelBoundaries I A k).mkQ

variable (I) in
/-- The class of a relative cycle. -/
def locRelClass (A : Set M) (k : ℕ) : locRelCycles I A k →ₗ[ℝ] locRelHomology I A k :=
  ((locRelBoundaries I A k).mkQ.comp (locRelCycles I A k).subtype).codRestrict _
    (fun z => Submodule.mem_map_of_mem z.2)

theorem locRelClass_surjective (A : Set M) (k : ℕ) : Function.Surjective (locRelClass I A k) := by
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

theorem locRelClass_eq_zero_iff {A : Set M} {k : ℕ} (z : locRelCycles I A k) :
    locRelClass I A k z = 0 ↔ (z : SmoothChain I M k) ∈ locRelBoundaries I A k := by
  rw [← Submodule.Quotient.mk_eq_zero, Subtype.ext_iff]
  rfl

/-- A relative cocycle (a cocycle vanishing on simplices in `A`) pairs to zero with relative
boundaries. -/
theorem kroneckerChain_eq_zero_of_mem_locRelBoundaries {A : Set M} {k : ℕ}
    {f : SmoothCochain I M (k + 1)} (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) →
      f σ = 0) (hδ : smoothCoboundary (k + 1) f = 0) {c : SmoothChain I M (k + 1)}
    (hc : c ∈ locRelBoundaries I A (k + 1)) : kroneckerChain I M (k + 1) f c = 0 := by
  obtain ⟨b, a, ha, rfl⟩ := mem_locRelBoundaries_iff.1 hc
  rw [map_add, ← kroneckerChain_smoothCoboundary, hδ, map_zero, LinearMap.zero_apply, zero_add]
  refine (Submodule.mem_bot ℝ).1 (finsupp_map_mem_of_mem_supported (kroneckerChain I M (k + 1) f)
    (T := ⊥) (fun σ hσ => ?_) ha)
  rw [kroneckerChain_single, hfA σ hσ, mul_zero]
  exact Submodule.zero_mem _

/-- Detecting nonzero relative classes: if a relative cocycle pairs nonzero with a relative
cycle, its class is nonzero. -/
theorem locRelClass_ne_zero_of_kroneckerChain_ne_zero {A : Set M} {k : ℕ}
    {f : SmoothCochain I M (k + 1)} (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) →
      f σ = 0) (hδ : smoothCoboundary (k + 1) f = 0) (z : locRelCycles I A (k + 1))
    (hz : kroneckerChain I M (k + 1) f z ≠ 0) : locRelClass I A (k + 1) z ≠ 0 := by
  intro h
  exact hz (kroneckerChain_eq_zero_of_mem_locRelBoundaries hfA hδ ((locRelClass_eq_zero_iff z).1 h))

end Relative

/-! # Local smooth singular homology of `ℝ^n` at the origin

* a minimal relative smooth singular homology `locRelHomology I A k` for a subset `A ⊆ M`
  (relative cycles modulo boundaries and chains carried by `A`), with the class map `locRelClass`
  and the criterion `locRelClass_ne_zero_of_kroneckerChain_ne_zero` (a relative cocycle pairing
  nonzero with a relative cycle detects a nonzero class);
* the affine simplex `τ = tauSimplex n` of `ℝ^n` around the origin (`x ↦ (n+1)x - 𝟙`,
  positively oriented), a relative cycle of `(ℝ^n, A)` whenever `A` contains the points of norm
  at least `1/n`;
* (2c) for a smooth `φ` supported in the closed ball of radius `r < 1/n`, the integration cochain
  of `φ · det` is a relative cocycle of `(ℝ^n, ℝ^n ∖ B̄(0, r))` whose Kronecker pairing with `τ`
  is `∫ φ` (`kroneckerChain_bumpCochain_tau`);
* (2b) the class of `τ` in `H_n(ℝ^n, ℝ^n ∖ 0)` is nonzero (`locRelClass_tau_ne_zero_punctured`).
-/

/-! ### The standard top form -/

theorem detAux_eq (n : ℕ) (v : Fin n → Fin n → ℝ) :
    (Pi.basisFun ℝ (Fin n)).det v = Matrix.det (Matrix.of fun i j => v j i) := by
  rw [Module.Basis.det_apply]
  congr 1

theorem continuous_detAux (n : ℕ) :
    Continuous fun v : Fin n → Fin n → ℝ => (Pi.basisFun ℝ (Fin n)).det v := by
  simp only [detAux_eq]
  exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp (continuous_apply j))

/-- The determinant, as a continuous alternating `n`-form on `ℝ^n`. -/
def detForm (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      ⟨(Pi.basisFun ℝ (Fin n)).det.toMultilinearMap, continuous_detAux n⟩
    map_eq_zero_of_eq' := fun v _ _ h hij => (Pi.basisFun ℝ (Fin n)).det.map_eq_zero_of_eq v h hij }

theorem detForm_apply (n : ℕ) (v : Fin n → Fin n → ℝ) :
    detForm n v = (Pi.basisFun ℝ (Fin n)).det v :=
  rfl

theorem detForm_smul_stdBasis (n : ℕ) (c : ℝ) :
    detForm n (fun i => c • stdBasis n i) = c ^ n := by
  rw [detForm_apply, AlternatingMap.map_smul_univ]
  have h : (stdBasis n : Fin n → Fin n → ℝ) = ⇑(Pi.basisFun ℝ (Fin n)) := by
    funext i
    rw [Pi.basisFun_apply]
    rfl
  rw [h, Module.Basis.det_self, smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ### The simplex `τ` around the origin -/

/-- The affine map `x ↦ (n + 1) x - 𝟙`; on the standard simplex its image is the simplex with
barycentre `0` and vertices `-𝟙, -𝟙 + (n + 1) eᵢ`. -/
def tauMap (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  ((n : ℝ) + 1) • x - fun _ => 1

theorem contDiff_tauMap (n : ℕ) : ContDiff ℝ ∞ (tauMap n) :=
  (contDiff_id.const_smul _).sub contDiff_const

theorem hasFDerivAt_tauMap (n : ℕ) (x : Fin n → ℝ) :
    HasFDerivAt (tauMap n) (((n : ℝ) + 1) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x := by
  unfold tauMap
  exact ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)).sub_const (fun _ : Fin n => (1 : ℝ))

/-- The smooth singular `n`-simplex `τ` of `ℝ^n` around the origin. -/
def tauSimplex (n : ℕ) : SmoothSimplex 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n :=
  SmoothSimplex.ofContMDiff (tauMap n) (contDiff_tauMap n).contMDiff

/-! ### Top forms with a bump coefficient -/

/-- The top form `φ · det` on `ℝ^n`. -/
def bumpForm (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    DifferentialForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n :=
  formOfCoord 𝓘(ℝ, Fin n → ℝ) (fun y => φ y • detForm n) (fun x => by
    rw [formCoord_modelSpace]
    exact contMDiffAt_iff_contDiffAt.2 (hφ.smul contDiff_const).contDiffAt)

theorem bumpForm_apply (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (y : Fin n → ℝ) :
    bumpForm n φ hφ y = φ y • detForm n :=
  rfl

theorem pullbackModel_bumpForm_tauMap (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (x : Fin n → ℝ) :
    pullbackModel (bumpForm n φ hφ) (tauMap n) x (stdBasis n) =
      ((n : ℝ) + 1) ^ n * φ (tauMap n x) := by
  change ((bumpForm n φ hφ (tauMap n x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (tauMap n) x)) (stdBasis n) = _
  rw [mfderiv_eq_fderiv, (hasFDerivAt_tauMap n x).fderiv]
  change (φ (tauMap n x) • detForm n) (fun i => ((n : ℝ) + 1) • stdBasis n i) = _
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, detForm_smul_stdBasis, mul_comm]

/-- Change of variables: the integral of `φ · det` over `τ` is `∫ φ`, when `φ` is supported in
`τ(Δ^n)`. -/
theorem integralSimplex_bumpForm_tau (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ y, φ y ≠ 0 → (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1) :
    integralSimplex (bumpForm n φ hφ) (tauSimplex n) = ∫ y, φ y := by
  rw [tauSimplex, integralSimplex_ofContMDiff, integralStd]
  simp only [pullbackModel_bumpForm_tauMap]
  rw [integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra h
    obtain ⟨h1, h2⟩ := hsupp _ h
    apply hx
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨fun i => ?_, ?_⟩
    · have := h1 i
      simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      nlinarith
    · simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h2
      nlinarith)]
  have hc : ∫ x, φ (tauMap n x) = ∫ x : Fin n → ℝ,
      (fun z : Fin n → ℝ => φ (z - fun _ : Fin n => (1 : ℝ))) (((n : ℝ) + 1) • x) := rfl
  rw [hc, Measure.integral_comp_smul (μ := volume)
    (fun z : Fin n → ℝ => φ (z - fun _ : Fin n => (1 : ℝ))) ((n : ℝ) + 1),
    integral_sub_right_eq_self (μ := volume) φ, Module.finrank_fin_fun,
    smul_eq_mul, ← mul_assoc]
  have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ n := by positivity
  rw [abs_of_pos (inv_pos.2 hn), mul_inv_cancel₀ hn.ne', one_mul]

/-! ### Top-degree forms are closed -/

theorem differentialForm_eq_zero_of_degree {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (α : DifferentialForm 𝓘(ℝ, Fin n → ℝ) M (n + 1)) : α = 0 := by
  apply ContMDiffSection.ext
  intro x
  ext v
  have h : ¬ LinearIndependent ℝ (v : Fin (n + 1) → Fin n → ℝ) := fun hv => by
    have := hv.fintype_card_le_finrank
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) x) = n := Module.finrank_fin_fun ℝ
    rw [Fintype.card_fin, h2] at this
    omega
  exact (α x).toAlternatingMap.map_linearDependent v h

theorem exteriorDerivative_top {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, Fin n → ℝ) M] (α : DifferentialForm 𝓘(ℝ, Fin n → ℝ) M n) :
    exteriorDerivative α = 0 :=
  differentialForm_eq_zero_of_degree _

/-! ### The boundary of `τ` stays away from the origin -/

theorem tauMap_faceMap_far (m : ℕ) (i : Fin (m + 2)) (x : Fin m → ℝ) :
    ∃ j, 1 / ((m : ℝ) + 1) ≤ |tauMap (m + 1) (faceMap i x) j| := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · by_contra h
    push Not at h
    have hsum : ∑ j, tauMap (m + 1) (faceMap 0 x) j = 1 := by
      simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      rw [faceMap_zero, slantCoord, Fin.sum_insertNth, sub_add_cancel]
      push_cast
      ring
    have hlt : ∑ j, tauMap (m + 1) (faceMap 0 x) j < ∑ _j : Fin (m + 1), 1 / ((m : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => lt_of_le_of_lt (le_abs_self _) (h j))
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast at hlt
    rw [mul_one_div_cancel hm.ne'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨j, ?_⟩
    rw [faceMap_succ, zeroCoord]
    simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same,
      mul_zero, zero_sub, abs_neg, abs_one]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem tauMap_faceMap_norm (m : ℕ) (i : Fin (m + 2)) (x : Fin m → ℝ) :
    1 / ((m : ℝ) + 1) ≤ ‖tauMap (m + 1) (faceMap i x)‖ := by
  obtain ⟨j, hj⟩ := tauMap_faceMap_far m i x
  refine hj.trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ j

theorem tauSimplex_face_apply (m : ℕ) (i : Fin (m + 2)) (x : stdSimplexAff m) :
    ((tauSimplex (m + 1)).face i).1 x = tauMap (m + 1) (faceMap i x) :=
  rfl

/-- `τ` is a relative cycle for every `A` containing the points of norm at least `1/(m+1)`. -/
theorem tau_mem_locRelCycles (m : ℕ) {A : Set (Fin (m + 1) → ℝ)}
    (hA : ∀ y, 1 / ((m : ℝ) + 1) ≤ ‖y‖ → y ∈ A) :
    Finsupp.single (tauSimplex (m + 1)) (1 : ℝ) ∈
      locRelCycles 𝓘(ℝ, Fin (m + 1) → ℝ) A (m + 1) := by
  rw [mem_locRelCycles_succ, smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact single_mem_locChainsIn (fun x => hA _ (tauMap_faceMap_norm m i x)) 1

/-- The relative cycle `τ` of `(ℝ^n, A)`. -/
def tauRelCycle (m : ℕ) (A : Set (Fin (m + 1) → ℝ))
    (hA : ∀ y, 1 / ((m : ℝ) + 1) ≤ ‖y‖ → y ∈ A) :
    locRelCycles 𝓘(ℝ, Fin (m + 1) → ℝ) A (m + 1) :=
  ⟨Finsupp.single (tauSimplex (m + 1)) 1, tau_mem_locRelCycles m hA⟩

/-! ### The integration cocycle of a bump top form -/

/-- The cochain `σ ↦ ∫_σ φ · det`. -/
def bumpCochain (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    SmoothCochain 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n :=
  deRhamCochainMap n (bumpForm n φ hφ)

theorem smoothCoboundary_bumpCochain (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    smoothCoboundary n (bumpCochain n φ hφ) = 0 := by
  rw [bumpCochain, ← deRhamCochainMap_exteriorDerivative, exteriorDerivative_top, map_zero]

/-- The integration cochain vanishes on simplices avoiding the support of `φ`. -/
theorem bumpCochain_eq_zero (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) {r : ℝ}
    (hφ0 : ∀ y, φ y ≠ 0 → ‖y‖ ≤ r) (σ : SmoothSimplex 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n)
    (hσ : ∀ x, σ.1 x ∈ (Metric.closedBall (0 : Fin n → ℝ) r)ᶜ) :
    bumpCochain n φ hφ σ = 0 := by
  rw [bumpCochain, deRhamCochainMap_apply, integralSimplex]
  have h : integralStd (pullbackModel (bumpForm n φ hφ) σ.extension) =
      integralStd (fun _ => (0 : (Fin n → ℝ) [⋀^Fin n]→L[ℝ] ℝ)) :=
    integralStd_congr fun x hx => by
      have hx' : σ.extension x = σ.1 ⟨x, hx⟩ := σ.extension_apply ⟨x, hx⟩
      have hφz : φ (σ.extension x) = 0 := by
        by_contra hne
        have h1 := hφ0 _ hne
        rw [hx'] at h1
        exact hσ ⟨x, hx⟩ (Metric.mem_closedBall.2 (by rwa [dist_zero_right]))
      change (bumpForm n φ hφ (σ.extension x)).compContinuousLinearMap _ = 0
      rw [bumpForm_apply, hφz, zero_smul]
      ext v
      rfl
  rw [h, integralStd]
  simp

/-- Stage (2c): the Kronecker pairing of the relative integration cocycle of `φ · det` with the
relative cycle `τ` is `∫ φ` (`τ` is positively oriented). -/
theorem kroneckerChain_bumpCochain_tau (m : ℕ) (φ : (Fin (m + 1) → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : r ≤ 1 / ((m : ℝ) + 1)) (hφ0 : ∀ y, φ y ≠ 0 → ‖y‖ ≤ r) :
    kroneckerChain 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (m + 1) (bumpCochain (m + 1) φ hφ)
      (Finsupp.single (tauSimplex (m + 1)) 1) = ∫ y, φ y := by
  rw [kroneckerChain_single, one_mul, bumpCochain, deRhamCochainMap_apply,
    integralSimplex_bumpForm_tau]
  intro y hy
  have hy' := (hφ0 y hy).trans hr
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcoord : ∀ i, |y i| ≤ 1 / ((m : ℝ) + 1) := fun i =>
    ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm y i)).trans hy'
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hcoord i
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hm]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith [neg_abs_le (y i)]
  · calc ∑ i, y i ≤ ∑ _i : Fin (m + 1), 1 / ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hcoord i)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          exact mul_one_div_cancel hm.ne'

/-- Stage (2c), consequence: for a bump `φ` supported in the closed ball of radius
`r < 1/(m+1)` with `∫ φ ≠ 0`, the relative class of `τ` in `H_{m+1}(ℝ^{m+1}, ℝ^{m+1} ∖ B̄(0, r))`
is nonzero. -/
theorem locRelClass_tau_ne_zero_of_bump (m : ℕ) {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1))
    (φ : (Fin (m + 1) → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ y, φ y ≠ 0 → ‖y‖ ≤ r)
    (hint : ∫ y, φ y ≠ 0) :
    locRelClass 𝓘(ℝ, Fin (m + 1) → ℝ) (Metric.closedBall (0 : Fin (m + 1) → ℝ) r)ᶜ (m + 1)
      (tauRelCycle m _ fun y hy => fun hy' => absurd (lt_of_lt_of_le hr hy)
        (not_lt.2 (by rw [Metric.mem_closedBall, dist_zero_right] at hy'; exact hy'))) ≠ 0 := by
  refine locRelClass_ne_zero_of_kroneckerChain_ne_zero (f := bumpCochain (m + 1) φ hφ)
    (fun σ hσ => bumpCochain_eq_zero (m + 1) φ hφ hφ0 σ hσ)
    (smoothCoboundary_bumpCochain (m + 1) φ hφ) _ ?_
  rw [tauRelCycle, kroneckerChain_bumpCochain_tau m φ hφ hr.le hφ0]
  exact hint

/-! ### A radial push away from the origin -/

/-- The Euclidean square norm `∑ yᵢ²`. -/
def sqNorm {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i, y i ^ 2

theorem sq_le_sqNorm {n : ℕ} (y : Fin n → ℝ) (j : Fin n) : y j ^ 2 ≤ sqNorm y :=
  Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg (y i)) (Finset.mem_univ j)

theorem sqNorm_pos {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < sqNorm y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (abs_pos.2 hj) 2 |>.trans_eq (sq_abs _)) (sq_le_sqNorm y j)

theorem sqNorm_le {n : ℕ} (y : Fin n → ℝ) : sqNorm y ≤ n * ‖y‖ ^ 2 := by
  calc sqNorm y ≤ ∑ _i : Fin n, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
    _ = n * ‖y‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sqNorm_smul {n : ℕ} (c : ℝ) (y : Fin n → ℝ) : sqNorm (c • y) = c ^ 2 * sqNorm y := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

theorem contDiff_sqNorm {n : ℕ} : ContDiff ℝ ∞ (sqNorm : (Fin n → ℝ) → ℝ) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

/-- The threshold `1/(m+1)²` beyond which the push is the identity. -/
def pushS0 (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 1) ^ 2

theorem pushS0_pos (m : ℕ) : 0 < pushS0 m := by
  unfold pushS0
  positivity

/-- The radial scaling factor `1 + (s₀/2) θ(t) / t`, with `θ = 1` near `0` and `θ = 0` for
`t ≥ s₀`. -/
def pushFactor (m : ℕ) (t : ℝ) : ℝ :=
  1 + pushS0 m / 2 * Real.smoothTransition (2 - 2 * t / pushS0 m) / t

/-- The radial push `y ↦ c(|y|²) y`, smooth on `ℝ^{m+1} ∖ 0`, the identity outside a small ball,
and mapping `ℝ^{m+1} ∖ 0` outside a smaller ball. -/
def radialPush (m : ℕ) (y : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  pushFactor m (sqNorm y) • y

theorem radialPush_eq_self (m : ℕ) {y : Fin (m + 1) → ℝ} (hy : pushS0 m ≤ sqNorm y) :
    radialPush m y = y := by
  have h0 : Real.smoothTransition (2 - 2 * sqNorm y / pushS0 m) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hs := pushS0_pos m
    rw [sub_nonpos, le_div_iff₀ hs]
    linarith
  rw [radialPush, pushFactor, h0, mul_zero, zero_div, add_zero, one_smul]

theorem one_le_pushFactor (m : ℕ) {t : ℝ} (ht : 0 < t) : 1 ≤ pushFactor m t := by
  have hs := pushS0_pos m
  have hθ := Real.smoothTransition.nonneg (2 - 2 * t / pushS0 m)
  unfold pushFactor
  have : 0 ≤ pushS0 m / 2 * Real.smoothTransition (2 - 2 * t / pushS0 m) / t := by positivity
  linarith

theorem sqNorm_radialPush (m : ℕ) {y : Fin (m + 1) → ℝ} (hy : y ≠ 0) :
    pushS0 m / 2 ≤ sqNorm (radialPush m y) := by
  have ht := sqNorm_pos hy
  have hs := pushS0_pos m
  set t := sqNorm y with ht_def
  rw [radialPush, sqNorm_smul, ← ht_def]
  rcases le_or_gt (pushS0 m / 2) t with h | h
  · have hc := one_le_pushFactor m ht
    have hc2 : (1 : ℝ) ≤ pushFactor m t ^ 2 := one_le_pow₀ hc
    have h3 := le_mul_of_one_le_left ht.le hc2
    linarith
  · have h1 : Real.smoothTransition (2 - 2 * t / pushS0 m) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [le_sub_comm, div_le_iff₀ hs]
      linarith
    have hc : pushFactor m t = 1 + pushS0 m / 2 / t := by
      rw [pushFactor, h1, mul_one]
    rw [hc]
    have hq : pushS0 m / 2 / t ≥ 1 := by
      rw [ge_iff_le, le_div_iff₀ ht]
      linarith
    have key : pushS0 m / 2 / t * t = pushS0 m / 2 := div_mul_cancel₀ _ ht.ne'
    nlinarith

theorem contDiffOn_radialPush (m : ℕ) :
    ContDiffOn ℝ ∞ (radialPush m) {y : Fin (m + 1) → ℝ | y ≠ 0} := by
  have hsq : ContDiff ℝ ∞ (sqNorm : (Fin (m + 1) → ℝ) → ℝ) := contDiff_sqNorm
  have hθ : ContDiff ℝ ∞ fun y : Fin (m + 1) → ℝ =>
      pushS0 m / 2 * Real.smoothTransition (2 - 2 * sqNorm y / pushS0 m) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul hsq).div_const _)))
  have hf : ContDiffOn ℝ ∞ (fun y : Fin (m + 1) → ℝ => pushFactor m (sqNorm y))
      {y : Fin (m + 1) → ℝ | y ≠ 0} :=
    contDiffOn_const.add (hθ.contDiffOn.div hsq.contDiffOn fun y hy => (sqNorm_pos hy).ne')
  exact hf.smul contDiffOn_id

/-- The radius of the bump around the origin. -/
def bumpRadius (m : ℕ) : ℝ :=
  1 / (2 * ((m : ℝ) + 1) ^ 2)

theorem bumpRadius_pos (m : ℕ) : 0 < bumpRadius m := by
  unfold bumpRadius
  positivity

theorem bumpRadius_lt (m : ℕ) : bumpRadius m < 1 / ((m : ℝ) + 1) := by
  unfold bumpRadius
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem bumpRadius_lt_norm_radialPush (m : ℕ) {y : Fin (m + 1) → ℝ} (hy : y ≠ 0) :
    bumpRadius m < ‖radialPush m y‖ := by
  by_contra h
  push Not at h
  have h1 := sqNorm_le (radialPush m y)
  have h2 := sqNorm_radialPush m hy
  have hr := bumpRadius_pos m
  have h3 : ‖radialPush m y‖ ^ 2 ≤ bumpRadius m ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key : ((m + 1 : ℕ) : ℝ) * bumpRadius m ^ 2 < pushS0 m / 2 := by
    unfold bumpRadius pushS0
    push_cast
    rw [div_pow, mul_pow, one_pow]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [show ((m : ℝ) + 1) * (1 / (2 ^ 2 * (((m : ℝ) + 1) ^ 2) ^ 2)) =
      1 / (4 * ((m : ℝ) + 1) ^ 3) by field_simp; ring]
    rw [show 1 / ((m : ℝ) + 1) ^ 2 / 2 = 1 / (2 * ((m : ℝ) + 1) ^ 2) by field_simp]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : ((m + 1 : ℕ) : ℝ) * ‖radialPush m y‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * bumpRadius m ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-! ### The class of `τ` in `H_n(ℝ^n, ℝ^n ∖ 0)` is nonzero -/

section Puncture

variable (m : ℕ)

/-- The punctured space `ℝ^{m+1} ∖ 0`, as an open set. -/
def puncturedOpen : Opens (Fin (m + 1) → ℝ) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The radial push as a map from the punctured space into the open set `⊤`. -/
def radialPushMap : puncturedOpen m → (⊤ : Opens (Fin (m + 1) → ℝ)) :=
  fun p => ⟨radialPush m p, trivial⟩

theorem contMDiff_radialPushMap :
    ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (radialPushMap m) := by
  apply (ContMDiff.subtypeVal_comp_iff (⊤ : Opens (Fin (m + 1) → ℝ)) (radialPushMap m)).mp
  have h : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (radialPush m)
      (puncturedOpen m : Set (Fin (m + 1) → ℝ)) :=
    contMDiffOn_iff_contDiffOn.2 ((contDiffOn_radialPush m).mono fun _ hy => hy)
  exact h.comp_contMDiff contMDiff_subtype_val fun p => p.2

/-- A bump of radius `bumpRadius m` around the origin. -/
def puncBump : ContDiffBump (0 : Fin (m + 1) → ℝ) :=
  ⟨bumpRadius m / 2, bumpRadius m, by have := bumpRadius_pos m; linarith,
    by have := bumpRadius_pos m; linarith⟩

/-- The normalised bump `φ` (integral `1`). -/
def puncφ : (Fin (m + 1) → ℝ) → ℝ :=
  (puncBump m).normed volume

theorem contDiff_puncφ : ContDiff ℝ ∞ (puncφ m) :=
  (puncBump m).contDiff_normed

theorem puncφ_support (y : Fin (m + 1) → ℝ) (hy : puncφ m y ≠ 0) : ‖y‖ ≤ bumpRadius m := by
  have h : y ∈ Function.support (puncφ m) := hy
  rw [puncφ, (puncBump m).support_normed_eq, Metric.mem_ball, dist_zero_right] at h
  exact h.le

theorem integral_puncφ : ∫ y, puncφ m y = 1 :=
  (puncBump m).integral_normed

/-- The top form `φ · det` with the normalised bump. -/
def puncω : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (m + 1) :=
  bumpForm (m + 1) (puncφ m) (contDiff_puncφ m)

theorem puncω_eq_zero {y : Fin (m + 1) → ℝ} (hy : bumpRadius m < ‖y‖) : puncω m y = 0 := by
  have hφ : puncφ m y = 0 := by
    by_contra h
    exact absurd (puncφ_support m y h) (not_le.2 hy)
  rw [puncω, bumpForm_apply, hφ, zero_smul]
  rfl

theorem exists_puncPrimitive : ∃ β : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ)
    (⊤ : Opens (Fin (m + 1) → ℝ)) m,
    exteriorDerivative β = restrictOpens 𝓘(ℝ, Fin (m + 1) → ℝ) ⊤ (m + 1) (puncω m) :=
  exists_exteriorDerivative_eq_of_starConvex ⊤ (c := 0)
    (by simpa using starConvex_univ (0 : Fin (m + 1) → ℝ)) _ (exteriorDerivative_top _)

/-- A primitive `β` of `φ · det` on `ℝ^{m+1}`. -/
def puncβ : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) (⊤ : Opens (Fin (m + 1) → ℝ)) m :=
  (exists_puncPrimitive m).choose

theorem exteriorDerivative_puncβ :
    exteriorDerivative (puncβ m) = restrictOpens 𝓘(ℝ, Fin (m + 1) → ℝ) ⊤ (m + 1) (puncω m) :=
  (exists_puncPrimitive m).choose_spec

/-- The closed form `ζ = ρ^* β` on the punctured space. -/
def puncζ : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) (puncturedOpen m) m :=
  pullback (radialPushMap m) (contMDiff_radialPushMap m) (puncβ m)

theorem exteriorDerivative_puncζ : exteriorDerivative (puncζ m) = 0 := by
  rw [puncζ, ← exteriorDerivative_pullback, exteriorDerivative_puncβ]
  apply ContMDiffSection.ext
  intro p
  rw [pullback_apply, restrictOpens_apply]
  have h : puncω m ((radialPushMap m p : (⊤ : Opens (Fin (m + 1) → ℝ))) : Fin (m + 1) → ℝ) = 0 :=
    puncω_eq_zero m (bumpRadius_lt_norm_radialPush m p.2)
  rw [h]
  ext v
  rfl

open Classical in
/-- The cochain `σ ↦ ∫_σ ζ` on simplices in the punctured space, `0` elsewhere. -/
def puncCochain : SmoothCochain 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) m :=
  fun σ => if h : ∀ x, σ.1 x ∈ puncturedOpen m then
    integralSimplex (puncζ m) (σ.restrict (puncturedOpen m) h) else 0

theorem integralSimplex_zero_form {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (m + 1) → ℝ) M] [IsManifold 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ M]
    (σ : SmoothSimplex 𝓘(ℝ, Fin (m + 1) → ℝ) M k) :
    integralSimplex (0 : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) M k) σ = 0 := by
  have h : (0 : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) M k) =
      (0 : ℝ) • (0 : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) M k) := (zero_smul _ _).symm
  rw [h, integralSimplex_smul, zero_mul]

/-- `δ G` vanishes on simplices of the punctured space (`ζ` is closed). -/
theorem smoothCoboundary_puncCochain_eq_zero
    (σ : SmoothSimplex 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (m + 1))
    (hσ : ∀ x, σ.1 x ∈ puncturedOpen m) :
    smoothCoboundary m (puncCochain m) σ = 0 := by
  rw [smoothCoboundary_apply]
  have hface : ∀ i, puncCochain m (σ.face i) =
      integralSimplex (puncζ m) ((σ.restrict (puncturedOpen m) hσ).face i) := by
    intro i
    have h' : ∀ x, (σ.face i).1 x ∈ puncturedOpen m := fun x => hσ _
    rw [puncCochain, dite_eq_left h', ← SmoothSimplex.restrict_face]
  simp only [hface]
  rw [← integralSimplex_exteriorDerivative, exteriorDerivative_puncζ, integralSimplex_zero_form]

theorem tauFace_mem_punctured (i : Fin (m + 2)) (x : stdSimplexAff m) :
    ((tauSimplex (m + 1)).face i).1 x ∈ puncturedOpen m := by
  intro h0
  have h := tauMap_faceMap_norm m i x
  rw [tauSimplex_face_apply] at h0
  change tauMap (m + 1) (faceMap i x) = 0 at h0
  rw [h0, norm_zero] at h
  have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

theorem tau_mem_top (x : stdSimplexAff (m + 1)) :
    (tauSimplex (m + 1)).1 x ∈ (⊤ : Opens (Fin (m + 1) → ℝ)) :=
  trivial

theorem puncCochain_tauFace (i : Fin (m + 2)) :
    puncCochain m ((tauSimplex (m + 1)).face i) =
      integralSimplex (puncβ m) (((tauSimplex (m + 1)).restrict ⊤ (tau_mem_top m)).face i) := by
  rw [puncCochain, dite_eq_left (tauFace_mem_punctured m i), puncζ, integralSimplex_pullback,
    ← SmoothSimplex.restrict_face]
  congr 1
  apply SmoothSimplex.ext
  intro x
  apply Subtype.ext
  change radialPush m (((tauSimplex (m + 1)).face i).1 x) = ((tauSimplex (m + 1)).face i).1 x
  apply radialPush_eq_self
  obtain ⟨j, hj⟩ := tauMap_faceMap_far m i x
  refine le_trans ?_ (sq_le_sqNorm _ j)
  rw [tauSimplex_face_apply, ← sq_abs, pushS0, one_div, ← inv_pow]
  have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  rw [← one_div]
  exact pow_le_pow_left₀ hm.le hj 2

/-- Stage (2b): the class of the affine simplex `τ` around the origin in
`H_{m+1}(ℝ^{m+1}, ℝ^{m+1} ∖ 0)` is nonzero. -/
theorem locRelClass_tau_ne_zero_punctured :
    locRelClass 𝓘(ℝ, Fin (m + 1) → ℝ) ({0}ᶜ : Set (Fin (m + 1) → ℝ)) (m + 1)
      (tauRelCycle m _ fun y hy h0 => by
        rw [Set.mem_singleton_iff] at h0
        rw [h0, norm_zero] at hy
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith) ≠ 0 := by
  refine locRelClass_ne_zero_of_kroneckerChain_ne_zero (f := smoothCoboundary m (puncCochain m))
    (fun σ hσ => smoothCoboundary_puncCochain_eq_zero m σ hσ)
    (smoothCoboundary_smoothCoboundary m _) _ ?_
  rw [tauRelCycle, kroneckerChain_single, one_mul, smoothCoboundary_apply]
  simp only [puncCochain_tauFace]
  rw [← integralSimplex_exteriorDerivative, exteriorDerivative_puncβ,
    integralSimplex_restrictOpens]
  have h := kroneckerChain_bumpCochain_tau m (puncφ m) (contDiff_puncφ m)
    (bumpRadius_lt m).le (puncφ_support m)
  rw [kroneckerChain_single, one_mul, bumpCochain, deRhamCochainMap_apply, integral_puncφ] at h
  rw [puncω, h]
  exact one_ne_zero

end Puncture

/-! ### Localisation of Kronecker pairings -/

section Localisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem smoothCycles_le_locRelCycles (A : Set M) (k : ℕ) :
    smoothCycles I M k ≤ locRelCycles I A k := by
  intro c hc
  cases k with
  | zero => trivial
  | succ k =>
    rw [mem_locRelCycles_succ, mem_smoothCycles_succ.1 hc]
    exact Submodule.zero_mem _

/-- A relative cocycle of `(M, A)` takes the same value on two relative cycles with the same
class in `H_k(M, A)`. -/
theorem kroneckerChain_eq_of_locRelClass_eq {A : Set M} {k : ℕ}
    {f : SmoothCochain I M (k + 1)} (hfA : ∀ σ : SmoothSimplex I M (k + 1), (∀ x, σ.1 x ∈ A) →
      f σ = 0) (hδ : smoothCoboundary (k + 1) f = 0) {z c : locRelCycles I A (k + 1)}
    (h : locRelClass I A (k + 1) z = locRelClass I A (k + 1) c) :
    kroneckerChain I M (k + 1) f z = kroneckerChain I M (k + 1) f c := by
  have h1 : (Submodule.Quotient.mk (z : SmoothChain I M (k + 1)) :
      SmoothChain I M (k + 1) ⧸ locRelBoundaries I A (k + 1)) =
        Submodule.Quotient.mk (c : SmoothChain I M (k + 1)) := by
    have h2 := congrArg Subtype.val h
    exact h2
  have hmem := (Submodule.Quotient.eq _).1 h1
  have h0 := kroneckerChain_eq_zero_of_mem_locRelBoundaries hfA hδ hmem
  rw [map_sub] at h0
  exact sub_eq_zero.1 h0

end Localisation

/-! ### Integration of forms vanishing on a simplex -/

section Vanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem integralSimplex_eq_zero_of_forall {k : ℕ} (α : DifferentialForm I M k)
    (σ : SmoothSimplex I M k) (h : ∀ x, α (σ.1 x) = 0) : integralSimplex α σ = 0 := by
  rw [integralSimplex]
  have h' : integralStd (pullbackModel α σ.extension) =
      integralStd (fun _ => (0 : (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ)) :=
    integralStd_congr fun x hx => by
      have hx' : σ.extension x = σ.1 ⟨x, hx⟩ := σ.extension_apply ⟨x, hx⟩
      change (α (σ.extension x)).compContinuousLinearMap _ = 0
      rw [hx', h]
      ext v
      rfl
  rw [h', integralStd]
  simp

theorem eq_zero_of_not_mem_formTSupport {k : ℕ} {α : DifferentialForm I M k} {p : M}
    (hp : p ∉ formTSupport α) : α p = 0 := by
  by_contra h
  exact hp (subset_closure h)

end Vanishing

/-! ### Oriented ball parametrisations and smooth fundamental classes -/

section FundamentalClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A positively oriented smooth parametrisation, by an open set of `ℝ^{m+1}` containing the
closed unit ball and the simplex `τ(Δ^{m+1})`, of an open set of `M`: injective, open, smooth,
with derivative carrying the standard orientation of `ℝ^{m+1}` to the orientation `o`. These
are the test objects for the local behaviour of a fundamental class. -/
structure OrientedBallParam (m : ℕ) (o : ManifoldOrientation I M (m + 1)) where
  domain : Set (Fin (m + 1) → ℝ)
  isOpen_domain : IsOpen domain
  closedBall_subset : Metric.closedBall (0 : Fin (m + 1) → ℝ) 1 ⊆ domain
  tauMap_mem : ∀ x ∈ stdSimplexAff (m + 1), tauMap (m + 1) x ∈ domain
  toFun : (Fin (m + 1) → ℝ) → M
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) I ∞ toFun domain
  injOn : Set.InjOn toFun domain
  isOpen_image : ∀ U ⊆ domain, IsOpen U → IsOpen (toFun '' U)
  orientation_eq : ∀ y ∈ domain, ∃ e : (Fin (m + 1) → ℝ) ≃L[ℝ] TangentSpace I (toFun y),
    And (∀ v : Fin (m + 1) → ℝ, e v = mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I toFun y v)
      (Orientation.map (Fin (m + 1)) e.toLinearEquiv (Pi.basisFun ℝ (Fin (m + 1))).orientation =
        o.orientation (toFun y))

namespace OrientedBallParam

variable {m : ℕ} {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)

/-- The oriented test simplex `ψ ∘ τ`. -/
def simplex : SmoothSimplex I M (m + 1) :=
  SmoothSimplex.ofContMDiffOn (ψ.toFun ∘ tauMap (m + 1))
    (ψ.isOpen_domain.preimage (contDiff_tauMap (m + 1)).continuous)
    (fun x hx => ψ.tauMap_mem x hx)
    (ψ.contMDiffOn.comp (contDiff_tauMap (m + 1)).contMDiff.contMDiffOn (fun _ hx => hx))

theorem simplex_apply (x : stdSimplexAff (m + 1)) :
    ψ.simplex.1 x = ψ.toFun (tauMap (m + 1) x) :=
  rfl

/-- The image `ψ(B̄(0, r))` of a closed ball. -/
def ballImage (r : ℝ) : Set M :=
  ψ.toFun '' Metric.closedBall 0 r

theorem simplex_face_not_mem {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) (i : Fin (m + 2))
    (x : stdSimplexAff m) : (ψ.simplex.face i).1 x ∈ (ψ.ballImage r)ᶜ := by
  rintro ⟨y, hy, hyx⟩
  have hr1 : r ≤ 1 := by
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  have h1 : tauMap (m + 1) (faceMap i x) ∈ ψ.domain :=
    ψ.tauMap_mem _ (faceMap_mem_stdSimplexAff i x.2)
  have h2 : y ∈ ψ.domain := ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr1 hy)
  have heq : y = tauMap (m + 1) (faceMap i x) := ψ.injOn h2 h1 hyx
  have hn := tauMap_faceMap_norm m i x
  rw [← heq] at hn
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  linarith

theorem simplex_mem_locRelCycles {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) :
    Finsupp.single ψ.simplex (1 : ℝ) ∈ locRelCycles I (ψ.ballImage r)ᶜ (m + 1) := by
  rw [mem_locRelCycles_succ, smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact single_mem_locChainsIn (fun x => ψ.simplex_face_not_mem hr i x) 1

end OrientedBallParam

/-- **Smooth fundamental class (topological characterisation).** `μ ∈ H_{m+1}(M)` is a
fundamental class for the orientation `o` when it is represented by a cycle `z` whose image in
`H_{m+1}(M, M ∖ ψ(B̄(0, r)))` is the class of the oriented test simplex `ψ ∘ τ`, for every
positively oriented ball parametrisation `ψ` and every small radius `0 < r < 1/(m+1)`. -/
def IsSmoothFundamentalClass {m : ℕ} (o : ManifoldOrientation I M (m + 1))
    (μ : smoothSingularHomology I M (m + 1)) : Prop :=
  ∃ z : smoothCycles I M (m + 1), And (smoothCycleClass (m + 1) z = μ)
    (∀ (ψ : OrientedBallParam m o) (r : ℝ) (_ : 0 < r) (hr : r < 1 / ((m : ℝ) + 1)),
      locRelClass I (ψ.ballImage r)ᶜ (m + 1) ⟨z, smoothCycles_le_locRelCycles _ _ z.2⟩ =
        locRelClass I (ψ.ballImage r)ᶜ (m + 1) ⟨Finsupp.single ψ.simplex 1,
          ψ.simplex_mem_locRelCycles hr⟩)

/-- Two linear functionals on a space on which the second is injective agree once they agree on
one vector with nonzero value. -/
theorem linearMap_eq_of_injective_of_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L₁ L₂ : V →ₗ[ℝ] ℝ) (hinj : Function.Injective L₂) (x₀ : V) (h₀ : L₂ x₀ ≠ 0)
    (h : L₁ x₀ = L₂ x₀) : L₁ = L₂ := by
  ext x
  have hx : x = (L₂ x / L₂ x₀) • x₀ :=
    hinj (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h₀])
  rw [hx, map_smul, map_smul, h]

end FundamentalClass

/-! ### Integration compatibility (HF) -/

section Compatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Integration compatibility of a smooth fundamental class (HF).** On a compact oriented
manifold on which integration is injective on top-degree de Rham cohomology, a smooth
fundamental class `μ` pairs with the de Rham image of every closed top form `η` to its integral,
provided the local chart formula holds for one oriented ball parametrisation `ψ`: forms supported
in `ψ(B(0, r))` integrate over `M` as over the oriented test simplex `ψ ∘ τ`. -/
theorem kroneckerPairing_deRhamHom_eq_integralTopForm {m : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    {μ : smoothSingularHomology I M (m + 1)} (hμ : IsSmoothFundamentalClass o μ)
    (hinj : Function.Injective (integralDeRham g o))
    (ψ : OrientedBallParam m o) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / ((m : ℝ) + 1))
    (hchart : ∀ η : DifferentialForm I M (m + 1), formTSupport η ⊆ ψ.toFun '' Metric.ball 0 r →
      integralTopForm g o η = integralSimplex η ψ.simplex)
    (η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker) :
    kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
      integralTopForm g o (η : DifferentialForm I M (m + 1)) := by
  obtain ⟨z, hz, hloc⟩ := hμ
  have hball : Metric.ball (0 : Fin (m + 1) → ℝ) r ⊆ ψ.domain := fun y hy =>
    ψ.closedBall_subset (Metric.closedBall_subset_closedBall (by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      linarith) (Metric.ball_subset_closedBall hy))
  have hW : IsOpen (ψ.toFun '' Metric.ball 0 r) := ψ.isOpen_image _ hball Metric.isOpen_ball
  have hne : (ψ.toFun '' Metric.ball 0 r).Nonempty :=
    ⟨ψ.toFun 0, 0, Metric.mem_ball_self hr0, rfl⟩
  obtain ⟨η₀, hsupp, hpos⟩ := exists_form_formTSupport_subset_integral_pos g o hW hne
  have hη₀ : exteriorDerivative η₀ = 0 := exteriorDerivative_eq_zero_of_top o η₀
  let x₀ := closedFormToDeRham (I := I) (M := M) (m + 1) ⟨η₀, LinearMap.mem_ker.2 hη₀⟩
  let L₁ : deRhamCohomology (IM := I) (M := M) (m + 1) →ₗ[ℝ] ℝ :=
    (kroneckerPairing I M (m + 1)).flip μ ∘ₗ deRhamHom (m + 1)
  have hL₂ : integralDeRham g o x₀ = integralTopForm g o η₀ :=
    integralDeRham_closedFormToDeRham g o _
  -- the integration cocycle of `η₀` is a relative cocycle of `(M, M ∖ ψ(B̄))`
  have hfA : ∀ σ : SmoothSimplex I M (m + 1), (∀ x, σ.1 x ∈ (ψ.ballImage r)ᶜ) →
      deRhamCochainMap (m + 1) η₀ σ = 0 := fun σ hσ => by
    rw [deRhamCochainMap_apply]
    refine integralSimplex_eq_zero_of_forall η₀ σ fun x => eq_zero_of_not_mem_formTSupport ?_
    intro hx
    obtain ⟨y, hy, hyx⟩ := hsupp hx
    exact hσ x ⟨y, Metric.ball_subset_closedBall hy, hyx⟩
  have hδ : smoothCoboundary (m + 1) (deRhamCochainMap (m + 1) η₀) = 0 := by
    rw [← deRhamCochainMap_exteriorDerivative, exteriorDerivative_eq_zero_of_top o, map_zero]
  have hL₁ : L₁ x₀ = integralTopForm g o η₀ := by
    change kroneckerPairing I M (m + 1) (deRhamHom (m + 1) x₀) μ = _
    rw [deRhamHom_mk (m + 1) η₀ hη₀, ← hz, kroneckerPairing_apply]
    have h := kroneckerChain_eq_of_locRelClass_eq hfA hδ (hloc ψ r hr0 hr)
    change kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀) z = _
    rw [show (kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀) z) =
      kroneckerChain I M (m + 1) (deRhamCochainMap (m + 1) η₀) (Finsupp.single ψ.simplex 1)
      from h, kroneckerChain_single, one_mul, deRhamCochainMap_apply, hchart η₀ hsupp]
  have hEq : L₁ = integralDeRham g o :=
    linearMap_eq_of_injective_of_eq L₁ (integralDeRham g o) hinj x₀
      (by rw [hL₂]; exact hpos.ne') (by rw [hL₁, hL₂])
  have h := LinearMap.congr_fun hEq (closedFormToDeRham (m + 1) η)
  rw [integralDeRham_closedFormToDeRham] at h
  exact h

end Compatibility

end IndexTheory.DeRham
