/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLaplacianReadIdentityProof
import RicciFlow.Bamler.Structure.Thm1550RowSliceChartEuclidLaplacianProof
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! # (Δ-param): the Laplacian through a parametrization, over two generic children (J557)

Target: (Δ-param) `LrlriParamLaplacianStatement` (`LimitRowLaplacianReadIdentityProof.lean`).
Generic Riemannian geometry; no Ricci flow input.

Proof. `Δ_g f(Ψ z) = G^{ij}(∂_i∂_j u - Γ^l_{ij}∂_l u)(z)`, `u = f ∘ Ψ`.
* (P1, child `LrlriParamJetStatement`) `C^∞` at `z` gives no smooth neighbourhood, but every
  quantity in the formula depends only on `Ψ z` and the 2-jet of `Ψ` at `z`: replace `Ψ` by a
  map `Ψ'` that is `C^∞` on an open `U ∋ z` with the same value, pullback coefficients, their
  first derivative and the same first two derivatives of `f ∘ Ψ'` at `z`.
* (P2, proved here, `lrlriParamNbhd_of_basis`) for `Ψ` smooth on an open `U ∋ z`: `dΨ_z` is
  injective (positive pullback) between spaces of equal dimension, hence an isomorphism; the
  inverse function theorem (`isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv`) makes
  `Ψ` a local diffeomorphism on an open `W ∋ z`; `rlapid_map_laplacian` with the proved
  `rlapidEuclidOpenLaplacian` gives the formula in the standard basis `rsclE` (`rsclLap`).
* (P3, child `LrlriCoordLapBasisStatement`) the coordinate expression is invariant under the
  constant change of basis `rsclE ↦ chartModelBasis`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis (coefficientGram)
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child (P1): 2-jet replacement.** If `Ψ : ℝᵈ → M` is `C^∞` at `z`, there is `Ψ'`, `C^∞`
on an open `U ∋ z`, with `Ψ' z = Ψ z`, the same pullback coefficients `Ψ'^* g = Ψ^* g` at `z`
and the same first derivative of them at `z`, and, for every smooth `f`, the same first and
second derivatives of `f ∘ Ψ'` and `f ∘ Ψ` at `z`.

TeX: `\Psi' = \chi^{-1}\circ P_2`, `\chi = ` the chart of `M` at `\Psi(z)`, `P_2` the quadratic
Taylor polynomial at `z` of `\chi\circ\Psi`.

*Why true (about 120 lines).* `φ = χ ∘ Ψ` is `C^∞` at `z` (into `E`), `P₂(z + h) = φ z +
Dφ(z)h + ½D²φ(z)(h, h)` is a polynomial with `P₂ z = φ z` and the same first and second
derivatives at `z`; `χ.target` is open (boundaryless), so `U = P₂⁻¹(χ.target)` is an open
neighbourhood of `z` and `Ψ' = χ.symm ∘ P₂` is `C^∞` on `U`. Near `z`, `χ ∘ Ψ' = P₂` and
`χ ∘ Ψ = φ`; the pullback coefficients are `g^χ(φ(·))(Dφ(·)·, Dφ(·)·)` with `g^χ` the
(smooth) coefficients of `g` in `χ`, and `f ∘ Ψ = (f ∘ χ⁻¹) ∘ φ`; by the chain rule their
values and derivatives up to the stated order at `z` depend only on the 2-jet of `φ` at `z`. -/
def LrlriParamJetStatement.{v, w} : Prop :=
  ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → M)
    (z : EuclideanSpace ℝ (Fin d)),
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ z →
    ∃ Ψ' : EuclideanSpace ℝ (Fin d) → M, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ z ∈ U ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ' U ∧
      Ψ' z = Ψ z ∧
      pullbackMetricCoefficients g Ψ' z = pullbackMetricCoefficients g Ψ z ∧
      fderiv ℝ (pullbackMetricCoefficients g Ψ') z =
        fderiv ℝ (pullbackMetricCoefficients g Ψ) z ∧
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
        fderiv ℝ (f ∘ Ψ') z = fderiv ℝ (f ∘ Ψ) z ∧
        fderiv ℝ (fderiv ℝ (f ∘ Ψ')) z = fderiv ℝ (fderiv ℝ (f ∘ Ψ)) z

/-- **Child (P3): the coordinate Laplacian is basis invariant.** For a positive definite
bilinear form `B` on `ℝᵈ`, a trilinear `DB`, a covector `β` and a bilinear `H`, the expression
`B^{ij}(H_{ij} - Γ^l_{ij}β_l)`, `Γ^l_{ij} = ½B^{lm}(DB_{ijm} + DB_{jim} - DB_{mij})`, has the
same value in the standard basis `rsclE` (`rsclLap`) and in `chartModelBasis ℝᵈ`
(`lrlriCoordLap`).

*Why true (about 100 lines).* With `P` the (invertible) change-of-basis matrix, the Gram
matrices are `PᵀBP`, the components of `H`, `β`, `DB` transform in every slot by `P`, and
`(PᵀBP)⁻¹ = P⁻¹B⁻¹P⁻ᵀ`; every index of the expression is contracted against an inverse Gram
index, so the `P`s cancel. Equivalently, both sides equal `tr_B H - β(tr_B Γ)` computed
intrinsically. Check: `d = 1`, `B = x⁻²`, `DB = -2x⁻³`, `β = 1`, `H = 0` gives `x` in every
basis `{λe}` (`B ↦ λ²B`, `DB ↦ λ³DB`, `β ↦ λβ`). -/
def LrlriCoordLapBasisStatement : Prop :=
  ∀ {d : ℕ} (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (DB : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
    (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < B v v) →
    rsclLap (fun a b => B (rsclE a) (rsclE b)) (fun m a b => DB (rsclE m) (rsclE a) (rsclE b))
        (fun a => β (rsclE a)) (fun a b => H (rsclE a) (rsclE b)) =
      lrlriCoordLap
        (fun i j => B (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))
        (fun m i j => DB (chartModelBasis (EuclideanSpace ℝ (Fin d)) m)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))
        (fun l => β (chartModelBasis (EuclideanSpace ℝ (Fin d)) l))
        (fun i j => H (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))

/-! ## (P2) The formula for `Ψ` smooth on a neighbourhood, over (P3) -/

section Nbhd

universe v w

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- **(P2) over (P3).** For `Ψ` smooth on an open `U ∋ z` with positive definite pullback at
`z` and `d = dim M`, `Δ_g f(Ψ z)` is the coordinate expression of `f ∘ Ψ` in `chartModelBasis`. -/
theorem lrlriParamNbhd_of_basis (hB : LrlriCoordLapBasisStatement)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d : ℕ} (Ψ : EuclideanSpace ℝ (Fin d) → M)
    (f : M → ℝ) (z : EuclideanSpace ℝ (Fin d)) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hd : d = Module.finrank ℝ E) (hU : IsOpen U) (hzU : z ∈ U)
    (hΨ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ U)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < pullbackMetricCoefficients g Ψ z v v) :
    laplacian (LeviCivita g) g f (Ψ z) =
      lrlriCoordLap (coefficientGram (pullbackMetricCoefficients g Ψ) z)
        (fun m i j => fderiv ℝ (pullbackMetricCoefficients g Ψ) z
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) m)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j))
        (fun l => fderiv ℝ (f ∘ Ψ) z (chartModelBasis (EuclideanSpace ℝ (Fin d)) l))
        (fun i j => fderiv ℝ (fderiv ℝ (f ∘ Ψ)) z (chartModelBasis (EuclideanSpace ℝ (Fin d)) i)
          (chartModelBasis (EuclideanSpace ℝ (Fin d)) j)) := by
  classical
  have hΨz : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ Ψ z :=
    hΨ.contMDiffAt (hU.mem_nhds hzU)
  -- `dΨ_z` is an isomorphism
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ z
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    by_contra hne
    have hp := hpos v hne
    have h0 : pullbackMetricCoefficients g Ψ z v v = 0 := by
      have key : ∀ B : E →L[ℝ] E →L[ℝ] ℝ, B 0 0 = 0 := fun B => by simp
      change g.inner (Ψ z) (D v) (D v) = 0
      rw [hv]
      exact key (g.inner (Ψ z))
    exact hp.ne' h0
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact hd
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E))).1 hinj
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E)
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hA : (A : EuclideanSpace ℝ (Fin d) →L[ℝ] E) = D :=
    ContinuousLinearMap.ext fun _ => rfl
  have hdΨ : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ z
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] E) := by
    rw [hA]
    exact (hΨz.mdifferentiableAt (by simp)).hasMFDerivAt
  -- inverse function theorem: a local diffeomorphism on an open `W ∋ z`
  obtain ⟨Φ, hzΦ, hEq⟩ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      Ψ hΨ hU z hzU A hdΨ
  have hχ : ∀ z' ∈ Φ.source, IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ z' :=
    fun z' hz' => ⟨Φ, hz', hEq⟩
  have hmap := rlapid_map_laplacian rlapidEuclidOpenLaplacian g Ψ Φ.open_source hχ hf hzΦ
  -- derivatives of the coefficient field and of `f ∘ Ψ`
  have hPd : HasFDerivAt (pullbackMetricCoefficients g Ψ)
      (fderiv ℝ (pullbackMetricCoefficients g Ψ) z) z :=
    (((contDiffOn_pullback_metric_coefficients g hU hΨ).contDiffAt
      (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
  have hu : ContDiffAt ℝ ∞ (f ∘ Ψ) z :=
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hΨ)).contDiffAt (hU.mem_nhds hzU)
  have hDu : HasFDerivAt (fderiv ℝ (f ∘ Ψ)) (fderiv ℝ (fderiv ℝ (f ∘ Ψ)) z) z :=
    ((hu.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e2 : rsclDG (fun z' a b => pullbackMetricCoefficients g Ψ z' (rsclE a) (rsclE b)) z =
      fun m a b => fderiv ℝ (pullbackMetricCoefficients g Ψ) z (rsclE m) (rsclE a) (rsclE b) := by
    funext m a b
    have key : HasFDerivAt (fun z' => pullbackMetricCoefficients g Ψ z' (rsclE a) (rsclE b))
        ((ContinuousLinearMap.apply ℝ ℝ (rsclE b)).comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (rsclE a)).comp
            (fderiv ℝ (pullbackMetricCoefficients g Ψ) z))) z :=
      (ContinuousLinearMap.apply ℝ ℝ (rsclE b)).hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
          (rsclE a)).hasFDerivAt.comp z hPd)
    change fderiv ℝ (fun z' => pullbackMetricCoefficients g Ψ z' (rsclE a) (rsclE b)) z
      (rsclE m) = _
    rw [key.fderiv]
    rfl
  have e4 : rsclD2 (f ∘ Ψ) z =
      fun a b => fderiv ℝ (fderiv ℝ (f ∘ Ψ)) z (rsclE a) (rsclE b) := by
    funext a b
    have key : HasFDerivAt (fun z' => fderiv ℝ (f ∘ Ψ) z' (rsclE b))
        ((ContinuousLinearMap.apply ℝ ℝ (rsclE b)).comp (fderiv ℝ (fderiv ℝ (f ∘ Ψ)) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (rsclE b)).hasFDerivAt.comp z hDu
    change fderiv ℝ (fun z' => fderiv ℝ (f ∘ Ψ) z' (rsclE b)) z (rsclE a) = _
    rw [key.fderiv]
    rfl
  have hfin2 := hB (pullbackMetricCoefficients g Ψ z) (fderiv ℝ (pullbackMetricCoefficients g Ψ) z)
    (fderiv ℝ (f ∘ Ψ) z) (fderiv ℝ (fderiv ℝ (f ∘ Ψ)) z) hpos
  rw [hmap]
  refine Eq.trans ?_ hfin2
  change rsclLap (fun a b => pullbackMetricCoefficients g Ψ z (rsclE a) (rsclE b))
    (rsclDG (fun z' a b => pullbackMetricCoefficients g Ψ z' (rsclE a) (rsclE b)) z)
    (fun a => fderiv ℝ (f ∘ Ψ) z (rsclE a)) (rsclD2 (f ∘ Ψ) z) = _
  rw [e2, e4]

end Nbhd

/-! ## (Δ-param) over (P1) and (P3) -/

/-- **(Δ-param) over the children (P1) jet replacement and (P3) basis invariance.** -/
theorem lrlriParamLaplacian_of_children.{v, w} (hJ : LrlriParamJetStatement.{v, w})
    (hB : LrlriCoordLapBasisStatement) : LrlriParamLaplacianStatement.{v, w} := by
  intro E _ _ _ M _ _ _ _ _ g d Ψ f z hd hΨ hf hpos
  obtain ⟨Ψ', U, hU, hzU, hΨ', h0, h1, h2, h3⟩ := hJ g Ψ z hΨ
  obtain ⟨h4, h5⟩ := h3 f hf
  have hpos' : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
      0 < pullbackMetricCoefficients g Ψ' z v v := by
    rw [h1]
    exact hpos
  have key := lrlriParamNbhd_of_basis hB g Ψ' f z hd hU hzU hΨ' hf hpos'
  have hG : coefficientGram (pullbackMetricCoefficients g Ψ') z =
      coefficientGram (pullbackMetricCoefficients g Ψ) z := by
    funext i j
    change pullbackMetricCoefficients g Ψ' z _ _ = pullbackMetricCoefficients g Ψ z _ _
    rw [h1]
  rw [h0, hG, h2, h4, h5] at key
  exact key

end RicciFlow.Bamler.Structure
