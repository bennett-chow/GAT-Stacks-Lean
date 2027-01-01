import IndexTheory.Geometry.ModeSeriesCollar
import IndexTheory.Geometry.EigenformDerivativeBoundsOdd3

/-!
# Mode series of eigenforms of the odd signature operator

The even eigenforms `φᵢ = (fᵢ, wᵢ)` of `B` and the odd ones `S φᵢ = (⋆₂wᵢ, ⋆₀fᵢ)` have covariant
jets bounded by polynomials in `λᵢ` (`jetPolyBounded_evenSig_fst`, …), so every rapid mode
series in them is smooth (`ModeSeries.contMDiffOn_modeSeries`). On the collar, the 4-tuples
`ξᵢ = (fᵢ, ⋆₂wᵢ, wᵢ, ⋆₀fᵢ)` are `B`-eigen (`isBEigen_evenSigModeTuple`) and give mode data for
any smooth rapid coefficients (`modeData_evenSig`), in particular for `cᵢ e^{-λᵢ u}`
(`modeData_evenSig_exp`).
-/

noncomputable section

open Bundle Manifold DifferentialGeometry Set
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace ModeSeries

open Analysis EigenDeriv Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

theorem jetPolyBounded_evenSig_fst (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    JetPolyBounded g (fun i => (evenSigForm g o i).1) (evenSigEigenvalue g o) := by
  intro J
  obtain ⟨C, hC, hb⟩ := exists_evenSigEigen_covGrad_bound3_le g o J
  refine ⟨C, hC, 4 * (J + 2), fun i j hj x => ?_⟩
  have h := (hb (evenSigEigenvalue g o i) (evenSigForm g o i)
    ((evenSigEigenvalue_spec g o).2.1 i) j hj x).1
  rwa [(evenSigEigenvalue_spec g o).1 i, (evenSigBasis g o).orthonormal.norm_eq_one, one_pow,
    mul_one] at h

theorem jetPolyBounded_evenSig_snd (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    JetPolyBounded g (fun i => (evenSigForm g o i).2) (evenSigEigenvalue g o) := by
  intro J
  obtain ⟨C, hC, hb⟩ := exists_evenSigEigen_covGrad_bound3_le g o J
  refine ⟨C, hC, 4 * (J + 2), fun i j hj x => ?_⟩
  have h := (hb (evenSigEigenvalue g o i) (evenSigForm g o i)
    ((evenSigEigenvalue_spec g o).2.1 i) j hj x).2
  rwa [(evenSigEigenvalue_spec g o).1 i, (evenSigBasis g o).orthonormal.norm_eq_one, one_pow,
    mul_one] at h

private theorem mse_odd_bound (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : evenSigIdx g o), ∀ j ≤ J, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (1 + j) x
          ((iteratedCovGrad g 0 1 j
            (smoothFormToTensor g (evenOddStar g o (evenSigForm g o i)).1)).toSection x) ≤
        C * (1 + |evenSigEigenvalue g o i|) ^ (4 * (J + 2)) ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 (3 + j) x
          ((iteratedCovGrad g 0 3 j
            (smoothFormToTensor g (evenOddStar g o (evenSigForm g o i)).2)).toSection x) ≤
        C * (1 + |evenSigEigenvalue g o i|) ^ (4 * (J + 2)) := by
  choose C hC hb using fun j => exists_oddSigEigen_covGrad_bound3 g o j
  refine ⟨∑ j ∈ Finset.range (J + 1), C j, Finset.sum_nonneg fun j _ => hC j,
    fun i j hj x => ?_⟩
  have hξ : oddSignatureOperator3 g o (evenOddStar g o (evenSigForm g o i)) =
      evenSigEigenvalue g o i • evenOddStar g o (evenSigForm g o i) :=
    (oddSignatureOperator3_eigen_iff g o _ _).mpr ((evenSigEigenvalue_spec g o).2.1 i)
  have h := hb j _ _ hξ x
  rw [LinearEquiv.symm_apply_apply, (evenSigEigenvalue_spec g o).1 i,
    (evenSigBasis g o).orthonormal.norm_eq_one, one_pow, mul_one] at h
  have hCj : C j ≤ ∑ j ∈ Finset.range (J + 1), C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (by omega))
  have h1 : (1 : ℝ) ≤ 1 + |evenSigEigenvalue g o i| := by
    linarith [abs_nonneg (evenSigEigenvalue g o i)]
  have hp : (1 + |evenSigEigenvalue g o i|) ^ (4 * (j + 2)) ≤
      (1 + |evenSigEigenvalue g o i|) ^ (4 * (J + 2)) := pow_le_pow_right₀ h1 (by omega)
  have hS : 0 ≤ ∑ j ∈ Finset.range (J + 1), C j := Finset.sum_nonneg fun j _ => hC j
  exact ⟨h.1.trans (mul_le_mul hCj hp (by positivity) hS),
    h.2.trans (mul_le_mul hCj hp (by positivity) hS)⟩

theorem jetPolyBounded_oddSig_fst (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    JetPolyBounded g (fun i => (evenOddStar g o (evenSigForm g o i)).1) (evenSigEigenvalue g o) :=
  fun J => by
    obtain ⟨C, hC, hb⟩ := mse_odd_bound g o J
    exact ⟨C, hC, 4 * (J + 2), fun i j hj x => (hb i j hj x).1⟩

theorem jetPolyBounded_oddSig_snd (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    JetPolyBounded g (fun i => (evenOddStar g o (evenSigForm g o i)).2) (evenSigEigenvalue g o) :=
  fun J => by
    obtain ⟨C, hC, hb⟩ := mse_odd_bound g o J
    exact ⟨C, hC, 4 * (J + 2), fun i j hj x => (hb i j hj x).2⟩

end ModeSeries

namespace Collar

open Analysis ModeSeries

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)

/-- The `B`-eigen 4-tuple `(fᵢ, ⋆₂wᵢ, wᵢ, ⋆₀fᵢ)` of the canonical eigenbasis. -/
def evenSigModeTuple (i : evenSigIdx h o) :
    DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3 :=
  ((evenSigForm h o i).1, (evenOddStar h o (evenSigForm h o i)).1, (evenSigForm h o i).2,
    (evenOddStar h o (evenSigForm h o i)).2)

theorem isBEigen_evenSigModeTuple (i : evenSigIdx h o) :
    IsBEigen h o (evenSigModeTuple h o i) (evenSigEigenvalue h o i) := by
  refine ⟨?_, ?_⟩
  · change evenSignatureOperator3 h o (evenSigForm h o i) =
      evenSigEigenvalue h o i • evenSigForm h o i
    exact (evenSigEigenvalue_spec h o).2.1 i
  · dsimp only [evenSigModeTuple]
    rw [Prod.mk.eta]
    exact (oddSignatureOperator3_eigen_iff h o _ _).mpr ((evenSigEigenvalue_spec h o).2.1 i)

/-- **Mode data of the canonical eigenbasis** for any smooth rapid coefficients. -/
theorem modeData_evenSig (a : evenSigIdx h o → ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hab : CoeffRapid a (evenSigEigenvalue h o) univ) :
    ModeData h (evenSigModeTuple h o) (evenSigEigenvalue h o) a :=
  ⟨jetPolyBounded_evenSig_fst h o, jetPolyBounded_oddSig_fst h o,
    jetPolyBounded_evenSig_snd h o, jetPolyBounded_oddSig_snd h o, ha, hab⟩

/-- **Exponential mode data**: the coefficients `cᵢ e^{-λᵢ u}` are admissible as soon as
`Σᵢ |cᵢ| (1 + |λᵢ|)^N e^{-λᵢ u}` converges for every `N` and every `u`. -/
theorem modeData_evenSig_exp (c : evenSigIdx h o → ℝ)
    (hc : ∀ (N : ℕ) (u : ℝ), Summable (fun i => |c i| * (1 + |evenSigEigenvalue h o i|) ^ N *
      Real.exp (-(evenSigEigenvalue h o i) * u))) :
    ModeData h (evenSigModeTuple h o) (evenSigEigenvalue h o)
      (fun i u => c i * Real.exp (-(evenSigEigenvalue h o i) * u)) :=
  modeData_evenSig h o _ (fun i => contDiff_exp_coeff (c i) (evenSigEigenvalue h o i))
    (coeffRapid_exp c (evenSigEigenvalue h o) fun N u _ => hc N u)

end Collar

end IndexTheory

end
