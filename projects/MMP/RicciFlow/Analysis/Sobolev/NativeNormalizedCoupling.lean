/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.WeightedSecondTimeDerivative

/-! # Native normalized coefficients of the same weighted first-order system -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

/-- Zeroth-order coefficient after inverse-density transport and source normalization. -/
def nativeCouplingZeroCoeff {n k : ℕ}
    (a : Fin k → Fin k → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin k → Fin k → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (w χ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (i j : Fin k) (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  a i j p * w p + (∑ l, b i j l p * coefficientJet w [some l] p) -
    if i = j then χ p else 0

/-- First-order coefficient after inverse-density transport. -/
def nativeCouplingFirstCoeff {n k : ℕ}
    (b : Fin k → Fin k → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (i j : Fin k) (l : Fin n) (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  b i j l p * w p

/-- The same physical source becomes a native first-order normalized source and PDE. -/
def nativeNormalizedCouplingContract {n k : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (a : Fin k → Fin k → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin k → Fin k → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (w χ ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  let a₀ := nativeCouplingZeroCoeff a b w χ
  let b₀ := nativeCouplingFirstCoeff b w
  (∀ i j, ContDiffOn ℝ ∞ (a₀ i j) Ω) ∧
  (∀ i j l, ContDiffOn ℝ ∞ (b₀ i j l) Ω) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (U F : Fin k → Lp ℝ 2 μ)
    (D : Fin k → Fin n → Lp ℝ 2 μ)
    (J : Fin k → List (JetDirection n) → Lp ℝ 2 μ),
    (∀ i l, HasProductWeakDerivative μ Ω (D i l) (U i) (some l)) →
    (∀ i, HasProductWeakJet 1 μ Ω (fun p => w p * U i p) (J i)) →
    (∀ i, F i =ᵐ[μ] fun p => (∑ j, a i j p * J j [] p) +
      ∑ j, ∑ l, b i j l p * J j [some l] p) →
    (∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, ρ p * U i p * fderiv ℝ φ p (jetDirection none) ∂μ) =
        (∑ l, ∑ j, ∫ p, A l j p * D i l p *
          fderiv ℝ φ p (jetDirection (some j)) ∂μ) - ∫ p, ρ p * F i p * φ p ∂μ) →
    ∃ H : Fin k → Lp ℝ 2 μ,
      (∑ i, ‖H i‖ ^ 2) ≤ C * ((∑ i, ‖U i‖ ^ 2) + ∑ i, ∑ l, ‖D i l‖ ^ 2) ∧
      (∀ i, H i =ᵐ[μ] fun p => F i p - χ p * U i p) ∧
      (∀ i, H i =ᵐ[μ] fun p => (∑ j, a₀ i j p * U j p) +
        ∑ j, ∑ l, b₀ i j l p * D j l p) ∧
      ∀ i φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p, ρ p * U i p * fderiv ℝ φ p (jetDirection none) ∂μ) =
          (∑ l, ∑ j, ∫ p, A l j p * D i l p *
            fderiv ℝ φ p (jetDirection (some j)) ∂μ) -
          ∫ p, (ρ p * H i p + coefficientJet ρ [none] p * U i p) * φ p ∂μ

open private finite_weighted_direction from
  RicciFlow.Analysis.Sobolev.WeightedThirdDerivativeTransport
open private finite_coefficient_source coefficient_jet_smooth product_weak_derivative_unique from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma weighted_first_formula {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω) (w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContDiffOn ℝ ∞ w Ω)
    (hb : ∀ z, z.length ≤ 1 → MemLp (coefficientJet w z) ∞ μ)
    (U : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ)
    (J : List (JetDirection n) → Lp ℝ 2 μ)
    (hD : ∀ l, HasProductWeakDerivative μ Ω (D l) U (some l))
    (hJ : HasProductWeakJet 1 μ Ω (fun p => w p * U p) J) :
    ∀ l, J [some l] =ᵐ[μ] fun p =>
      w p * D l p + coefficientJet w [some l] p * U p := by
  intro l
  choose _C _hC hs using finite_weighted_direction μ Ω hΩ
    (fun _ : Unit => w) (some l) (fun _ => hw)
    (fun _ => hb [] (by simp)) (fun _ => hb [some l] (by simp))
  choose G _hGn hG he using hs (fun _ => U) (fun _ => D l) (J [])
    (fun _ => hD l) (by simpa using hJ.1)
  have hEq := product_weak_derivative_unique hΩ hμΩ (hJ.2 [] (by simp) (some l)) hG
  simpa only [hEq, Fintype.sum_unique] using he

private lemma coupling_algebra {n k : ℕ}
    (a : Fin k → ℝ) (b : Fin k → Fin n → ℝ) (w χ : ℝ)
    (dw : Fin n → ℝ) (U : Fin k → ℝ) (D : Fin k → Fin n → ℝ) (i : Fin k) :
    ((∑ j, a j * (w * U j)) +
      ∑ j, ∑ l, b j l * (w * D j l + dw l * U j)) - χ * U i =
      (∑ j, (a j * w + (∑ l, b j l * dw l) - if i = j then χ else 0) * U j) +
        ∑ j, ∑ l, (b j l * w) * D j l := by
  have hd : (∑ j, (if i = j then χ else 0) * U j) = χ * U i := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [add_mul, sub_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [hd]
  ring

/-- Normalize the actual weighted coupled source, preserving its source and PDE identities. -/
theorem native_normalized_coupling {n k : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hμΩ : ∀ᵐ p ∂μ, p ∈ Ω)
    (a : Fin k → Fin k → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin k → Fin k → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (w χ ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) Ω)
    (hbs : ∀ i j l, ContDiffOn ℝ ∞ (b i j l) Ω)
    (hws : ContDiffOn ℝ ∞ w Ω) (hχs : ContDiffOn ℝ ∞ χ Ω)
    (ha : ∀ i j, MemLp (a i j) ∞ μ) (hb : ∀ i j l, MemLp (b i j l) ∞ μ)
    (hw : ∀ z, z.length ≤ 1 → MemLp (coefficientJet w z) ∞ μ) (hχ : MemLp χ ∞ μ)
    (hρχ : ∀ᵐ p ∂μ, ρ p * χ p = coefficientJet ρ [none] p) :
    nativeNormalizedCouplingContract μ Ω a b w χ ρ A := by
  classical
  unfold nativeNormalizedCouplingContract
  intro a₀ b₀
  have hzero (i j) : ContDiffOn ℝ ∞ (a₀ i j) Ω := by
    change ContDiffOn ℝ ∞ (fun p => a i j p * w p +
      (∑ l, b i j l p * coefficientJet w [some l] p) -
        if i = j then χ p else 0) Ω
    have hs : ContDiffOn ℝ ∞
        (fun p => a i j p * w p + ∑ l, b i j l p * coefficientJet w [some l] p) Ω :=
      ((has i j).mul hws).add (ContDiffOn.sum fun l _ =>
        (hbs i j l).mul (coefficient_jet_smooth hΩ hws [some l]))
    by_cases hij : i = j
    · simpa only [hij, ite_true] using hs.sub hχs
    · simpa only [hij, ite_false, sub_zero] using hs
  have hfirst (i j l) : ContDiffOn ℝ ∞ (b₀ i j l) Ω := (hbs i j l).mul hws
  have hz (i j) : MemLp (a₀ i j) ∞ μ := by
    change MemLp (fun p => a i j p * w p +
      (∑ l, b i j l p * coefficientJet w [some l] p) -
        if i = j then χ p else 0) ∞ μ
    have hs : MemLp
        (fun p => a i j p * w p + ∑ l, b i j l p * coefficientJet w [some l] p) ∞ μ :=
      ((ha i j).mul (hw [] (by simp))).add
        (memLp_finsetSum Finset.univ fun l _ => (hb i j l).mul (hw [some l] (by simp)))
    by_cases hij : i = j
    · convert hs.sub hχ using 1
      ext p
      simp [hij]
    · simpa only [hij, ite_false, sub_zero] using hs
  have hfb (i j l) : MemLp (b₀ i j l) ∞ μ := (hb i j l).mul (hw [] (by simp))
  let coeff := fun i => Sum.elim (a₀ i) (fun jl : Fin k × Fin n => b₀ i jl.1 jl.2)
  have hcoeff (i z) : MemLp (coeff i z) ∞ μ := by
    rcases z with j | ⟨j, l⟩
    · exact hz i j
    · exact hfb i j l
  choose C hC hsource using fun i => finite_coefficient_source (coeff i) (hcoeff i)
  refine ⟨hzero, hfirst, ∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  intro U F D J hD hJ hF hpde
  let Y := Sum.elim U (fun jl : Fin k × Fin n => D jl.1 jl.2)
  choose H hHe hHn using fun i => hsource i Y
  have hformula (i) : H i =ᵐ[μ] fun p => (∑ j, a₀ i j p * U j p) +
      ∑ j, ∑ l, b₀ i j l p * D j l p := by
    simpa only [coeff, Y, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr] using hHe i
  have hJfirst (i l) := weighted_first_formula μ Ω hΩ hμΩ w hws hw
    (U i) (D i) (J i) (hD i) (hJ i) l
  have hactual (i) : H i =ᵐ[μ] fun p => F i p - χ p * U i p := by
    filter_upwards [hformula i, hF i, ae_all_iff.mpr (fun j => (hJ j).1),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (hJfirst j))] with p hh hf hj hd
    rw [hh, hf]
    simp only [hj, hd]
    exact (coupling_algebra (fun j => a i j p) (fun j l => b i j l p)
      (w p) (χ p) (fun l => coefficientJet w [some l] p)
      (fun j => U j p) (fun j l => D j l p) i).symm
  refine ⟨H, ?_, hactual, hformula, ?_⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hHn i)
    simpa only [Y, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul] using hs
  · intro i φ hφ hc hs
    rw [hpde i φ hφ hc hs]
    congr 1
    apply integral_congr_ae
    filter_upwards [hactual i, hρχ] with p hh hr
    rw [hh, ← hr]
    ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
