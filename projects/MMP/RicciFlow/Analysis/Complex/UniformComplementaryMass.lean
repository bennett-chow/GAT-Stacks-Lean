/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.AffineBackgroundMass

/-!
# Uniform native complementary cohomological masses

All complementary powers have exact potential invariance. A single constant
controls every degree, affine source time, regularization and smooth potential.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open scoped Manifold ContDiff
namespace ComplexManifold.UniformComplementaryMass
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold

private theorem even_comm {p q : ℕ} (A : Form E M (2 * p)) (B : Form E M q) :
    wedge A B = castForm (by omega) (wedge B A) := by
  have he := wedge_comm A B
  have hs : (-1 : ℝ) ^ (2 * p * q) = 1 := by rw [Nat.mul_assoc, pow_mul]; norm_num
  rw [hs, one_smul] at he
  exact he

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]

/-- Every original complementary mass is independent of the smooth potential. -/
theorem complementary_mass_add_ddC {n : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E) (B θ : Form E M 2)
    (hB : exteriorDerivative B = 0) (hθ : exteriorDerivative θ = 0)
    (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : Fin (n + 1)) :
    topIntegral b (castForm (by omega)
      (wedge (formWedgePow B (n - l.val))
        (formWedgePow (θ + manifoldDdc J φ φ.contMDiff) l.val))) =
    topIntegral b (castForm (by omega)
      (wedge (formWedgePow B (n - l.val)) (formWedgePow θ l.val))) := by
  rw [even_comm (formWedgePow B (n - l.val)),
    even_comm (formWedgePow B (n - l.val)), castForm_castForm, castForm_castForm]
  exact CompactCohomologicalMass.topIntegral_pow_add_exact (by omega) b θ hθ
    (manifoldDc J φ φ.contMDiff) (formWedgePow B (n - l.val))
    (exteriorDerivative_formWedgePow hB _)

/-- One positive constant precedes all degrees, affine times, epsilon values
and smooth potentials, without any potential norm or mass bound premise. -/
theorem exists_uniform_affine_complementary_masses {n : ℕ}
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (B A₀ A₁ : Form E M 2) (hB : exteriorDerivative B = 0)
    (hA₀ : exteriorDerivative A₀ = 0) (hA₁ : exteriorDerivative A₁ = 0)
    (τ : ℝ) :
    ∃ C : ℝ, And (0 < C) (∀ t ∈ Icc 0 τ, ∀ ε ∈ Icc (0 : ℝ) 1,
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ l : Fin (n + 1),
      |topIntegral b (castForm (by omega)
        (wedge (formWedgePow B (n - l.val))
          (formWedgePow ((1 - t / τ) • A₀ + (t / τ) • A₁ + ε • B +
            manifoldDdc J φ φ.contMDiff) l.val)))| ≤ C) := by
  let A : Fin 3 → Form E M 2 := ![A₀, A₁, B]
  let c : Fin 3 → (ℝ × ℝ) → ℝ := ![fun z => 1 - z.1 / τ,
    fun z => z.1 / τ, fun z => z.2]
  let F (l : Fin (n + 1)) (z : ℝ × ℝ) : ℝ :=
    topIntegral b (castForm (by omega)
      (wedge (formWedgePow B (n - l.val))
        (formWedgePow ((1 - z.1 / τ) • A₀ + (z.1 / τ) • A₁ + z.2 • B) l.val)))
  have hc : ∀ i, Continuous (c i) := by
    intro i
    fin_cases i
    · exact continuous_const.sub (continuous_fst.div_const τ)
    · exact continuous_fst.div_const τ
    · exact continuous_snd
  have he (z : ℝ × ℝ) : ∑ i, c i z • A i =
      (1 - z.1 / τ) • A₀ + (z.1 / τ) • A₁ + z.2 • B := by
    simp [A, c, Fin.sum_univ_succ, add_assoc]
  have hF (l : Fin (n + 1)) : Continuous (F l) := by
    have ht := AffineBackgroundMass.continuous_topIntegral_pow_sum
      (by omega : 2 * l.val + 2 * (n - l.val) = n * 2) b A c hc
      (formWedgePow B (n - l.val))
    simp_rw [he] at ht
    simpa only [F, even_comm (formWedgePow B (n - l.val)), castForm_castForm] using ht
  have hs : Continuous (fun z => ∑ l : Fin (n + 1), |F l z|) :=
    continuous_finsetSum _ fun l _ => (hF l).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hs.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro t ht ε hε φ l
  have hclosed : exteriorDerivative
      ((1 - t / τ) • A₀ + (t / τ) • A₁ + ε • B) = 0 := by
    rw [exteriorDerivative_add, exteriorDerivative_add, exteriorDerivative_smul,
      exteriorDerivative_smul, exteriorDerivative_smul, hA₀, hA₁, hB,
      smul_zero, smul_zero, smul_zero, zero_add, zero_add]
  rw [complementary_mass_add_ddC b B _ hB hclosed φ l]
  change |F l (t, ε)| ≤ max C 0 + 1
  have hsum : |F l (t, ε)| ≤ ∑ j : Fin (n + 1), |F j (t, ε)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (F j (t, ε))) (Finset.mem_univ l)
  have hbnd := hC (t, ε) (show (t, ε) ∈ Icc 0 τ ×ˢ Icc (0 : ℝ) 1 from ⟨ht, hε⟩)
  rw [Real.norm_eq_abs] at hbnd
  exact hsum.trans ((le_abs_self _).trans (hbnd.trans (by linarith [le_max_left C 0])))

end ComplexManifold.UniformComplementaryMass
