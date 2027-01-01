/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CompactCohomologicalMass

/-!
# Uniform mass for the original affine background

Finite expansion proves continuity of actual wedge-power top integrals.
Compact parameter intervals give one bound before all smooth potentials,
whose contributions vanish by native cohomological invariance.
-/
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace ComplexManifold.AffineBackgroundMass
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential (manifoldDdc)
open PotentialCurrent PositivityStokes CompactCohomologicalMass

universe uE uM uι uX
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private theorem cast_assoc {k l m N : ℕ} (h : k + l + m = N)
    (A : Form E M k) (B : Form E M l) (T : Form E M m) :
    castForm h (wedge (wedge A B) T) =
      castForm (by omega) (wedge A (wedge B T)) := by
  have he := wedge_assoc A B T
  change castForm (by omega : k + (l + m) = k + l + m)
    (wedge A (wedge B T)) = wedge (wedge A B) T at he
  rw [← he, castForm_castForm]

private theorem comm_two {k : ℕ} (A : Form E M 2) (B : Form E M k) :
    wedge A B = castForm (by omega) (wedge B A) := by
  have h := wedge_comm A B
  have hs : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; simp
  rw [hs, one_smul] at h
  exact h

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [SecondCountableTopology M] [CompactSpace M]

private def integralLeft {q N : ℕ} (h : 2 + q = N)
    (b : Module.Basis (Fin N) ℝ E) (T : Form E M q) : Form E M 2 →ₗ[ℝ] ℝ where
  toFun A := topIntegral b (castForm h (wedge A T))
  map_add' A B := by
    rw [add_wedge, castForm_add]
    exact topIntegral_add b _ _ isCompact_univ isCompact_univ
      (vanishesOff_univ _) (vanishesOff_univ _)
  map_smul' c A := by
    change topIntegral b (castForm h (wedge (c • A) T)) =
      c * topIntegral b (castForm h (wedge A T))
    rw [smul_wedge, castForm_smul, topIntegral_smul]

omit [FiniteDimensional ℂ E] [SecondCountableTopology M] in
/-- Finite scalar expansion makes native wedge-power mass continuous in all
coefficient parameters, without requiring positivity or closedness. -/
theorem continuous_topIntegral_pow_sum {ι : Type uι} [Fintype ι]
    {X : Type uX} [TopologicalSpace X] {p q N : ℕ} (hdeg : 2 * p + q = N)
    (b : Module.Basis (Fin N) ℝ E) (A : ι → Form E M 2)
    (c : ι → X → ℝ) (hc : ∀ i, Continuous (c i)) (T : Form E M q) :
    Continuous (fun x => topIntegral b (castForm hdeg
      (wedge (formWedgePow (∑ i, c i x • A i) p) T))) := by
  classical
  induction p generalizing q with
  | zero =>
    change Continuous (fun _ : X => topIntegral b (castForm hdeg
      (wedge (castForm (by omega : 0 = 2 * 0) (oneForm E M)) T)))
    exact continuous_const
  | succ p ih =>
    have he (x : X) :
        topIntegral b (castForm hdeg
          (wedge (formWedgePow (∑ i, c i x • A i) (p + 1)) T)) =
        ∑ i, c i x * topIntegral b (castForm (by omega)
          (wedge (formWedgePow (∑ j, c j x • A j) p) (wedge (A i) T))) := by
      change topIntegral b (castForm hdeg
        (wedge (castForm (by omega)
          (wedge (∑ i, c i x • A i) (formWedgePow (∑ i, c i x • A i) p))) T)) = _
      rw [castForm_wedge_left, castForm_castForm, cast_assoc]
      change integralLeft (by omega) b
        (wedge (formWedgePow (∑ i, c i x • A i) p) T) (∑ i, c i x • A i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change c i x * topIntegral b (castForm _ (wedge (A i)
        (wedge (formWedgePow (∑ i, c i x • A i) p) T))) = _
      congr 2
      rw [← cast_assoc (by omega) (A i), comm_two (A i),
        castForm_wedge_left, castForm_castForm, cast_assoc]
    simp_rw [he]
    exact continuous_finsetSum _ fun i _ => (hc i).mul (ih (by omega) (wedge (A i) T))

/-- One mass constant controls the actual affine background and every smooth
ddC potential throughout the closed time and regularization intervals. -/
theorem exists_uniform_regularized_reference_mass {n : ℕ}
    (b : Module.Basis (Fin ((n + 1) * 2)) ℝ E)
    (B A₀ A₁ : Form E M 2) (hB : exteriorDerivative B = 0)
    (hA₀ : exteriorDerivative A₀ = 0) (hA₁ : exteriorDerivative A₁ = 0)
    (τ : ℝ) :
    ∃ C : ℝ, And (0 < C) (∀ t ∈ Icc 0 τ, ∀ ε ∈ Icc (0 : ℝ) 1,
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      |topIntegral b (castForm (by omega)
        (wedge B (formWedgePow
          ((1 - t / τ) • A₀ + (t / τ) • A₁ + ε • B +
            manifoldDdc J φ φ.contMDiff) n)))| ≤ C) := by
  let A : Fin 3 → Form E M 2 := ![A₀, A₁, B]
  let c : Fin 3 → (ℝ × ℝ) → ℝ := ![fun z => 1 - z.1 / τ, fun z => z.1 / τ,
    fun z => z.2]
  have hc : ∀ i, Continuous (c i) := by
    intro i
    fin_cases i
    · exact continuous_const.sub (continuous_fst.div_const τ)
    · exact continuous_fst.div_const τ
    · exact continuous_snd
  have hcont := continuous_topIntegral_pow_sum (by omega : 2 * n + 2 = (n + 1) * 2)
    b A c hc B
  have he (z : ℝ × ℝ) : ∑ i, c i z • A i =
      (1 - z.1 / τ) • A₀ + (z.1 / τ) • A₁ + z.2 • B := by
    simp [A, c, Fin.sum_univ_succ, add_assoc]
  simp_rw [he] at hcont
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro t ht ε hε φ
  have hclosed : exteriorDerivative
      ((1 - t / τ) • A₀ + (t / τ) • A₁ + ε • B) = 0 := by
    rw [exteriorDerivative_add, exteriorDerivative_add, exteriorDerivative_smul,
      exteriorDerivative_smul, exteriorDerivative_smul, hA₀, hA₁, hB,
      smul_zero, smul_zero, smul_zero, zero_add, zero_add]
  rw [reference_mass_add_ddC b B _ hB hclosed φ, comm_two B, castForm_castForm]
  have hbnd := hC (t, ε) (show (t, ε) ∈ Icc 0 τ ×ˢ Icc (0 : ℝ) 1 from ⟨ht, hε⟩)
  exact (show |topIntegral b (castForm (by omega)
    (wedge (formWedgePow ((1 - t / τ) • A₀ + (t / τ) • A₁ + ε • B) n) B))| ≤ C
      by simpa only [Real.norm_eq_abs] using hbnd).trans (by linarith [le_max_left C 0])

end ComplexManifold.AffineBackgroundMass
