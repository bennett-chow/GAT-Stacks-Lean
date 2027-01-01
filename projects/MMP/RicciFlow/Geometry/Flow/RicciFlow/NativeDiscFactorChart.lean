/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartTensors

/-! # From divisor components to a regular chart -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- An inverse coordinate chart at p with the individual squared
section norms in normal crossings form. Only active components need
distinct axes. The rank test uses the ambient form. -/
def nativeDiscFactorData {ι : Type*} (r : M → ι → ℝ) (Θ : Form E M 2)
    (n : ℕ) (p : M) : Prop :=
  ∃ (χ : OpenPartialHomeomorph M (Model (n + 2))) (a : ℝ), (0 < a) ∧
    p ∈ χ.source ∧ χ p = 0 ∧ Metric.ball 0 (2 * a) ⊆ χ.target ∧
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source ∧
    ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ χ.symm χ.target ∧
    ∃ (I : Finset ι) (j : ι → Fin (n + 2)) (u : ι → Model (n + 2) → ℝ),
      Set.InjOn j (I : Set ι) ∧
      (∀ i, ContDiffOn ℝ ∞ (u i) (Metric.ball 0 (2 * a))) ∧
      (∀ i, ∀ x ∈ Metric.ball 0 (2 * a), 0 < u i x) ∧
      (∀ i ∈ I, ∀ x ∈ Metric.ball 0 (2 * a),
        r (χ.symm x) i = u i x * ‖coord n (j i) x‖ ^ 2) ∧
      (∀ i ∉ I, ∀ x ∈ Metric.ball 0 (2 * a), r (χ.symm x) i = u i x) ∧
      ∀ i ∈ I, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * a), coordinate n x = 0 →
        (RankMass.complexGram (tangentBilinear
          (swappedField (nativeDiscChartField Θ χ.symm) (j i) x))).rank ≤ n

/-- Construct a regular covering patch and its exact logarithm
from one chart at an arbitrary center, possibly on the divisor. -/
def nativeDiscFactorChartContract (Ω : TopologicalSpace.Opens M) : Prop :=
  ∀ {ι : Type*} [Fintype ι] (r : M → ι → ℝ), (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    ∀ (Θ : Form E M 2) (n : ℕ) (p : M), nativeDiscFactorData r Θ n p →
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
    ∃ a : ℝ, (0 < a) ∧
    let U : TopologicalSpace.Opens (Model (n + 2)) := ⟨Metric.ball 0 (2 * a), Metric.isOpen_ball⟩
    ∃ (ψ : Model (n + 2) → M) (s : Finset (Fin (n + 2))) (q : Model (n + 2) → ℝ),
      ContMDiffOn 𝓘(ℝ, Model (n + 2)) II ∞ ψ U ∧
      (∀ x ∈ (U : Set (Model (n + 2))),
        MDifferentiableAt 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ψ x ∧
          Function.Injective (mfderiv 𝓘(ℝ, Model (n + 2)) II ψ x)) ∧
      ContDiffOn ℝ ∞ q U ∧ (∀ x ∈ (U : Set (Model (n + 2))), 0 < q x) ∧
      (∀ i ∈ s, ∀ x ∈ Metric.ball (0 : Model (n + 2)) (2 * a), coordinate n x = 0 →
        (RankMass.complexGram
          (tangentBilinear (swappedField (nativeDiscChartField Θ ψ) i x))).rank ≤ n) ∧
      (∀ x ∈ (U : Set (Model (n + 2))), (∀ i ∈ s, coord n i x ≠ 0) →
        ψ x ∈ Ω ∧ (∏ i, r (ψ x) i) = q x * ∏ i ∈ s, ‖coord n i x‖ ^ 2) ∧
      ∀ y : Ω, (y : M) ∈ O → ∃ x ∈ Metric.closedBall (0 : Model (n + 2)) a,
        (∀ i ∈ s, coord n i x ≠ 0) ∧ ψ x = (y : M)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma inverse_axes {d : ℕ} (χ : OpenPartialHomeomorph M (Model d))
    (h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model d) ∞ χ χ.source)
    (h' : ContMDiffOn 𝓘(ℂ, Model d) 𝓘(ℂ, E) ∞ χ.symm χ.target)
    (x : Model d) (hx : x ∈ χ.target) :
    ContMDiffAt 𝓘(ℝ, Model d) II ∞ χ.symm x ∧
      MDifferentiableAt 𝓘(ℂ, Model d) 𝓘(ℂ, E) χ.symm x ∧
      Function.Injective (mfderiv 𝓘(ℝ, Model d) II χ.symm x) := by
  have he := h'.contMDiffAt (χ.open_target.mem_nhds hx)
  refine ⟨?_, he.mdifferentiableAt (by simp), ?_⟩
  · rw [contMDiffAt_iff] at he ⊢
    refine ⟨he.1, ?_⟩
    simpa only [mfld_simps] using he.2.restrict_scalars ℝ
  have hd : χ.MDifferentiable II 𝓘(ℝ, Model d) := by
    constructor
    · intro p hp
      exact (ComplexManifold.mdifferentiableAt_real_of_complex
        ((h.contMDiffAt (χ.open_source.mem_nhds hp)).mdifferentiableAt
          (by simp))).mdifferentiableWithinAt
    intro y hy
    exact (ComplexManifold.mdifferentiableAt_real_of_complex
      ((h'.contMDiffAt (χ.open_target.mem_nhds hy)).mdifferentiableAt
        (by simp))).mdifferentiableWithinAt
  intro v w hv
  have heq := congrArg (mfderiv II 𝓘(ℝ, Model d) χ (χ.symm x)) hv
  change ((mfderiv II 𝓘(ℝ, Model d) χ (χ.symm x)).comp
    (mfderiv 𝓘(ℝ, Model d) II χ.symm x)) v = ((mfderiv II 𝓘(ℝ, Model d) χ (χ.symm x)).comp
    (mfderiv 𝓘(ℝ, Model d) II χ.symm x)) w at heq
  rw [hd.comp_symm_deriv hx] at heq
  exact heq

private lemma prod_axes {ι : Type*} [Fintype ι] {d : ℕ}
    (I : Finset ι) (j : ι → Fin d) (hj : Set.InjOn j (I : Set ι))
    (r u : ι → ℝ) (v : Fin d → ℝ)
    (hon : ∀ i ∈ I, r i = u i * v (j i)) (hoff : ∀ i ∉ I, r i = u i) :
    (∏ i, r i) = (∏ i, u i) * ∏ k ∈ I.image j, v k := by
  classical
  rw [Finset.prod_image hj]
  have h (i : ι) : r i = u i * if i ∈ I then v (j i) else 1 := by
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, hon i hi]
    rw [ite_eq_right hi, mul_one, hoff i hi]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq]

omit [FiniteDimensional ℂ E] in
/-- The chart inverse parametrizes exactly the regular part of
a neighborhood, with the product of all smooth factors retained. -/
theorem native_disc_factor_chart (Ω : TopologicalSpace.Opens M) :
    nativeDiscFactorChartContract (E := E) Ω := by
  intro ι _ r ho Θ n p hp
  obtain ⟨χ, a, ha, hpχ, hzero, hb, hc, hd, I, j, u, hj, hu, hpos, hon, hoff, hr⟩ := hp
  let O := χ.source ∩ χ ⁻¹' Metric.ball 0 a
  let q := fun x => ∏ i, u i x
  let s := I.image j
  have he (x) (hx : x ∈ Metric.ball (0 : Model (n + 2)) (2 * a)) :
      (∏ i, r (χ.symm x) i) = q x * ∏ k ∈ s, ‖coord n k x‖ ^ 2 :=
    prod_axes I j hj _ (fun i => u i x) (fun k => ‖coord n k x‖ ^ 2)
      (fun i hi => hon i hi x hx) (fun i hi => hoff i hi x hx)
  have hq (x) (hx : x ∈ Metric.ball (0 : Model (n + 2)) (2 * a)) : 0 < q x :=
    Finset.prod_pos fun i _ => hpos i x hx
  have hmem : χ p ∈ Metric.ball 0 a := by rw [hzero]; exact Metric.mem_ball_self ha
  refine ⟨O, χ.isOpen_inter_preimage Metric.isOpen_ball, ⟨hpχ, hmem⟩, a, ha, χ.symm, s, q,
    ?_, ?_, contDiffOn_prod (f := u) (fun i _ => hu i), hq, ?_, ?_, ?_⟩
  · exact fun x hx => (inverse_axes χ hc hd x (hb hx)).1.contMDiffWithinAt
  · exact fun x hx => (inverse_axes χ hc hd x (hb hx)).2
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact hr i hi
  · intro x hx hs
    refine ⟨(ho _).mpr ?_, he x hx⟩
    rw [he x hx]
    exact mul_pos (hq x hx) (Finset.prod_pos fun k hk =>
      pow_pos (norm_pos_iff.mpr (hs k hk)) 2)
  intro y hy
  have hy' : χ (y : M) ∈ Metric.ball 0 a := hy.2
  have hy'' := Metric.ball_subset_ball (show a ≤ 2 * a by linarith) hy'
  have hχ := χ.left_inv hy.1
  refine ⟨χ y, Metric.ball_subset_closedBall hy', ?_, hχ⟩
  intro k hk hk0
  have hprod := (ho y).mp y.property
  have hz : (∏ i ∈ s, ‖coord n i (χ y)‖ ^ 2) = 0 :=
    Finset.prod_eq_zero hk (by simp [hk0])
  have he' := he (χ y) hy''
  rw [hχ, hz, mul_zero] at he'
  exact hprod.ne' he'

end DifferentialGeometry.PDE.RicciFlow
end
