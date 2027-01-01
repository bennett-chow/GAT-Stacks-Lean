/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatTools
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Bounded heat flows are pointwise limits of smooth compact initial evolutions

At an earlier interior time the metric-flow Gaussian estimate makes the
slice values continuous. A fixed constant makes uniformly bounded compact
smooth approximants nonnegative. Their actual evolutions converge at
every point of every later slice with the same sequence of initial data.
-/
noncomputable section
open Filter Set Function MeasureTheory Manifold Bamler
open scoped Topology ContDiff Manifold ENNReal
namespace BryantBlueprint.SphericalEnd
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private theorem exists_shifted_smooth_compact_approx (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] (f : M → ℝ) (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    ∃ φ : ℕ → C^∞⟮I, M; ℝ⟯, (∀ n, HasCompactSupport (φ n : M → ℝ)) ∧
      (∀ n x, φ n x ∈ Icc 0 (2 * (B + 1))) ∧
      ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (f x + (B + 1))) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hex (n : ℕ) : ∃ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (χ : M → ℝ) ∧
      EqOn (χ : M → ℝ) 1 (compactCovering M n) ∧ ∀ x, χ x ∈ Icc 0 1 := by
    obtain ⟨L,hL,hKL,_⟩ := exists_compact_between (isCompact_compactCovering M n) isOpen_univ
      (subset_univ _)
    obtain ⟨χ,hzero,hone,h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I
      isOpen_interior.isClosed_compl (isCompact_compactCovering M n).isClosed
      (disjoint_left.mpr fun _ hx hxK => hx (hKL hxK))
    exact ⟨χ,HasCompactSupport.intro' hL hL.isClosed
      (fun _ hx => hzero (fun h => hx (interior_subset h))),hone,h01⟩
  choose χ hχ he h01 using hex
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) := hf.exists_contMDiff_approx I (⊤ : ℕ∞) (ε := fun _ => ε n)
    continuous_const (fun _ => by dsimp [ε]; positivity)
  choose ψ hψ _ using ha
  let φ := fun n => χ n * (ψ n + ContMDiffMap.const (B + 1))
  have hclose (n : ℕ) (x : M) : |ψ n x - f x| ≤ ε n := by
    simpa only [Real.dist_eq] using (hψ n x).le
  have hε (n : ℕ) : ε n ≤ 1 := by
    change 1 / ((n : ℝ) + 1) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    simp
  refine ⟨φ,fun n => (hχ n).mul_right,?_,?_⟩
  · intro n x
    have h := abs_le.mp ((hclose n x).trans (hε n))
    have hb := abs_le.mp (hB x)
    have hn : 0 ≤ ψ n x + (B+1) := by linarith only [h.1,hb.1]
    change χ n x * (ψ n x + (B+1)) ∈ Icc 0 _
    exact ⟨mul_nonneg (h01 n x).1 hn,
      (mul_le_of_le_one_left hn (h01 n x).2).trans (by linarith only [h.2,hb.2])⟩
  · intro x
    have ht : Tendsto (fun n => ψ n x) atTop (𝓝 (f x)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => hclose n x) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨N,hN⟩ := exists_mem_compactCovering x
    apply (ht.add tendsto_const_nhds).congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    change ψ n x + (B+1) = χ n x * (ψ n x + (B+1))
    rw [he n (compactCovering_subset M hn hN)]
    simp

/-- On a left-open actual time interval, every uniformly bounded heat
flow is a pointwise limit of evolutions to which the source presentation
directly applies. The same test works at all later times and all points. -/
theorem exists_forward_compact_tests {J D : Set ℝ} {G : MetricFlow.{v} J}
    (e : SliceCoordinates M G) (hD : D ⊆ J) (u : (G.restrict hD).HeatFlow)
    (hle : ∀ s ∈ D, ∃ r ∈ D, r < s) (B : ℝ) (hb : ∀ t y, |u.value t y| ≤ B)
    (s : D) :
    ∃ φ : ℕ → C^∞⟮I, M; ℝ⟯, (∀ n, HasCompactSupport (φ n : M → ℝ)) ∧
      (∀ n x, φ n x ∈ Icc 0 (2 * (B + 1))) ∧
      ∀ (t : D) (_ : s ≤ t) (x : M), Tendsto (fun n =>
        kernelEvolutionIn e ⟨s,hD s.property⟩ (φ n) t x) atTop
          (𝓝 (u.value t (e ⟨t,hD t.property⟩ x) + (B + 1))) := by
  obtain ⟨r,hr,hrs⟩ := hle s s.property
  obtain ⟨K,hK⟩ := u.exists_lipschitzWith_of_abs_le (G.restrict hD)
    ⟨r,hr⟩ s hrs (hb ⟨r,hr⟩)
  let a : J := ⟨s,hD s.property⟩
  let f₀ := u.value s ∘ e a
  obtain ⟨φ,hφ,hrange,hp⟩ := exists_shifted_smooth_compact_approx I f₀
    (hK.continuous.comp (e a).continuous) (fun y => hb s _)
  refine ⟨φ,hφ,hrange,?_⟩
  intro t hst x
  let b : J := ⟨t,hD t.property⟩
  let ν := G.kernel a b hst (e b x)
  have ht := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n y => φ n ((e a).symm y)) (f := fun y => f₀ ((e a).symm y) + (B+1))
    (fun _ => 2*(B+1))
    (fun n => ((φ n).contMDiff.continuous.comp (e a).symm.continuous).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hrange n _).1]
      exact (hrange n _).2)
    (.of_forall fun y => hp _)
  have he (n : ℕ) : kernelEvolutionIn e a (φ n) t x = ∫ y, φ n ((e a).symm y) ∂ν := by
    rw [kernelEvolutionIn,dite_eq_left ⟨hD t.property,hst⟩]
  have hf (y) : f₀ ((e a).symm y) = u.value s y := by
    exact congrArg (u.value s) ((e a).apply_symm_apply y)
  simp_rw [hf] at ht
  have hi : Integrable (fun y : G.Slice a => u.value s y) ν := u.integrable s t hst (e b x)
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (G.kernel a b hst (e b x)))
  have heq : (∫ y, u.value s y ∂ν) = u.value t (e b x) := (u.reproduction s t hst _).symm
  rw [integral_add hi (integrable_const _),integral_const,
    probReal_univ,smul_eq_mul,one_mul,heq] at ht
  change Tendsto (fun n => kernelEvolutionIn e a (φ n) t x) atTop _
  exact ht.congr (fun n => (he n).symm)

end BryantBlueprint.SphericalEnd
