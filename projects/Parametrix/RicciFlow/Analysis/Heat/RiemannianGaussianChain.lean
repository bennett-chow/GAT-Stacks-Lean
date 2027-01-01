/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.GaussianMass

/-! # The original geometric Gaussian chain contract with one fixed width loss -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Bundle Manifold
open scoped ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
namespace HeatKernel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual finite product of reference-distance Gaussians, with the two
endpoints inserted into the original tuple of intermediate vertices. -/
def riemannianGaussianChainProduct (q : SmoothRiemannianMetric I M)
    (n : ℕ) (h : ℕ → ℝ) (c : ℝ) (x y : M) (v : Fin n → M) : ℝ :=
  let z : Fin (n + 2) → M := Fin.cons x (Fin.snoc v y)
  ∏ i : Fin (n + 1), riemannianGaussian q c (h i.val) (z i.castSucc) (z i.succ)

/-- The compact actual geometry produces A before every chain length, time
increment, choice of intermediate volume slices, and pair of endpoints. The
width doubles only once, and the real chain is genuinely Bochner integrable. -/
theorem exists_uniform_riemannian_gaussian_chain_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M)
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ A ≥ 1,
      (∀ t ∈ J, ∀ h : ℝ, 0 < h → h ≤ T → ∀ p : M,
        (∫⁻ x, ENNReal.ofReal (riemannianGaussian q (2 * c) h p x)
          ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ ENNReal.ofReal A ∧
        (∫⁻ x, ENNReal.ofReal (riemannianGaussian q (2 * c) h x p)
          ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ ENNReal.ofReal A) ∧
      ∀ n : ℕ, ∀ h : ℕ → ℝ, (∀ i ≤ n, 0 < h i) →
        (∑ i : Fin (n + 1), h i.val) ≤ T →
        ∀ r : ℕ → ℝ, (∀ i, 0 < i → i ≤ n → r i ∈ J) → ∀ x y : M,
          Integrable (riemannianGaussianChainProduct q n h c x y)
            (Measure.pi (fun i : Fin n =>
              riemannianVolumeMeasure (I := I) (M := M) (g (r (i.val + 1))))) ∧
          (∫ v : Fin n → M, riemannianGaussianChainProduct q n h c x y v
            ∂Measure.pi (fun i : Fin n =>
              riemannianVolumeMeasure (I := I) (M := M) (g (r (i.val + 1))))) ≤
            A ^ n * (n + 1 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
              riemannianGaussian q (2 * c) (∑ i : Fin (n + 1), h i.val) x y := by
  obtain ⟨A, hA, hmass⟩ := hg.exists_uniform_gaussian_mass_bound hJ q
    (show 0 < 2 * c by positivity) hT
  refine ⟨A, hA, hmass, fun n h hh hsum r hr x y => ?_⟩
  let : PseudoMetricSpace M := q.toPseudoMetricSpace
  let μ : ℕ → Measure M := fun i => riemannianVolumeMeasure (I := I) (M := M) (g (r i))
  let : ∀ i, IsFiniteMeasure (μ i) := fun i =>
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (r i))
  have hiT (i : ℕ) (hi : i ≤ n) : h i ≤ T := by
    have hs : h i ≤ ∑ j : Fin (n + 1), h j.val :=
      Finset.single_le_sum (fun j _ => (hh j.val (Nat.le_of_lt_succ j.isLt)).le)
        (Finset.mem_univ (⟨i, Nat.lt_succ_iff.mpr hi⟩ : Fin (n + 1)))
    exact hs.trans hsum
  have hrow (i : ℕ) (hi : i < n) (p : M) :
      (∫⁻ z, ENNReal.ofReal (metricGaussian ((Module.finrank ℝ E : ℝ) / 2)
        (2 * c) (h i) p z) ∂μ (i + 1)) ≤ ENNReal.ofReal A :=
    (hmass (r (i + 1)) (hr (i + 1) (Nat.succ_pos _) (Nat.succ_le_iff.mpr hi))
      (h i) (hh i hi.le) (hiT i hi.le) p).1
  have hcol (i : ℕ) (hi0 : 0 < i) (hi : i ≤ n) (p : M) :
      (∫⁻ z, ENNReal.ofReal (metricGaussian ((Module.finrank ℝ E : ℝ) / 2)
        (2 * c) (h i) z p) ∂μ i) ≤ ENNReal.ofReal A :=
    (hmass (r i) (hr i hi0 hi) (h i) (hh i hi) (hiT i hi) p).2
  exact integrable_metricGaussianChainProduct_and_integral_le μ n h hh
    (by positivity) hc (zero_le_one.trans hA) hrow hcol x y

end HeatKernel
