import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.Sequence

/-! Failure of a uniform chart radius produces genuine finite shrinking radii. -/
noncomputable section
open Manifold Metric Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem exists_shrinking_harmonic_radii_of_not_uniform {n : ℕ} (M : ℕ → Type*)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i) (B : ℝ)
    (h : ¬ HasUniformEllipticHarmonicChartsOnBall g p B) :
    ∃ (σ : ℕ → ℕ) (q : ∀ i, M (σ i)) (a : ℕ → ℝ), StrictMono σ ∧ Tendsto a atTop (𝓝 0) ∧
      (∀ i, q i ∈ riemannianBallOf (g (σ i)) (p (σ i)) B) ∧
      ∀ i, ellipticHarmonicRadius (g (σ i)) (1 / 2) 2 (q i) = ENNReal.ofReal (a i) := by
  classical
  let r (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have hr1 (i : ℕ) : r i ≤ 1 := by
    dsimp [r]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hbad (j : ℕ) : ∃ᶠ i in atTop, ∃ q ∈ riemannianBallOf (g i) (p i) B,
      ¬ HasEllipticChart (g i) (1 / 2) 2 q (r j) := by
    have hh : ¬ ∀ᶠ i in atTop, ∀ q ∈ riemannianBallOf (g i) (p i) B,
        HasEllipticChart (g i) (1 / 2) 2 q (r j) := fun H => h ⟨r j, hr j, hr1 j, H⟩
    apply (not_eventually.mp hh).mono
    intro i hi
    obtain ⟨z, hz⟩ := not_forall.mp hi
    exact ⟨z, (not_imp.mp hz).1, (not_imp.mp hz).2⟩
  obtain ⟨σ, hσ, hq⟩ := extraction_forall_of_frequently hbad
  choose q hqB hfail using hq
  let t (i : ℕ) := ellipticHarmonicRadius (g (σ i)) (1 / 2) 2 (q i)
  have ht (i : ℕ) : t i ≤ ENNReal.ofReal (r i) :=
    le_of_not_gt fun hlt => hfail i (hasEllipticChart_of_lt_radius (hr i) hlt)
  have ha (i : ℕ) : (t i).toReal ≤ r i := by
    simpa only [ENNReal.toReal_ofReal (hr i).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht i)
  exact ⟨σ, q, fun i => (t i).toReal, hσ, squeeze_zero (fun _ => ENNReal.toReal_nonneg) ha
    tendsto_one_div_add_atTop_nhds_zero_nat, hqB, fun i =>
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht i))).symm⟩

end DifferentialGeometry
