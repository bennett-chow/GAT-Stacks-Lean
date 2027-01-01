/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.GramNormalization
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Quantitative transitions between positive triangular CJN splittings
on buffered nested balls. The proof reuses the imported CN2015 comparison
with the unchanged absolute Gram tolerance. -/

noncomputable section
open Set Filter MeasureTheory Bundle Manifold Matrix Finset
open scoped ENNReal ProbabilityTheory Manifold ContDiff Matrix.Norms.Operator

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure

/-- Explicit dimensional constant from the imported triangular comparison. -/
def gramTransitionConstant (k : ℕ) : ℝ :=
  8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)

theorem gramTransitionConstant_nonneg (k : ℕ) : 0 ≤ gramTransitionConstant k := by
  unfold gramTransitionConstant
  positivity

theorem gramTransitionConstant_mono : Monotone gramTransitionConstant := by
  intro k n hkn
  have hk : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hp : (4 * (k : ℝ) + 2) ^ k ≤ (4 * (n : ℝ) + 2) ^ n := by
    calc
      _ ≤ (4 * (n : ℝ) + 2) ^ k := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkn
  unfold gramTransitionConstant
  gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual positive triangular splittings on nested balls compare in both
orders. The original smooth splitting supplies a compact buffer; the only
measure loss is the explicit relative-volume factor. -/
theorem IsHarmonicSplittingOnBall.norm_transitions_of_buffered_splittings
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r R R₀ δ ε D : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hrR : r ≤ R) (hRR₀ : R < R₀)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hBp : ∀ a, 0 < B a a)
    (hAu : IsHarmonicSplittingOnBall g (transformCoordinates A u) p r ε)
    (hBu : IsHarmonicSplittingOnBall g (transformCoordinates B u) p R ε)
    (hsmall : (k : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g p r)) :
    ‖A * B⁻¹ - 1‖ ≤ gramTransitionConstant k * (D * ε) ∧
      ‖B * A⁻¹ - 1‖ ≤ gramTransitionConstant k * (D * ε) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := riemannianClosedBallOf g p R
  have hU : IsOpen (riemannianBallOf g p R₀) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact p R
  have hKU : K ⊆ riemannianBallOf g p R₀ := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff h.radius_pos).mpr hRR₀)
  have hLK : riemannianBallOf g p R ⊆ K := fun x hx =>
    (show riemannianEDistOf g p x < ENNReal.ofReal R from hx).le
  have hLm : MeasurableSet (riemannianBallOf g p R) :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  exact linfty_norm_gradient_transitions_sub_one_le_of_contMDiffOn
    g u hU hK hKU hLK (riemannianBallOf_mono g p hrR) hLm
    (fun a => (h.smooth a).of_le (by simp)) hAu.mass_ne_zero hAu.tolerance_pos.le
    hsmall hmass hAt hBt hAp hBp
    (fun a b => (hAu.real_gram_bounds a b).2.le)
    (fun a b => (hBu.real_gram_bounds a b).2.le)

end CheegerJiangNaber
