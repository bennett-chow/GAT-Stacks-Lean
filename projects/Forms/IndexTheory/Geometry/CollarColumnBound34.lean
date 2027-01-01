import IndexTheory.Geometry.CollarColumnSlab
import IndexTheory.Analysis.HeatDiagonalPairDensity3

/-!
# The collar column bound with exponent three quarters

The sharp boundary heat-diagonal bound gives the column bound of the carried-over cylinder kernel
with exponent `3/4`, with no remaining hypothesis.
-/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace Collar

section ColumnUnconditional

open SpectralEta

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)

/-- **The heat-diagonal bound holds with `γ = 3/2`** (QSP's sharp diagonal bound for `B²`). -/
theorem exists_heatDiagonalBound_three_halves : ∃ D : ℝ, 0 ≤ D ∧ HeatDiagonalBound h oY D (3 / 2) := by
  obtain ⟨D, hD, hb⟩ := HeatDiag.exists_evenSig_pairDensity_le3 h oY
  exact ⟨D, hD, hb⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The collar column bound `(P2w)` with `β = 3/4`, unconditionally.** For the neck isometric on
an open `V ⊇ Y × [-b, 0]` inside its source and a weight `|Φ| ≤ 1` supported in `c(Y × [-b, 0])`,
`∫_M |Φ(x′)| ‖K̃_t(x, x′)‖ dx′ ≤ A t^{-3/4}` for collar points `x` and `0 < t ≤ 1`. -/
theorem exists_integral_cylKernel4_le_three_quarters
    (V : TopologicalSpace.Opens (Y × ℝ)) (hV : (V : Set (Y × ℝ)) ⊆ c.source)
    (hiso : ∀ p ∈ (V : Set (Y × ℝ)), ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p w) = (productMetric h).inner p v w)
    {b : ℝ} (hb : (univ : Set Y) ×ˢ Icc (-b) 0 ⊆ V) (Φ : M → ℝ) (hΦ1 : ∀ x, |Φ x| ≤ 1)
    (hΦs : ∀ x, Φ x ≠ 0 → x ∈ c '' ((univ : Set Y) ×ˢ Icc (-b) 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ c '' ((univ : Set Y) ×ˢ Icc (-b) 0),
      ∫ x', |Φ x'| * ‖cylKernel4 WY WM h oY c c.symm t x x'‖
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EM)) (M := M) g ≤ A * t ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨D, hD, hdiag⟩ := exists_heatDiagonalBound_three_halves h oY
  obtain ⟨A, hA, hcol⟩ := exists_integral_cylKernel4_le WY WM h oY g c hD hdiag V hV hiso hb Φ hΦ1 hΦs
  refine ⟨A, hA, fun t ht ht1 x hx => (hcol t ht ht1 x hx).trans_eq ?_⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
  norm_num

end ColumnUnconditional

end Collar

end IndexTheory
