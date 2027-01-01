import RicciFlow.VolumeDichotomy.HorizontalCurvatureJets
import RicciFlow.VolumeDichotomy.SimpleTopLine
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LocalAllOrdersScaled

/-! # A positive curvature rescaling preserves the horizontal top line -/
noncomputable section
open Filter Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

theorem IsSimpleTopLine.pos_smul {A : Mat} {l : ℝ} {v : Fin 3 → ℝ}
    (h : IsSimpleTopLine A l v) {q : ℝ} (hq : 0 < q) :
    IsSimpleTopLine (q • A) (q*l) v := by
  refine ⟨h.nonzero, ?_, ?_⟩
  · rw [Matrix.smul_mulVec, h.eigen, smul_smul]
  · intro μ hμ y hy he
    have he' : A *ᵥ y = (μ/q) • y := by
      have hl := congrArg (fun z : Fin 3 → ℝ => q⁻¹ • z) he
      simpa [Matrix.smul_mulVec, smul_smul, hq.ne', div_eq_mul_inv, mul_comm] using hl
    obtain ⟨heq, hs⟩ := h.maximal_simple (μ/q) ((le_div_iff₀ hq).mpr (by linarith)) y hy he'
    exact ⟨by linarith [(div_eq_iff hq.ne').mp heq], hs⟩

theorem topLineProjection_pos_smul (A : Mat) {q : ℝ} (hq : 0 < q) :
    topLineProjection (q • A) = topLineProjection A := by
  classical
  by_cases h : ∃ l v, IsSimpleTopLine A l v
  · obtain ⟨l, v, he⟩ := h
    rw [(he.pos_smul hq).projection_eq, he.projection_eq]
  have h' : ¬ ∃ l v, IsSimpleTopLine (q • A) l v := by
    rintro ⟨l, v, hv⟩
    exact h ⟨_, v, by simpa [smul_smul, hq.ne'] using hv.pos_smul (inv_pos.mpr hq)⟩
  simp [topLineProjection, h, h']

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]


private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- Starting with a frame for qg, multiply each vector by √q to obtain the
corresponding frame for g. The unscaled sectional matrix is q times the scaled one. -/
theorem horizontalHodgeSectionalMatrix_unscale_frame (g : SmoothRiemannianMetric I M)
    (q : ℝ) (hq : 0 < q) (e : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) :
    horizontalHodgeSectionalMatrix g (fun i => Real.sqrt q • e i) x =
      q • horizontalHodgeSectionalMatrix (scaleMetric q hq g) e x := by
  ext i j
  let V : Fin 4 → TangentSpace I x :=
    ![e (horizontalHodgePair i).1 x, e (horizontalHodgePair i).2 x,
      e (horizontalHodgePair j).2 x, e (horizontalHodgePair j).1 x]
  have hvec : ![(Real.sqrt q • e (horizontalHodgePair i).1) x,
      (Real.sqrt q • e (horizontalHodgePair i).2) x,
      (Real.sqrt q • e (horizontalHodgePair j).2) x,
      (Real.sqrt q • e (horizontalHodgePair j).1) x] = fun k => Real.sqrt q • V k := by
    ext k
    fin_cases k <;> rfl
  change (metricRm04 g x) _ = q * (metricRm04 (scaleMetric q hq g) x) V
  rw [hvec, metricRm04_scaleMetric_smul]
  have hmul := (metricRm04 g x).map_smul_univ (fun _ : Fin 4 => Real.sqrt q) V
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hmul
  rw [hmul]
  change Real.sqrt q ^ 4 * _ = q * (q * _)
  have hfour : Real.sqrt q ^ 4 = q^2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hq.le]
  rw [hfour, sq, mul_assoc]
  rfl

end RicciFlow.VolumeDichotomy
