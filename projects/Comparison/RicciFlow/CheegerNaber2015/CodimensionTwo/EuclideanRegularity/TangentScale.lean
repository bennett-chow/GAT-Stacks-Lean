import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.FiniteInputs
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedDiagonal

/-! A single original scale realizes one tangent approximation along the whole sequence. -/
noncomputable section
open Filter Set
open scoped Topology
namespace Metric

theorem HasOpenBallApproximation.mono_error {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {p : X} {q : Y} {R δ ε : ℝ}
    (h : HasOpenBallApproximation p q R δ) (hδε : δ ≤ ε) :
    HasOpenBallApproximation p q R ε := by
  obtain ⟨f, hb, hd, hden⟩ := h
  refine ⟨f, hb, fun a b => (hd a b).trans hδε, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hden y (ball_subset_ball (by linarith) hy)
  exact ⟨x, hx.trans hδε⟩

theorem HasOpenBallApproximation.comp {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {p : X} {q : Y} {z : Z} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε < R)
    (H : HasOpenBallApproximation p q (2 * R) ε) (K : HasOpenBallApproximation q z (2 * R) ε) :
    HasOpenBallApproximation p z R (4 * ε) := by
  obtain ⟨f, hf, hfd, hfden⟩ := H
  obtain ⟨g, hg, hgd, hgden⟩ := K
  obtain ⟨F, hF, hFd, hFden⟩ := exists_pointed_approximation_comp p q z R ε hR hε hεR f g
    (hf _ rfl) (hg _ rfl) hfd hgd hfden hgden
  exact ⟨F, fun x hx => (congrArg F (Subtype.ext hx)).trans hF, hFd, hFden⟩

/-- For any prescribed observation radius and accuracy and any fixed curvature
bound C, one *fixed* scaling factor a from the tangent sequence makes the original
sources close on this ball and also makes the rescaled curvature bound a²C small. -/
theorem TendstoPointedGromovHausdorff.exists_scale_eventually_approximate_tangent
    {M : ℕ → Type*} [dM : ∀ i, PseudoMetricSpace (M i)] {p : ∀ i, M i}
    {X : Type*} [dX : PseudoMetricSpace X] {x : X} {Y : Type*} [PseudoMetricSpace Y] {y : Y}
    (h : TendstoPointedGromovHausdorff M p x) (ht : IsTangentCone x y)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (C : ℝ) :
    ∃ (a : ℝ) (ha : 0 < a), a ≤ 1 ∧ a ^ 2 * C ≤ ε ∧ ∀ᶠ i in atTop,
      @HasOpenBallApproximation (M i) Y ((dM i).rescale a⁻¹ (inv_pos.mpr ha)) _
        (p i) y R ε := by
  obtain ⟨r, hr, hr0, hlim⟩ := ht
  let η := min (R / 2) (ε / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηR : η < R := (min_le_left _ _).trans_lt (by linarith)
  have hηε : 4 * η ≤ ε := by have hh := min_le_right (R / 2) (ε / 4); dsimp [η]; linarith
  have hcurv : Tendsto (fun i => r i ^ 2 * C) atTop (𝓝 0) := by
    simpa using (hr0.pow 2).mul_const C
  have he := @TendstoPointedGromovHausdorff.eventually_hasOpenBallApproximation (fun _ => X)
    (fun j => dX.rescale (r j)⁻¹ (inv_pos.mpr (hr j))) (fun _ => x) Y _ y hlim
    _ _ (mul_pos (by norm_num : (0 : ℝ) < 2) hR) hη
  obtain ⟨j, hE, hj1, hjC⟩ := (he.and ((hr0.eventually_lt_const zero_lt_one).and
    (hcurv.eventually_lt_const hε))).exists
  refine ⟨r j, hr j, hj1.le, hjC.le, ?_⟩
  have hs := @TendstoPointedGromovHausdorff.eventually_hasOpenBallApproximation M
    (fun i => (dM i).rescale (r j)⁻¹ (inv_pos.mpr (hr j))) p X
    (dX.rescale (r j)⁻¹ (inv_pos.mpr (hr j))) x (h.rescale (r j)⁻¹ (inv_pos.mpr (hr j)))
    _ _ (mul_pos (by norm_num : (0 : ℝ) < 2) hR) hη
  filter_upwards [hs] with i hi
  let : PseudoMetricSpace (M i) := (dM i).rescale (r j)⁻¹ (inv_pos.mpr (hr j))
  let : PseudoMetricSpace X := dX.rescale (r j)⁻¹ (inv_pos.mpr (hr j))
  exact (HasOpenBallApproximation.comp hR hη hηR hi hE).mono_error hηε

end Metric
