/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Window
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBallCover

/-! # A uniformly finite cover by balls at good four-dimensional volume scales -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure VolumeScales

/-- A uniform mesh strictly smaller than all radii selected in the window. -/
def goodCoverMesh (v η : ℝ) (J : ℕ) := dyadicRadius (J+annularWindowLength v η) / 2

def goodCoverCount (v η : ℝ) (J : ℕ) : ℕ :=
  let r := goodCoverMesh v η J
  ⌈(hyperbolicRadialVolume 1 3 (1+r) / hyperbolicRadialVolume 1 3 (r/3))^2⌉₊

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform original-manifold cover for (8.80)–(8.83). Each assigned dyadic radius tests
the actual volume ratio at its own center. The starting index can be arbitrarily large. -/
theorem exists_good_scale_cover (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : Module.finrank ℝ E = 4) {v η : ℝ} (hv : 0 < v) (hη : 0 < η)
    (hRic : RicciBoundedBelow g (-3)) (p : M)
    (hvol : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1)) (J : ℕ) :
    ∃ (T : Finset M) (i : M → ℕ), T.card ≤ goodCoverCount v η J ∧
      (T : Set M) ⊆ riemannianClosedBallOf g p 1 ∧
      (∀ x ∈ T, J ≤ i x ∧ i x ≤ J+annularWindowLength v η ∧
        annularVolumeDrop g 1 x (dyadicRadius (i x)) < η) ∧
      ∀ y ∈ riemannianClosedBallOf g p 1, ∃ x ∈ T,
        y ∈ riemannianBallOf g x (dyadicRadius (i x)) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let r := goodCoverMesh v η J
  have hr : 0 < r := half_pos (dyadicRadius_pos _)
  have hR : RicciBoundedBelow g (((Module.finrank ℝ E-1:ℕ):ℝ)*(-(1^2))) := by
    simpa [hn] using hRic
  obtain ⟨T,hT,hcov,hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower g hg
    zero_le_one zero_le_one hr hR p
  have hbound (x : M) (hx : x ∈ T) :
      ∃ i : ℕ, J ≤ i ∧ i ≤ J + annularWindowLength v η ∧
        annularVolumeDrop g 1 x (dyadicRadius i) < η := by
    have hx' := hT hx
    have hx2 : x ∈ riemannianBallOf g p 2 := (show riemannianEDistOf g p x ≤ ENNReal.ofReal 1
      from hx').trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<2)).mpr (by norm_num))
    exact exists_good_volume_scale_in_window g hg hn hv hη hRic p hvol hx2 J
  let i (x : M) := if hx : x ∈ T then (hbound x hx).choose else J
  have hi (x : M) (hx : x ∈ T) : J ≤ i x ∧ i x ≤ J+annularWindowLength v η ∧
      annularVolumeDrop g 1 x (dyadicRadius (i x)) < η := by
    simpa only [i,dite_eq_left hx] using (hbound x hx).choose_spec
  refine ⟨T,i,?_,hT,hi,?_⟩
  · let D := hyperbolicRadialVolume 1 3 (1+r) / hyperbolicRadialVolume 1 3 (r/3)
    have hD : 0 ≤ D := div_nonneg (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
      (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
    have hcard' : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal D ^ 2 := by simpa only [hn] using hcard
    rw [← ENNReal.ofReal_pow hD,← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard'
    exact_mod_cast hcard'.trans (Nat.le_ceil (D^2))
  · intro y hy
    obtain ⟨x,hx,hd⟩ := hcov y hy
    refine ⟨x,hx,?_⟩
    rw [riemannianEDistOf_comm] at hd
    apply hd.trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (dyadicRadius_pos _)).mpr
      ((half_lt_self (dyadicRadius_pos _)).trans_le (dyadicRadius_antitone (hi x hx).2.1))

end DifferentialGeometry.FourManifold
