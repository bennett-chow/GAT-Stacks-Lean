/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.BadScales
import Mathlib.Order.Interval.Finset.Nat

/-! # Finding a good annular scale in a prescribed dyadic window -/

noncomputable section
open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure VolumeScales

/-- A finite exceptional set of size at most N misses a point in every block of N+1 indices. -/
theorem exists_index_outside_of_encard_le {S : Set ℕ} {N : ℕ} (hS : S.encard ≤ N) (J : ℕ) :
    ∃ i : ℕ, J ≤ i ∧ i ≤ J+N ∧ i ∉ S := by
  by_contra! h
  have H : (Finset.Icc J (J+N) : Set ℕ) ⊆ S := fun i hi =>
    h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have h' := (encard_mono H).trans hS
  rw [encard_coe_eq_coe_finsetCard,Nat.card_Icc] at h'
  have h'' : J+N+1-J ≤ N := by exact_mod_cast h'
  omega

/-- The oscillation on the four-step volume-ratio window. The model curvature parameter
k and the tolerance used to test this oscillation can be chosen independently. -/
def annularVolumeDrop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (k : ℝ) (x : M) (r : ℝ) :=
  |logVolumeRatio g k x (4*r) - logVolumeRatio g k x (r/4)|

def annularWindowLength (v η : ℝ) : ℕ :=
  2 + ⌊4 * Real.log (euclideanUnitBallVolume 4 * 3^4 * Real.exp 9 / v) / η⌋₊

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- From the original lower Ricci bound and noncollapse, every prescribed dyadic
interval of uniform length contains a good scale at every center of the double ball. -/
theorem exists_good_volume_scale_in_window (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : Module.finrank ℝ E = 4) {v η : ℝ}
    (hv : 0 < v) (hη : 0 < η) (hRic : RicciBoundedBelow g (-3)) (p : M)
    (hvol : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    {x : M} (hx : x ∈ riemannianBallOf g p 2) (J : ℕ) :
    ∃ i : ℕ, J ≤ i ∧ i ≤ J + annularWindowLength v η ∧
      annularVolumeDrop g 1 x (dyadicRadius i) < η := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := {i : ℕ | η ≤ annularVolumeDrop g 1 x (dyadicRadius i)}
  have hκ : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)) := by
    convert hRic using 1
    norm_num [hn]
  have hbound : S.encard ≤ annularWindowLength v η := by
    apply encard_dyadic_bad_scales_le _ (logVolumeRatio_monotoneOn g hg zero_le_one hκ x)
      (fun _ hr => logVolumeRatio_nonneg g hg zero_le_one hκ x hr) _ hη
    simpa only [Real.sqrt_one,one_mul] using logVolumeRatio_one_le g hg hn zero_le_one le_rfl
      hv (by simpa using hRic) p hvol hx
  obtain ⟨i,hi,hj,hgood⟩ := exists_index_outside_of_encard_le hbound J
  exact ⟨i,hi,hj,lt_of_not_ge hgood⟩

end DifferentialGeometry.FourManifold
