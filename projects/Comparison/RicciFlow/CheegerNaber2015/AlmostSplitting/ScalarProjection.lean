/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.InteriorScalarLevels
import RicciFlow.CheegerNaber2015.AlmostSplitting.RadialGradient

/-!
# Near-minimizing projections onto a genuine centered scalar level

On the whole closed radius-R ball the projection lands in the actual
centered level of the original radius-2R splitting map. It fixes that level
and realizes its coordinate displacement up to any prescribed tolerance.
-/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A splitting map on the original B_{2R}(p) gives, for each single
component, a projection on the entire closed B_R(p) to its exact base level
with uniform calibration error. In rank one this is the actual target fiber
in Lemma 1.21(1), after translation to u(p)=0. -/
theorem exists_pos_scalar_fiber_projection_tolerance
    (n : ℕ) (hn : 0 < n) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * δ) →
      ∀ {k : ℕ} {u : Fin k → M → ℝ}, IsComponentSplittingOnBall g u p (2 * R) δ →
      ∀ j : Fin k, ∃ π : riemannianClosedBallOf g p R →
          {z : M // z ∈ riemannianBallOf g p (2 * R) ∧ u j z = u j p},
        (∀ x, u j x.val = u j p → (π x).val = x.val) ∧
        ∀ x, (riemannianEDistOf g x.val (π x).val).toReal ≤ R ∧
          |(riemannianEDistOf g x.val (π x).val).toReal - abs (u j x.val - u j p)| ≤ ε := by
  let η := min (R / 2) (ε / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηR : η ≤ R / 2 := min_le_left ..
  have hηε : η ≤ ε / 4 := min_le_right ..
  obtain ⟨τ, hτ, hτ1, hlev⟩ := exists_pos_interior_scalar_level_tolerance.{u} n hn hR
    (by linarith : 0 ≤ R - η) (by linarith : R + (R - η) < 2 * R) (by positivity : 0 < η / 4)
  let δ := min τ (ε / (R + 1))
  have hd : 0 < δ := lt_min hτ (div_pos hε (by positivity))
  have hdτ : δ ≤ τ := min_le_left ..
  have hd1 : δ ≤ 1 := hdτ.trans hτ1
  have hdR : δ * R ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < R + 1)).mp
      (show δ ≤ ε / (R + 1) from min_le_right ..)
    nlinarith
  refine ⟨δ, hd, hd1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k u hu j
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hweak : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) := by
    intro z v
    have hv : 0 ≤ g.inner z v v := by
      rcases eq_or_ne v 0 with rfl | h
      · simp
      · exact (g.pos z v h).le
    exact (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (n - 1)]) hv).trans
      (hRic z v)
  have hinc : riemannianClosedBallOf g p R ⊆ riemannianBallOf g p (2 * R) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le).mpr (by linarith))
  have hp : p ∈ riemannianBallOf g p (2 * R) := by
    change riemannianEDistOf g p p < _
    rw [riemannianEDistOf_self, ENNReal.ofReal_pos]
    positivity
  have hC : 0 ≤ 1 + δ := by positivity
  have hrad (x : M) (hx : x ∈ riemannianClosedBallOf g p R) :=
    abs_sub_le_radial_dist_mul_of_gradient_bound g hg p hC ((hu.smooth j).of_le (by simp))
      (hu.gradient j) (hinc hx)
  have hxDist (x : M) (hx : x ∈ riemannianClosedBallOf g p R) :
      (riemannianEDistOf g x p).toReal ≤ R := by
    rw [riemannianEDistOf_comm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hR.le)
  classical
  have hex (x : riemannianClosedBallOf g p R) :
      ∃ z : {z : M // z ∈ riemannianBallOf g p (2 * R) ∧ u j z = u j p},
        (u j x.val = u j p → z.val = x.val) ∧ (riemannianEDistOf g x.val z.val).toReal ≤ R ∧
        |(riemannianEDistOf g x.val z.val).toReal - abs (u j x.val - u j p)| ≤ ε := by
    by_cases hsame : u j x.val = u j p
    · exact ⟨⟨x.val, hinc x.property, hsame⟩, fun _ => rfl,
        by simpa [riemannianEDistOf_self] using hR.le,
        by simpa [hsame, riemannianEDistOf_self] using hε.le⟩
    by_cases hbig : R - η ≤ |u j x.val - u j p|
    · have hdpx := hxDist x.val x.property
      have hval := hrad x.val x.property
      rw [riemannianEDistOf_comm] at hval
      refine ⟨⟨p, hp, rfl⟩, fun h => (hsame h).elim, hdpx, abs_le.mpr ⟨?_, ?_⟩⟩
      · nlinarith [mul_le_mul_of_nonneg_left hdpx hd.le]
      · linarith
    have hb : |u j p - u j x.val| ≤ R - η := by rw [abs_sub_comm]; exact (not_le.mp hbig).le
    obtain ⟨z, hz, hlevel, hdz⟩ :=
      hlev M g hg p hweak (hu.mono hdτ) j x.val x.property (u j p) hb
    rw [abs_sub_comm (u j p)] at hdz
    have hdzR : (riemannianEDistOf g x.val z).toReal < R := by linarith [(not_le.mp hbig)]
    have hzx : z ∈ riemannianBallOf g x.val R :=
      (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g x.val z)).mpr hdzR
    have hsub := riemannianBallOf_subset_double_of_mem_closedBall hR.le x.property
    have hf := abs_sub_le_radial_dist_mul_of_gradient_bound g hg x.val hC
      (((hu.smooth j).mono hsub).of_le (by simp)) (fun w hw => hu.gradient j w (hsub hw)) hzx
    rw [hlevel, abs_sub_comm] at hf
    refine ⟨⟨z, hz, hlevel⟩, fun h => (hsame h).elim, hdzR.le, abs_le.mpr ⟨?_, ?_⟩⟩
    · nlinarith [mul_le_mul_of_nonneg_left hdzR.le hd.le]
    · linarith
  choose π hfix hbound hcal using hex
  exact ⟨π, hfix, fun x => ⟨hbound x, hcal x⟩⟩

end DifferentialGeometry
