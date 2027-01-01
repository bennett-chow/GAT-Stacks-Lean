/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.AnnularPoissonBuffer
import CheegerColdingNaber.Analysis.Elliptic.PoissonCutoff

/-! Dimension-only smooth cutoff bounds from the actual annular Poisson equation. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- Dimension-only forcing, radial margin and derivative constants produce an
actual smooth compact cutoff from a continuous annular Poisson solution. The
comparison barriers and transition buffer are derived, not supplied. Solvability
of the original annular Dirichlet problem remains a separate obligation. -/
theorem exists_uniform_cutoff_constants_for_annular_poisson :
    ∃ δ η G D : ℝ, 0 < δ ∧ 0 < η ∧ η < 1 / 4 ∧ 0 ≤ G ∧ 0 ≤ D ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M)
    (_ : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (k : M → ℝ) (_ : Continuous k)
    (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2})
    (_ : ∀ x, (riemannianEDistOf g o x).toReal ≤ 1 → k x = 1)
    (_ : ∀ x, 2 ≤ (riemannianEDistOf g o x).toReal → k x = 0)
    (_ : ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
      laplacian (LeviCivita g) g k x = δ),
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o (3 / 2) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o (1 + η)) ∧
      (∀ x, normGradSqFun g χ x ≤ G) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤ D) := by
  let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let A := 3 * m + 1
  let Φ := annularExponentialProfile A 2
  let δ₀ := A * Real.exp (-A * 2) / (Real.exp (-A) - Real.exp (-A * 2))
  obtain ⟨hδ₀, hΦ, _, hΦ1, _, _, _⟩ :=
    annular_exponential_profile_properties (m := m) (R := 2) (Nat.cast_nonneg _)
      (by norm_num)
  change 0 < δ₀ at hδ₀
  change ContDiff ℝ ∞ Φ at hΦ
  change Φ 1 = 1 at hΦ1
  let δ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hδupper : δ < δ₀ := half_lt_self hδ₀
  let C := 8 * m + 2
  let c := min (δ / (2 * C)) (1 / 2)
  have hC : 0 < C := by dsimp [C, m]; positivity
  have hc : 0 < c := lt_min (div_pos hδ (by positivity)) (by norm_num)
  let a := 1 - c / 8
  let b := (1 + a) / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hb1 : b < 1 := by dsimp [b, a]; linarith
  have ha : 1 - c / 4 < a := by dsimp [a]; linarith
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp
    (hΦ.continuous.continuousAt (x := 1)) (1 - b) (sub_pos.mpr hb1)
  let η := min (r / 2) (1 / 8)
  have hη : 0 < η := lt_min (half_pos hr) (by norm_num)
  have hη1 : η < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hb : b < Φ (1 + η) := by
    have hh := hclose (x := 1 + η) (by
      have hh : η < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη] using hh)
    rw [hΦ1, Real.dist_eq] at hh
    have hlow := (abs_lt.mp hh).1
    linarith
  let ρ := η / 8
  have hρ : 0 < ρ := div_pos hη (by norm_num)
  let F := CutoffProfile.derivBound
  have hF : 0 ≤ F := CutoffProfile.derivBound_nonneg
  let G₀ := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (ρ⁻¹ ^ 2 + 1)
  have hG₀ : 0 ≤ G₀ := by
    have hY := (chengYauEnergyConstant_pos (NeZero.pos (Module.finrank ℝ E))).le
    dsimp only [G₀]
    positivity
  let G := (F / (b - a)) ^ 2 * G₀
  let D := (F / (b - a)) * δ + (F / (b - a) ^ 2) * G₀
  have hG : 0 ≤ G := mul_nonneg (sq_nonneg _) hG₀
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨δ, η, G, D, hδ, hη, hη1, hG, hD, ?_⟩
  intro M _ _ _ _ _ _ g hg o hRic k hkc hks hk1 hk2 hklap
  let U := {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
  have hd : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hU : IsOpen U := isOpen_Ioo.preimage hd
  let K := riemannianClosedBallOf g o (3 / 2)
  let S := riemannianClosedBallOf g o (1 + η)
  have hK : IsCompact K := hg.closedEBall_isCompact o (3 / 2)
  obtain ⟨hbound, houter, hinner, hbuffer⟩ := annular_poisson_transition_buffer
    g hg o hRic hδ hη hη1 hδupper hab hb1 ha hb k hkc hks hk1 hk2 hklap
  have hRicU : ricciBoundedBelowOn g U
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x _ v
    simpa only [one_pow, mul_neg_one] using hRic x (mem_univ _) v
  obtain ⟨χ, hχ, hsupp, hχ01, hχS, hgrad, hlap⟩ :=
    exists_smooth_cutoff_of_buffered_poisson g hg hU hK hkc hks hab hρ
      (by norm_num : (0 : ℝ) ≤ 1) hδ.le hbound hklap hRicU
      (fun x hxa hxb => by
        have hh := hbuffer x hxa hxb
        have he : 4 * ρ = η / 2 := by dsimp [ρ]; ring
        rwa [he])
      (fun x hx => by
        have hd' : 3 / 2 < (riemannianEDistOf g o x).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num)
            (riemannianEDistOf_ne_top g o x)).mp (lt_of_not_ge hx)
        exact (houter x hd'.le).le)
      (fun x hx => (hinner x (ENNReal.toReal_le_of_le_ofReal (by linarith) hx)).le)
  refine ⟨χ, hχ, hK.of_isClosed_subset (isClosed_tsupport χ) hsupp, hsupp,
    hχ01, hχS, ?_, ?_⟩
  · simpa only [one_pow] using hgrad
  · simpa only [one_pow] using hlap
end DifferentialGeometry
