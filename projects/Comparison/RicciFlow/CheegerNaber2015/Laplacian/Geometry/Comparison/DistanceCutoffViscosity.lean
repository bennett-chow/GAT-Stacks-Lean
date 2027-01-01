/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.DistanceCutoff
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! Actual radial cutoffs satisfy lower Laplacian bounds in the upper-test sense. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth functions touching with an ordered germ have ordered actual Laplacians. -/
theorem laplacian_le_of_smooth_touching
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hh : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h x)
    (hfx : f x = h x) (hle : ∀ᶠ y in 𝓝 x, f y ≤ h y) :
    laplacian (LeviCivita g) g f x ≤ laplacian (LeviCivita g) g h x := by
  have hs := hh.sub hf
  have hmin : IsLocalMin (fun y => h y - f y) x := by
    filter_upwards [hle] with y hy
    rw [hfx, sub_self]
    exact sub_nonneg.mpr hy
  have hn : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => h z - f z) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
      (hs.of_le (by simp))).mono fun _ hy => hy.mdifferentiableAt (by simp)
  have hb := laplacian_nonneg_at_spatial_min_of_metricCompatible (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isLeviCivita g).1 hmin (hs.mdifferentiableAt (by simp)) hn
    ((gradientFun_contMDiffAt g hs).mdifferentiableAt (by simp))
  rw [laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hh hf] at hb
  linarith

variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every smooth upper test of the actual distance-profile cutoff has a uniform
lower Laplacian bound. The Ricci hypothesis is local, and cut-locus points are included. -/
theorem laplacian_upper_test_distance_cutoff_ge_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} {φ : M → ℝ} (hφ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x)
    (hmax : IsLocalMax (fun y =>
      CutoffProfile.value ((riemannianEDistOf g o y).toReal / R) - φ y) x) :
    -(CutoffProfile.derivBound / R *
        (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) +
      CutoffProfile.derivBound / R ^ 2) ≤ laplacian (LeviCivita g) g φ x := by
  let χ := fun y => CutoffProfile.value ((riemannianEDistOf g o y).toReal / R)
  let D := CutoffProfile.derivBound / R *
      (2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) + CutoffProfile.derivBound / R ^ 2
  have hD : 0 ≤ D := by
    have h := CutoffProfile.derivBound_nonneg
    dsimp only [D]
    positivity
  have hsupp : ∃ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = χ x ∧
      (∀ᶠ y in 𝓝 x, ψ y ≤ χ y) ∧ -D ≤ laplacian (LeviCivita g) g ψ x := by
    by_cases hx : x ∈ riemannianClosedBallOf g o (2 * R)
    · obtain ⟨A, hA0, hA⟩ := CutoffProfile.exists_deriv_sq
      obtain ⟨ψ, hψ, hψx, hψle, _, hψlap⟩ :=
        exists_lower_distance_cutoff_support_of_local_ricci g hg o hR hq hA0 hA hRic hx
      exact ⟨ψ, hψ, hψx, hψle, hψlap⟩
    · have hd : 2 * R < (riemannianEDistOf g o x).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (riemannianEDistOf_ne_top g o x)).mp
          (lt_of_not_ge hx)
      have hx0 : χ x = 0 := CutoffProfile.zero_of_two_le ((le_div_iff₀ hR).mpr hd.le)
      refine ⟨fun _ => 0, contMDiffAt_const, hx0.symm, ?_, ?_⟩
      · exact Eventually.of_forall fun y => (CutoffProfile.mem_Icc _).1
      · rw [laplacian_const]
        linarith
  obtain ⟨ψ, hψ, hψx, hψle, hlap⟩ := hsupp
  let ψ' := fun y => ψ y - (χ x - φ x)
  have hψ' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ' x := hψ.sub contMDiffAt_const
  have heq : ψ' x = φ x := by dsimp only [ψ']; rw [hψx]; ring
  have hle : ∀ᶠ y in 𝓝 x, ψ' y ≤ φ y := by
    filter_upwards [hψle, hmax] with y hy hm
    change χ y - φ y ≤ χ x - φ x at hm
    dsimp only [ψ']
    linarith
  have hb := laplacian_le_of_smooth_touching g hψ' hφ heq hle
  have hadd := laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hψ
    (contMDiffAt_const (c := χ x - φ x))
  change laplacian (LeviCivita g) g ψ' x = _ at hadd
  rw [hadd, laplacian_const, sub_zero] at hb
  exact hlap.trans hb

/-- The actual fixed-profile distance cutoff is compactly supported and intrinsically
Lipschitz, equals one on the inner ball and lies between zero and one everywhere. -/
theorem distance_profile_cutoff_compact_lipschitz
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R : ℝ} (hR : 0 < R) :
    let χ := fun y => CutoffProfile.value ((riemannianEDistOf g o y).toReal / R)
    HasCompactSupport χ ∧
      tsupport χ ⊆ riemannianClosedBallOf g o (2 * R) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) (riemannianClosedBallOf g o R) ∧
      (∀ x y, edist (χ x) (χ y) ≤ ENNReal.ofReal (CutoffProfile.derivBound / R) *
        riemannianEDistOf g x y) := by
  let χ := fun y => CutoffProfile.value ((riemannianEDistOf g o y).toReal / R)
  have hK := hg.closedEBall_isCompact o (2 * R)
  have hsupp : tsupport χ ⊆ riemannianClosedBallOf g o (2 * R) := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hd : 2 * R < (riemannianEDistOf g o x).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (riemannianEDistOf_ne_top g o x)).mp
        (lt_of_not_ge hn)
    exact hx (CutoffProfile.zero_of_two_le ((le_div_iff₀ hR).mpr hd.le))
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport χ) hsupp, hsupp,
    (fun x => CutoffProfile.mem_Icc _), ?_, ?_⟩
  · intro x hx
    exact CutoffProfile.one_of_le_one ((div_le_one hR).mpr
      (ENNReal.toReal_le_of_le_ofReal hR.le hx))
  · intro x y
    have htri₁ := riemannianEDistOf_toReal_triangle g o x y
      (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x y)
    have htri₂ := riemannianEDistOf_toReal_triangle g o y x
      (riemannianEDistOf_ne_top g o y) (riemannianEDistOf_ne_top g y x)
    rw [riemannianEDistOf_comm g y x] at htri₂
    have hd : |(riemannianEDistOf g o x).toReal - (riemannianEDistOf g o y).toReal| ≤
        (riemannianEDistOf g x y).toReal := abs_le.mpr ⟨by linarith, by linarith⟩
    have hl := CutoffProfile.lipschitzWith.dist_le_mul
      ((riemannianEDistOf g o x).toReal / R) ((riemannianEDistOf g o y).toReal / R)
    simp only [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hR] at hl
    change |χ x - χ y| ≤ CutoffProfile.derivBound *
      (|(riemannianEDistOf g o x).toReal - (riemannianEDistOf g o y).toReal| / R) at hl
    have hb : |χ x - χ y| ≤ (CutoffProfile.derivBound / R) *
        (riemannianEDistOf g x y).toReal := by
      apply hl.trans
      have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hR.le)
        CutoffProfile.derivBound_nonneg
      convert hh using 1
      ring
    rw [edist_dist, Real.dist_eq]
    have hh := ENNReal.ofReal_le_ofReal hb
    rwa [ENNReal.ofReal_mul (div_nonneg CutoffProfile.derivBound_nonneg hR.le),
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x y)] at hh

end DifferentialGeometry
