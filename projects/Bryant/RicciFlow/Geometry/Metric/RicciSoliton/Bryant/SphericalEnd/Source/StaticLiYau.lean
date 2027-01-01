/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRiccatiCutoff
import DifferentialGeometry.Analysis.Parabolic.Harnack.LiYau
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary

/-! # Li--Yau on a complete static Ricci-flat manifold for bounded log-gradient

Combine Qin's local Li--Yau evolution inequality with the bounded-drift
exhaustion argument. The test semigroup supplies the gradient bound after
addition of a positive constant. The time origin here is any interior time
of the smooth heat evolution, so joint differentiability at the initial
datum is unnecessary. Compare Li--Yau, Acta Math. 156 (1986), Theorem 1.3(i).
-/
open Bundle Filter Set Real
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.Parabolic.Energy DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Connection
open scoped ENNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]

/-- Differential Li--Yau estimate on an arbitrary complete Ricci-flat manifold.
A uniform bound on the log-gradient over the test slab controls the drift at infinity. -/
theorem liYau_of_complete_ricciFlat_of_bounded_logGradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
    {D : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOnStationary D g u)
    (hpos : ∀ t ∈ D.carrier, ∀ x, 0 < u t x) {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hreg : Icc 0 T ⊆ D.regular)
    (hgrad : ∀ t ∈ Ioc 0 T, ∀ x, let z := gradientFun g (fun y => log (u t y)) x
      √(g.inner x z z) ≤ B) (o : M) :
    T * liYauQuantity g (fun t y => log (u t y)) T o ≤ (Module.finrank ℝ E : ℝ) / 2 := by
  let S := SolutionOn.const g D
  let f := fun t x => log (u t x)
  let q := liYauQuantity g f
  let Z := fun t x => (2 : ℝ) • gradientFun g (f t) x
  have hq := liYauQuantity_contMDiff g u hu.jointSmooth hu.sliceSmooth hpos
  have hat (t : ℝ) (ht : t ∈ D.regular) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => q p.1 p.2) (t, x) :=
    hq.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have hqs (t : ℝ) (ht : t ∈ D.regular) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t) :=
    fun x => (hat t ht x).comp (x := x) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hqt (t : ℝ) (ht : t ∈ D.regular) (x : M) : DifferentiableAt ℝ (fun s => q s x) t := by
    have H := (hat t ht x).comp (x := t) (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
    exact MDifferentiableAt.differentiableAt (H.mdifferentiableAt (by simp))
  have hreg' (t : ℝ) (ht : t ∈ Ioc 0 T) := hreg ⟨ht.1.le, ht.2⟩
  have hn : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hZ (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :
      √((S.base.metric t).inner x (Z t x) (Z t x)) ≤ 2 * B := by
    change √(g.inner x ((2 : ℝ) • _) ((2 : ℝ) • _)) ≤ _
    have hh (v : TangentSpace I x) : g.inner x ((2 : ℝ) • v) ((2 : ℝ) • v) =
        2 ^ 2 * g.inner x v v := by simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [hh, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ) ^ 2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hgrad t ht x) zero_le_two
  have H := quadratic_lower_bound_of_complete_with_bounded_drift S
    (isSolutionOn_const_of_ricciTensor_eq_zero g hric D) hT (div_pos two_pos hn)
    (mul_nonneg zero_le_two hB) (fun _ h => D.regular_subset (hreg h))
    (fun t ht => hreg' t ht) (fun _ _ => hg) o
    (fun _ _ x _ v => (hric x v v).le) Z (fun s y => -q s y) hZ
    (hq.continuousOn.neg.mono (Set.prod_mono hreg Subset.rfl))
    (fun t ht x => (hqt t (hreg' t ht) x).neg.differentiableWithinAt)
    (fun t ht x => (hqs t (hreg' t ht)).neg.mdifferentiableAt (x := x) (by simp))
    (fun t ht x => gradientFun_mdiffAt g (hqs t (hreg' t ht)).neg x) (by
      intro t ht x
      have hs := hreg' t ht
      have hev := liYauQuantity_evolution_inequality (D := D) g (K := 0) le_rfl
        (fun y v => by rw [hric]; simp) u hu.jointSmooth hu.sliceSmooth
        (fun s hs' => Moser.contMDiff_log_of_pos_slice (hu.sliceSmooth s hs') (hpos s hs'))
        hpos (fun s hs' y => by
          have hh := hu.equation s hs' y
          simp only [zero_mul, add_zero] at hh
          change HasDerivAt _ (laplacian (LeviCivita g) g (u s) y) s at hh
          rw [laplacian_levi_eq g (hu.sliceSmooth s (D.regular_subset hs'))] at hh
          exact hh) hqs hs x
      have hqdiff := hqt t hs x
      rw [parabolic_neg (flowG S) t Z q t x hqdiff.differentiableWithinAt
        (fun y => (hqs t hs).mdifferentiableAt (x := y) (by simp))
        (gradientFun_mdiffAt g (hqs t hs) x)]
      change _ ≤ -(derivWithin (fun s => q s x) (Icc 0 t) t -
        (laplacian (LeviCivita g) g (q t) x + g.inner x (Z t x) (gradientFun g (q t) x)))
      rw [hqdiff.derivWithin (uniqueDiffOn_Icc ht.1 t (right_mem_Icc.mpr ht.1.le)),
        laplacian_levi_eq g (hqs t hs) x]
      change deriv (fun s => q s x) t - ΔG g ⟨q t, hqs t hs⟩ x ≤ _ at hev
      dsimp only [Z] at *
      simp only [map_smul, smul_apply, smul_eq_mul]
      simp only [mul_zero, zero_mul, add_zero] at hev
      change deriv (fun s => q s x) t - ΔG g ⟨q t, hqs t hs⟩ x ≤
        2 * g.inner x (gradientFun g (f t) x) (gradientFun g (q t) x) -
        (2 / (Module.finrank ℝ E : ℝ)) * (q t x) ^ 2 at hev
      nlinarith only [hev])
  change -(1 : ℝ) / (2 / (Module.finrank ℝ E : ℝ)) ≤ T * -(q T o) at H
  rw [div_div_eq_mul_div] at H
  change T * q T o ≤ _
  linarith only [H]

end
end BryantBlueprint.SphericalEnd
