/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.AveragedGradientLaplacianCutoff
import RicciFlow.Analysis.Elliptic.GlobalRicciCutoff
import RicciFlow.Geometry.Operator.LaplacianModelChange
import RicciFlow.Geometry.Curvature.RicciModelChange
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import DifferentialGeometry.Geometry.Metric.CompletenessPullback
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Operator.ModelChange
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling

/-!
# Compact cutoffs with small gradient and Laplacian

Separated annular transitions have disjoint gradient and Laplacian supports.
Their averages give gradient-square bounds of order `(N+1)⁻²` and Laplacian
bounds of order `(N+1)⁻¹`. The construction uses completeness and a global
Ricci lower bound in dimension at least two. Model and scale transport are explicit.
-/

noncomputable section
namespace DifferentialGeometry
open Bundle _root_.Manifold Set Filter _root_.MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]

theorem exists_small_gradient_laplacian_cutoffs
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ χ : ℕ → M → ℝ, (∀ N, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ N)) ∧
      (∀ N, HasCompactSupport (χ N)) ∧ (∀ N x, χ N x ∈ Icc (0 : ℝ) 1) ∧
      (∀ N, χ N o = 1) ∧
      (∀ N x, normGradSqFun g (χ N) x ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / ((N : ℝ) + 1) ^ 2) ∧
      ∀ N x, |laplacian (LeviCivita g) g (χ N) x| ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / ((N : ℝ) + 1) := by
  classical
  let C := ricciCutoffGapBound (Module.finrank ℝ E)
  have hC : 0 ≤ C := (ricci_cutoff_gap_bound_pos (by omega)).le
  have hcut (n : ℕ) : ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ riemannianClosedBallOf g o (2 * (n : ℝ) + 3 / 2) ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      EqOn f (fun _ => 1) (riemannianClosedBallOf g o (2 * (n : ℝ) + 1)) ∧
      (∀ x, normGradSqFun g f x ≤ C) ∧
      ∀ x, |laplacian (LeviCivita g) g f x| ≤ C := by
    obtain ⟨f, hf, hfc, hfs, hfr, hfi, hfg, hfl⟩ :=
      exists_smooth_global_ricci_cutoff_between_radii g hg hn o
        (a := 2 * (n : ℝ) + 1) (b := 2 * (n : ℝ) + 2) (by positivity)
        (by linarith) (by linarith) hRic
    refine ⟨f, hf, hfc, ?_, hfr, hfi, ?_, ?_⟩
    · convert hfs using 1
      congr 2
      ring
    · intro x
      simpa only [show 2 * (n : ℝ) + 2 - (2 * (n : ℝ) + 1) = 1 from by ring,
        one_pow, div_one] using hfg x
    · intro x
      simpa only [show 2 * (n : ℝ) + 2 - (2 * (n : ℝ) + 1) = 1 from by ring,
        one_pow, div_one] using hfl x
  choose f hf hfc hfs hfr hfi hfg hfl using hcut
  have hfo (n : ℕ) : f n o = 1 := by
    apply hfi n
    change riemannianEDistOf g o o ≤ ENNReal.ofReal (2 * (n : ℝ) + 1)
    simp only [riemannianEDistOf_self, zero_le]
  have hzero (i j : ℕ) (hij : i < j) (x : M)
      (hi : laplacian (LeviCivita g) g (f i) x ≠ 0) :
      laplacian (LeviCivita g) g (f j) x = 0 := by
    have hxs : x ∈ tsupport (f i) := by
      by_contra hx
      exact hi (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
        (notMem_tsupport_iff_eventuallyEq.mp hx)).1
    have hd := hfs i hxs
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hr : 2 * (i : ℝ) + 3 / 2 < 2 * (j : ℝ) + 1 := by linarith
    have hxr : x ∈ riemannianBallOf g o (2 * (j : ℝ) + 1) :=
      hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr)
    have hopen : IsOpen (riemannianBallOf g o (2 * (j : ℝ) + 1)) :=
      isOpen_lt (continuous_riemannianEDist g o) continuous_const
    have he : f j =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hxr] with y hy
      exact hfi j (show riemannianEDistOf g o y ≤ ENNReal.ofReal (2 * (j : ℝ) + 1) from hy.le)
    exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).1
  have hdisj (i j : ℕ) (x : M)
      (hi : laplacian (LeviCivita g) g (f i) x ≠ 0)
      (hj : laplacian (LeviCivita g) g (f j) x ≠ 0) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hj (hzero i j hij x hi)).elim
    · exact hij
    · exact (hi (hzero j i hji x hj)).elim
  have hzeroG (i j : ℕ) (hij : i < j) (x : M)
      (hi : gradientFun g (f i) x ≠ 0) :
      gradientFun g (f j) x = 0 := by
    have hxs : x ∈ tsupport (f i) := by
      by_contra hx
      exact hi (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
        (notMem_tsupport_iff_eventuallyEq.mp hx)).2
    have hd := hfs i hxs
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hr : 2 * (i : ℝ) + 3 / 2 < 2 * (j : ℝ) + 1 := by linarith
    have hxr : x ∈ riemannianBallOf g o (2 * (j : ℝ) + 1) :=
      hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr)
    have hopen : IsOpen (riemannianBallOf g o (2 * (j : ℝ) + 1)) :=
      isOpen_lt (continuous_riemannianEDist g o) continuous_const
    have he : f j =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hxr] with y hy
      exact hfi j (show riemannianEDistOf g o y ≤ ENNReal.ofReal (2 * (j : ℝ) + 1) from hy.le)
    exact (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g he).2
  have hdisjG (i j : ℕ) (x : M)
      (hi : gradientFun g (f i) x ≠ 0)
      (hj : gradientFun g (f j) x ≠ 0) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hj (hzeroG i j hij x hi)).elim
    · exact hij
    · exact (hi (hzeroG j i hji x hj)).elim
  have havg (N : ℕ) := exists_average_gradient_laplacian_cutoff
    g f hf hfc hfr o hfo hC hfg hdisjG hfl hdisj N
  choose χ hχ hχc hχr hχo hχg hχl using havg
  exact ⟨χ, hχ, hχc, hχr, hχo, hχg, hχl⟩
end DifferentialGeometry

namespace DifferentialGeometry
open Bundle _root_.Manifold Set Filter _root_.MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_small_gradient_laplacian_cutoffs_normed
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ χ : ℕ → M → ℝ, (∀ N, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ N)) ∧
      (∀ N, HasCompactSupport (χ N)) ∧ (∀ N x, χ N x ∈ Icc (0 : ℝ) 1) ∧
      (∀ N, χ N o = 1) ∧
      (∀ N x, normGradSqFun g (χ N) x ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / ((N : ℝ) + 1) ^ 2) ∧
      ∀ N x, |laplacian (LeviCivita g) g (χ N) x| ≤
        ricciCutoffGapBound (Module.finrank ℝ E) / ((N : ℝ) + 1) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := (Module.finBasis ℝ E).equivFunL.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := I.transContinuousLinearEquiv e
  let h := g.transContinuousLinearEquiv e
  let : IsManifold J 1 M := IsManifold.of_le (I := J) (n := ∞) (by decide)
  let : T2Space (TangentBundle J M) := inferInstance
  have hd : Module.finrank ℝ F = Module.finrank ℝ E := finrank_euclideanSpace_fin
  have hh : RiemannianMetricComplete h :=
    Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hg
      (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  have hRic' : ricciBoundedBelowOn h univ (-((Module.finrank ℝ F - 1 : ℕ) : ℝ)) := by
    rw [hd]
    exact g.ricciBoundedBelowOn_transContinuousLinearEquiv e hRic
  obtain ⟨χ, hχ, hχc, hχr, hχo, hχg, hχl⟩ := exists_small_gradient_laplacian_cutoffs
    h hh (by simpa only [hd] using hn) o hRic'
  have hs (N : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ N) := by
    simpa only [J, ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using hχ N
  refine ⟨χ, hs, hχc, hχr, hχo, ?_, ?_⟩
  · intro N x
    have hl := hχg N x
    change normGradSqFun (g.transContinuousLinearEquiv e) (χ N) x ≤ _ at hl
    rw [normGradSqFun_transContinuousLinearEquiv g e (χ N) x
      ((hs N).mdifferentiable (by simp) x), hd] at hl
    exact hl
  · intro N x
    have hl := hχl N x
    change |laplacian (LeviCivita (g.transContinuousLinearEquiv e))
      (g.transContinuousLinearEquiv e) (χ N) x| ≤ _ at hl
    rw [laplacian_transContinuousLinearEquiv g e (χ N) ((hs N).of_le (by simp)), hd] at hl
    exact hl
end DifferentialGeometry

namespace DifferentialGeometry
open Bundle _root_.Manifold Set Filter _root_.MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem exists_small_gradient_laplacian_cutoffs_scaled
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * a)) :
    ∃ χ : ℕ → M → ℝ, (∀ N, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ N)) ∧
      (∀ N, HasCompactSupport (χ N)) ∧ (∀ N x, χ N x ∈ Icc (0 : ℝ) 1) ∧
      (∀ N, χ N o = 1) ∧
      (∀ N x, normGradSqFun g (χ N) x ≤
        (a * ricciCutoffGapBound (Module.finrank ℝ E)) / ((N : ℝ) + 1) ^ 2) ∧
      ∀ N x, |laplacian (LeviCivita g) g (χ N) x| ≤
        (a * ricciCutoffGapBound (Module.finrank ℝ E)) / ((N : ℝ) + 1) := by
  let h := scaleMetric a ha g
  have hRic' : ricciBoundedBelowOn h univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    change -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (scaleMetric a ha g).inner x v v ≤
      ricciTensor (scaleMetric a ha g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    simpa only [mul_assoc] using hRic x hx v
  obtain ⟨χ, hχ, hχc, hχr, hχo, hχg, hχl⟩ := exists_small_gradient_laplacian_cutoffs_normed
    h (hg.scaleMetric a ha) hn o hRic'
  refine ⟨χ, hχ, hχc, hχr, hχo, ?_, ?_⟩
  · intro N x
    have hl := hχg N x
    change normGradSqFun (scaleMetric a ha g) (χ N) x ≤ _ at hl
    rw [normGradSqFun_scaleMetric] at hl
    have hh := mul_le_mul_of_nonneg_left hl ha.le
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hh
    simpa only [mul_div_assoc] using hh
  · intro N x
    have hl := hχl N x
    change |laplacian (LeviCivita (scaleMetric a ha g)) (scaleMetric a ha g) (χ N) x| ≤ _ at hl
    have hconn : LeviCivita (scaleMetric a ha g) = LeviCivita g := lcConn_scaleMetric a ha g
    rw [hconn, laplacian_scaleMetric a ha (LeviCivita g) g
      ((gradientFun_contMDiffAt g (hχ N).contMDiffAt).mdifferentiableAt (by simp)),
      abs_mul, abs_of_nonneg (inv_nonneg.mpr ha.le)] at hl
    have hh := mul_le_mul_of_nonneg_left hl ha.le
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hh
    simpa only [mul_div_assoc] using hh
end DifferentialGeometry

end
