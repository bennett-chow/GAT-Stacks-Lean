/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.ConjugateRicciFlow
import RicciFlow.Analysis.Parabolic.Hamilton.NormalizedEntropy

/-! # Half-time Hamilton bound for a conjugate density with rough amplitude -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A rough scalar Gaussian amplitude suffices for a pointwise Fisher bound.
The half-time shift stays away from the pole, and its logarithmic time factor
cancels against the exact normalized entropy. -/
theorem half_time_conjugate_information_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b T B₀ B₁ P : ℝ}
    (hT : b - a ≤ T) (hn : 2 ≤ Module.finrank ℝ E) (hB₀ : 0 ≤ B₀) (hP : 0 < P)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hc : ∀ t ∈ Icc a b, RiemannianMetricComplete (g t))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B₀)
    (hDRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 1 (g t) x ≤ B₁)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ))
    (hpos : ∀ s ∈ Ioc 0 (b - a), ∀ x, 0 < u s x)
    (hamp : ∀ s ∈ Ioc 0 (b - a), ∀ x, u s x ≤ P * s ^ (-(Module.finrank ℝ E : ℝ) / 2))
    (hheat : ∀ s ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun r => u r x)
      (laplacian (metricCov (g (b - s))) (g (b - s)) (u s) x -
        metricScalarAt (g (b - s)) x * u s x) s)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 (b - a)) (x : M) :
    (τ / 2) * ((g (b - τ)).inner x (gradientFun (g (b - τ)) (u τ) x)
      (gradientFun (g (b - τ)) (u τ) x) / u τ x) ≤
      conjugateHamiltonConstant (Module.finrank ℝ E) B₀ B₁ T *
        (perelmanPotential (Module.finrank ℝ E) τ (u τ) x * u τ x +
          (Real.log P + (Module.finrank ℝ E : ℝ) / 2 * Real.log (8 * Real.pi) + 1) * u τ x) := by
  have hsub : Icc (b - τ) (b - τ / 2) ⊆ Icc a b := by
    intro t ht
    exact ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩
  have hlen : (b - τ / 2) - (b - τ) = τ / 2 := by ring
  have hmap : MapsTo (fun s => s + τ / 2) (Icc 0 (τ / 2)) (Ioc 0 (b - a)) := by
    intro s hs
    exact ⟨by linarith [hs.1, hτ.1], by linarith [hs.2, hτ.2]⟩
  have hmapo : MapsTo (fun s => s + τ / 2) (Ioo 0 (τ / 2)) (Ioo 0 (b - a)) := by
    intro s hs
    exact ⟨by linarith [hs.1, hτ.1], by linarith [hs.2, hτ.2]⟩
  let v := fun s => u (s + τ / 2)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Icc 0 (τ / 2) ×ˢ univ) :=
    hu.comp ((contMDiffOn_fst.add contMDiffOn_const).prodMk contMDiffOn_snd)
      (fun _ hz => ⟨hmap hz.1, hz.2⟩)
  have hvamp (s : ℝ) (hs : s ∈ Icc 0 (τ / 2)) (y : M) :
      v s y ≤ P * (τ / 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    apply (hamp (s + τ / 2) (hmap hs) y).trans
    apply mul_le_mul_of_nonneg_left _ hP.le
    exact Real.rpow_le_rpow_of_nonpos (div_pos hτ.1 (by norm_num))
      (by linarith [hs.1])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hveq (s : ℝ) (hs : s ∈ Ioo 0 (τ / 2)) (y : M) :
      HasDerivAt (fun r => v r y)
        (laplacian (metricCov (g (b - τ / 2 - s))) (g (b - τ / 2 - s)) (v s) y -
          metricScalarAt (g (b - τ / 2 - s)) y * v s y) s := by
    have hd := (hheat (s + τ / 2) (hmapo hs) y).comp s ((hasDerivAt_id s).add_const (τ / 2))
    have he : b - (s + τ / 2) = b - τ / 2 - s := by ring
    simpa only [he, mul_one, v, Function.comp_def, id_eq] using hd
  have hh := conjugate_ricci_flow_hamilton g
    (show b - τ < b - τ / 2 by linarith [hτ.1])
    (show (b - τ / 2) - (b - τ) ≤ T by linarith [hτ.1, hτ.2, hT]) hn hB₀
    (hflow.mono hsub) (fun t ht => hc t (hsub ht))
    (fun t ht => hRm t (hsub ht)) (fun t ht => hDRm t (hsub ht))
    v (by simpa only [hlen] using hv)
    (fun s hs y => (hpos (s + τ / 2) (hmap (by simpa only [hlen] using hs)) y).le)
    (fun s hs y => hvamp s (by simpa only [hlen] using hs) y)
    (fun s hs y => hveq s (by simpa only [hlen] using hs) y)
    (τ / 2) ⟨by linarith [hτ.1], by rw [hlen]⟩ x
    (by simpa only [v, add_halves] using hpos τ hτ x)
  have he : b - τ / 2 - τ / 2 = b - τ := by ring
  simp only [v, add_halves, he] at hh
  rw [hamiltonEntropy_half_time_eq _ hP hτ.1 (u τ) (hpos τ hτ) x] at hh
  exact hh

end RicciFlow.Analysis.Parabolic
