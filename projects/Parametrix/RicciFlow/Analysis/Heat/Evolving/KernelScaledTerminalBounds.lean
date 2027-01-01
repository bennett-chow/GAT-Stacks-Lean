/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRescaling
import RicciFlow.Analysis.Heat.Evolving.KernelRicciPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelRicciVScaling

/-!
# Exact terminal and Ricci bounds for the actual rescaled kernel

The dimensionless density is invariant. The actual rescaled metric slice has
the same Harnack sign and the diagonal coefficient divided by the scale.
The time center is arbitrary; no new Ricci solution or extra domain premise is
needed to state these conclusions for the actual rescaled metric and density.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- The actual normalized terminal density is unchanged under physical scaling. -/
theorem normalizedTerminalDensity_rescaledKernel {M : Type*} (n : ℕ)
    (K : KernelFunction M) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (t₀ T : ℝ) (p y : M) :
    normalizedTerminalDensity n (rescaledKernel n K c t₀) p
      (c * (T - t₀)) (c * τ) y = normalizedTerminalDensity n K p T τ y := by
  unfold normalizedTerminalDensity
  rw [terminalDensity_rescaledKernel n K hc,
    show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring,
    Real.mul_rpow hc.le (by positivity)]
  have hpow : c ^ ((n : ℝ) / 2) * c ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  calc
    _ = (c ^ ((n : ℝ) / 2) * c ^ (-(n : ℝ) / 2)) *
        ((4 * Real.pi * τ) ^ ((n : ℝ) / 2) * terminalDensity K p T τ y) := by ring
    _ = _ := by rw [hpow, one_mul]

/-- The exact diagonal lower bound transports with coefficient divided by scale,
including negative curvature upper bounds. -/
theorem terminalDensity_diagonal_lower_rescaled {M : Type*} (n : ℕ)
    (K : KernelFunction M) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (t₀ T C : ℝ) (p : M)
    (h : (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-C * τ / 3) ≤
      terminalDensity K p T τ p) :
    (4 * Real.pi * (c * τ)) ^ (-(n : ℝ) / 2) *
        Real.exp (-(C / c) * (c * τ) / 3) ≤
      terminalDensity (rescaledKernel n K c t₀) p (c * (T - t₀)) (c * τ) p := by
  rw [terminalDensity_rescaledKernel n K hc,
    show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring,
    Real.mul_rpow hc.le (by positivity),
    show -(C / c) * (c * τ) / 3 = -C * τ / 3 by field_simp]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hc _).le

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The canonical Harnack density of the actual rescaled metric and kernel
has exactly the inverse-volume factor, without choosing another flow. -/
theorem slicePerelmanV_rescaledKernel {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {K : KernelFunction M} {a b T τ c : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K) (hc : 0 < c)
    (hT : T ∈ Ioc a b) (hτ : τ ∈ Ioc 0 (T - a)) (t₀ : ℝ) (p y : M) :
    slicePerelmanV (rescaledMetricFamily S.base.metric c hc t₀
      (c * (T - t₀) - c * τ))
      (terminalDensity (rescaledKernel (Module.finrank ℝ E) K c t₀)
        p (c * (T - t₀)) (c * τ)) (c * τ) y =
      c ^ (-(Module.finrank ℝ E : ℝ) / 2) * terminalV S K p T τ y := by
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ) := by
    have hm : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun z : M => (T - τ, z)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp ((hK.smooth.contMDiffOn_fixed_pole hT.2 p).comp hm.contMDiffOn
      (fun _ _ => ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, mem_univ _⟩))
  have hg : rescaledMetricFamily S.base.metric c hc t₀
      (c * (T - t₀) - c * τ) = scaleMetric c hc (S.base.metric (T - τ)) := by
    unfold rescaledMetricFamily
    congr 2
    field_simp
    ring
  have hd : terminalDensity (rescaledKernel (Module.finrank ℝ E) K c t₀)
      p (c * (T - t₀)) (c * τ) =
      fun z => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * terminalDensity K p T τ z :=
    funext fun z => terminalDensity_rescaledKernel _ K hc t₀ T τ p z
  rw [hg, hd, terminalV_eq_slicePerelmanV]
  exact slicePerelmanV_scaled_density (S.base.metric (T - τ)) hu
    (terminalDensity_pos hK hT.2 hτ p) hc hτ.1 y

omit [T2Space M] [CompactSpace M] in
/-- An actual scalar-curvature upper bound on the full original terminal segment
becomes the original coefficient divided by scale on the full scaled segment. -/
theorem scalar_bound_rescaledMetricFamily
    (g : ℝ → SmoothRiemannianMetric I M) {c τ C : ℝ} (hc : 0 < c)
    (t₀ T : ℝ) (p : M)
    (hC : ∀ ρ ∈ Ioc (0 : ℝ) τ, metricScalarAt (g (T - ρ)) p ≤ C) :
    ∀ ρ ∈ Ioc (0 : ℝ) (c * τ),
      metricScalarAt (rescaledMetricFamily g c hc t₀ (c * (T - t₀) - ρ)) p ≤ C / c := by
  intro ρ hρ
  have hη : ρ / c ∈ Ioc (0 : ℝ) τ :=
    ⟨div_pos hρ.1 hc, (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hρ.2)⟩
  have ht : t₀ + (c * (T - t₀) - ρ) / c = T - ρ / c := by
    field_simp
    ring
  rw [rescaledMetricFamily, ht, metricScalarAt_scaleMetric]
  simpa only [div_eq_mul_inv, mul_comm] using
    div_le_div_of_nonneg_right (hC (ρ / c) hη) hc.le

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

/-- The actual rescaled Ricci kernel inherits its pointwise Harnack sign and
both diagonal estimates from the original geometric hypotheses. No analytic
output, sign or diagonal inequality is assumed. -/
theorem ricci_terminal_bounds_rescaled {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b T τ c : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ∈ Ioc a b) (hτ : τ ∈ Ioc 0 (T - a)) (hc : 0 < c)
    (t₀ : ℝ) (p : M) :
    (∀ y, slicePerelmanV (rescaledMetricFamily S.base.metric c hc t₀
      (c * (T - t₀) - c * τ))
      (terminalDensity (rescaledKernel (Module.finrank ℝ E) K c t₀)
        p (c * (T - t₀)) (c * τ)) (c * τ) y ≤ 0) ∧
    ∀ C : ℝ, (∀ ρ ∈ Ioc (0 : ℝ) τ, S.scalar (T - ρ) p ≤ C) →
      terminalPotential (Module.finrank ℝ E) (rescaledKernel (Module.finrank ℝ E) K c t₀)
        p (c * (T - t₀)) (c * τ) p ≤ (C / c) * (c * τ) / 3 ∧
      (4 * Real.pi * (c * τ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(C / c) * (c * τ) / 3) ≤
        terminalDensity (rescaledKernel (Module.finrank ℝ E) K c t₀)
          p (c * (T - t₀)) (c * τ) p := by
  have hA := analyticOutputs_of_full_kernel hK (hT.1.trans_le hT.2) hg
  refine ⟨fun y => ?_, fun C hC => ?_⟩
  · rw [slicePerelmanV_rescaledKernel S hK hc hT hτ]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hc _).le
      (terminalV_nonpos S hS hreg hg hK hA.weightedEntropy hT hτ p y)
  · have hd := terminalDensity_diagonal_lower S hS hreg hg hK
      hA.weightedEntropy hA.diagonal hT hτ p C hC
    refine ⟨?_, terminalDensity_diagonal_lower_rescaled _ K hc hτ.1 t₀ T C p hd.2⟩
    rw [terminalPotential_rescaledKernel _ K hc hτ.1,
      show (C / c) * (c * τ) / 3 = C * τ / 3 by field_simp]
    exact hd.1

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
