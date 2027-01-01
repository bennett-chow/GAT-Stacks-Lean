/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardKernelMinorants

/-! # The endpoint and interior inequalities for the original conjugate row -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] [SigmaCompactSpace N] [ConnectedSpace N]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compare two times of the very same represented terminal row. At the pole
time the right side is the prescribed point evaluation. Compact minorants and
the proper maximum principle allow arbitrary growth of the supersolution. -/
theorem CandidateCanonicalLimitWitness.closedKernel_supersolution_lintegral_le
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {Q l a b h : ℝ} (hQ : 0 < Q) (hh : h < Q) (hla : l < a) (hab : a < b) (hbh : b ≤ h)
    {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity (localSignScaledMetric hn Q hQ) l h p k)
    (hrep : ∀ t ∈ Ioo l h, (riemannianVolumeMeasure 𝓘(ℝ, E) M
      (localSignScaledMetric hn Q hQ t)).withDensity (fun x => ENNReal.ofReal (k t x)) = ν t)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1)
    (v : ℝ → M → ℝ) (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ v t x)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v a))
    (hvs : ∀ t ∈ Ioo a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (v t))
    (hvt : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => v s x) t)
    (hvP : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ heatOperator (localSignScaledMetric hn Q hQ) v t x) :
    (∫⁻ x, ENNReal.ofReal (v a x) ∂ν a) ≤
      if b = h then ENNReal.ofReal (v b p) else ∫⁻ x, ENNReal.ofReal (v b x) ∂ν b := by
  apply lintegral_le_of_smooth_compact_minorants (ν a) hs (hpos a ⟨le_rfl,hab.le⟩)
  intro φ hφ hc hφ0 hi
  obtain ⟨u, _, h0, hle, hterminal, hpast⟩ := W.closedForward_kernel_minorant
    hQ hh hla hab hbh H hrep hm v hv hpos hvs hvt hvP hφ hc hφ0 hi
  let : IsFiniteMeasure (ν a) := ⟨(hm a ⟨hla,hab.trans_le hbh⟩).trans_lt ENNReal.one_lt_top⟩
  have hfi := hφ.continuous.integrable_of_hasCompactSupport (μ := ν a) hc
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hφ0)]
  split_ifs with he
  · exact ENNReal.ofReal_le_ofReal ((hterminal he).trans_le (hle p))
  · obtain ⟨hui, heq⟩ := hpast (lt_of_le_of_ne hbh he)
    rw [heq, ofReal_integral_eq_lintegral_ofReal hui (ae_of_all _ h0)]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)

end RicciFlow.VolumeDichotomy
