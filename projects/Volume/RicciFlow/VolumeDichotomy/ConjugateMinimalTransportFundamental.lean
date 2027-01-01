/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalTransportPairing

/-! # Conjugate fundamental solutions under affine pole transport -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive affine time changes approach the terminal time from the left. -/
theorem affine_past_time_tendsto {a : ℝ} (ha : 0 < a) (h : ℝ) :
    Tendsto (fun s : ℝ => (s-h)/a) (𝓝[<] h) (𝓝[<] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Tendsto (fun s : ℝ => (s-h)/a) (𝓝[<] h)
        (𝓝 ((h-h)/a)) :=
      (((continuous_id.sub continuous_const).div_const a).tendsto h).mono_left
        nhdsWithin_le_nhds
    simpa only [sub_self,zero_div] using hc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_neg_of_neg_of_pos (sub_neg.mpr hs) ha

omit [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The literal positive fundamental solution, including its compact terminal
Dirac trace, is transported by the exact parabolic density normalization. -/
theorem IsConjugateFundamentalDensity.affine_pullback
    (hdim : Module.finrank ℝ E = 4)
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {l : ℝ} {p : M} {k : ℝ → M → ℝ}
    (H : IsConjugateFundamentalDensity G l 0 p k) (hl : l < 0)
    {a : ℝ} (ha : 0 < a) (h : ℝ) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    IsConjugateFundamentalDensity (conjugateAffinePullbackMetric G a ha h Φ)
      (a*l+h) h (Φ.symm p) (conjugateAffinePullbackDensity k a h Φ) := by
  have htime {s : ℝ} (hs : s ∈ Ioo (a*l+h) h) : (s-h)/a ∈ Ioo l 0 := by
    constructor
    · apply (lt_div_iff₀ ha).mpr
      nlinarith [hs.1]
    · exact div_neg_of_neg_of_pos (sub_neg.mpr hs.2) ha
  have hchange : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => ((z.1-h)/a,Φ z.2)) :=
    ((contMDiff_fst.sub contMDiff_const).div_const a).prodMk
      (Φ.contMDiff.comp contMDiff_snd)
  have hsmooth : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => k ((z.1-h)/a) (Φ z.2))
      (Ioo (a*l+h) h ×ˢ univ) := H.smooth.comp hchange.contMDiffOn
    (fun z hz => ⟨htime hz.1,mem_univ _⟩)
  refine ⟨contMDiffOn_const.mul hsmooth,?_,?_,?_⟩
  · intro s hs x
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos ha)) (H.positive _ (htime hs) (Φ x))
  · intro s hs x
    exact H.affine_pullback_backward hdim ha h Φ (htime hs) x
  · intro ψ hψ hc
    have hψΦ : Continuous (ψ ∘ Φ.symm) := hψ.comp Φ.symm.continuous
    have hcΦ : HasCompactSupport (ψ ∘ Φ.symm) := hc.comp_homeomorph Φ.symm.toHomeomorph
    have htrace := (H.trace (ψ ∘ Φ.symm) hψΦ hcΦ).comp (affine_past_time_tendsto ha h)
    apply htrace.congr'
    have hah : a*l+h < h := by nlinarith
    filter_upwards [Ioo_mem_nhdsLT hah] with s hs
    exact (H.affine_pullback_pairing hdim ha h Φ (htime hs) ψ hψ).symm

end RicciFlow.VolumeDichotomy
