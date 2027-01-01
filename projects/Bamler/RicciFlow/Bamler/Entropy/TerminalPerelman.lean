/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PerelmanAverage
import RicciFlow.Bamler.Entropy.NashMixture
import RicciFlow.Analysis.Heat.Evolving.RicciConjugateTerminal

/-!
# Terminal Perelman entropy controls averaged pointed Nash entropy

The actual adjoint evolution of a smooth positive terminal probability
density supplies all conjugate-density hypotheses. Its backward reference
time is shifted beyond the physical terminal time; no flow extension is
assumed. Perelman monotonicity and Jensen's inequality then give the exact
`W + N` comparison used in Bamler I, arXiv:2008.07093v3, `Thm_NLC`.

Cutoff-square densities can vanish. Their positive approximation and limit,
and the resulting slice-volume theorem, remain separate obligations.
-/

set_option autoImplicit false
noncomputable section

open Bundle Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Terminal `W + N` dominates twice the terminal average of the same
kernel's original-reference Nash entropy, with the exact `n log 2` error.
Every evolved-density law is produced from the actual kernel and Ricci
geometry. Only the terminal density is supplied. -/
theorem average_pointedNashEntropy_le_terminal_W_add_N
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hδ : 0 < δ) (ha : a ≤ t - δ) (htb : t ≤ b)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hvpos : ∀ x, 0 < v x)
    (hmass : (∫ x, v x ∂sliceVolume S.family.metric t) = 1) :
    2 * (∫ x, pointedNashEntropy S.family.metric K (t - δ) t x * v x
      ∂sliceVolume S.family.metric t) - (Module.finrank ℝ E : ℝ) * Real.log 2 ≤
      densityWEntropy (S.family.metric t) δ v +
        densityNashEntropy (S.family.metric t) δ v := by
  let T := t + δ
  let u : ℝ → M → ℝ := fun r y =>
    Pseudolocality.adjointEvolution S.family.metric K t v (T - r) y
  have hδL : δ < 2 * δ := by linarith
  have ht : t ∈ Ioc a b := ⟨by linarith, htb⟩
  have hearly : T - 2 * δ = t - δ := by dsimp only [T]; ring
  have hterminal : T - δ = t := by dsimp only [T]; ring
  have htime (r : ℝ) (hr : r ∈ Icc δ (2 * δ)) : T - r ∈ Icc a t :=
    ⟨by dsimp only [T]; linarith [hr.2], by dsimp only [T]; linarith [hr.1]⟩
  have hreg (r : ℝ) (hr : r ∈ Ioo δ (2 * δ)) : T - r ∈ Ioo a b :=
    ⟨by dsimp only [T]; linarith [hr.2], by dsimp only [T]; linarith [hr.1]⟩
  have hstart : a ≤ T - 2 * δ := by rwa [hearly]
  have hend : T - δ ≤ t := hterminal.le
  have hu := IsEvolvingHeatKernel.adjointEvolution_isHeatPotOn_reverse S hS hK hg hflow hcarrier
    ht hv hδL hstart hend
  have huj := hK.contMDiffOn_adjointEvolution_reverse hg ht hv hstart hend
  have hmetric : ContMDiffOn (𝓘(ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.family.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)))
      (Icc δ (2 * δ) ×ˢ univ) :=
    hg.contMDiffOn.comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p hp => ⟨⟨(htime p.1 hp.1).1, (htime p.1 hp.1).2.trans htb⟩, mem_univ _⟩)
  have hfinite := scale_densityNashEntropy_sub_le_gap_mul_densityWEntropy
    S hS T hδ hδL u hu huj
    (fun r hr => hK.adjointEvolution_pos (htime r hr).1 (htime r hr).2 htb
      hv.continuous hvpos)
    hmetric (fun r hr => hflow (hreg r hr))
    (fun r hr => hcarrier ⟨(htime r hr).1, (htime r hr).2.trans htb⟩)
    (fun r hr => (hK.integral_adjointEvolution (htime r hr).1 (htime r hr).2 htb
      hv.continuous).trans hmass)
  have huδ : u δ = v := by
    funext y
    simp only [u, hterminal, Pseudolocality.adjointEvolution, ite_true]
  have huL : u (2 * δ) = Pseudolocality.adjointEvolution S.family.metric K t v (t - δ) := by
    simp only [u, hearly]
  rw [hterminal, hearly, huδ, huL] at hfinite
  have hdouble :
      2 * densityNashEntropy (S.family.metric (t - δ)) (2 * δ)
          (Pseudolocality.adjointEvolution S.family.metric K t v (t - δ)) ≤
        densityWEntropy (S.family.metric t) δ v + densityNashEntropy (S.family.metric t) δ v := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    nlinarith only [hfinite]
  have hmix := densityNashEntropy_adjointEvolution_ge_average hK ha
    (show t - δ < t by linarith) htb (by linarith : 0 < 2 * δ)
    hv.continuous (fun x => (hvpos x).le) hmass
  have hratio : 2 * δ / (t - (t - δ)) = 2 := by
    rw [sub_sub_cancel]
    exact mul_div_cancel_right₀ 2 hδ.ne'
  rw [hratio] at hmix
  linarith only [hdouble, hmix]

end RicciFlow.Bamler.Entropy
