/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialAdjointReciprocity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelPoleContinuity
import RicciFlow.Analysis.Heat.Evolving.NormalKernelRepresentation
import RicciFlow.Analysis.IntegralKernel.ContinuousDuality
import RicciFlow.Analysis.IntegralKernel.SmoothCompactPairing
import RicciFlow.Analysis.Heat.Evolving.NormalKernelCompactFamily
import RicciFlow.Analysis.Heat.Evolving.NormalKernelComposition

/-!
# Joint interior smoothness of the original corrected kernel

Actual solution duality, genuine compact Fubini, and continuous pairing
separation identify the two original corrected kernel densities pointwise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- Composition of actual forward and reverse compact families proves
simultaneous smoothness in both times and both poles on the open positive-gap
slab. The original intermediate Riemannian measure is used. -/
theorem NormalParametrixAtlas.correctedKernel_potential_contMDiffOn_joint_interior
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J)
    (dR : NormalParametrixAtlas b (fun r => g (-r))
      (fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x)
      (Neg.neg ⁻¹' J₀) (Neg.neg ⁻¹' J)) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (fun p : (ℝ × M) × (ℝ × M) =>
        d.correctedKernel b q₀ g Q N a z p.2.1 (p.1.1, p.2.2, p.1.2))
      {p | a < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 < z} := by
  let gR := fun r => g (-r)
  let QR := fun r x => Q (-r) x - (1 / 2) * traceTimeDerivMetric I g (-r) x
  have hgR := contMDiffOn_reverse_metric g hg
  have hQR := contMDiffOn_reverse_potential_adjoint q₀ g hJ₀ hg Q hQ
  have hJ₀R : IsOpen (Neg.neg ⁻¹' J₀) := hJ₀.preimage continuous_neg
  have hJR : IsOpen (Neg.neg ⁻¹' J) := hJ.preimage continuous_neg
  have hKR : Icc (-z) (-a) ⊆ Neg.neg ⁻¹' J := by
    intro r hr
    exact hKJ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hJJR : Neg.neg ⁻¹' J ⊆ Neg.neg ⁻¹' J₀ := fun _ hr => hJJ₀ hr
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  let c := (p.2.1 + p.1.1) / 2
  let k := (p.2.1 + c) / 2
  let l := (c + p.1.1) / 2
  have hsc : p.2.1 < c := by dsimp only [c]; linarith [hp.2.1]
  have hct : c < p.1.1 := by dsimp only [c]; linarith [hp.2.1]
  have hsk : p.2.1 < k := by dsimp only [k]; linarith
  have hkc : k < c := by dsimp only [k]; linarith
  have hcl : c < l := by dsimp only [l]; linarith
  have hlt : l < p.1.1 := by dsimp only [l]; linarith
  have hc : c ∈ Icc a z := ⟨hp.1.le.trans hsc.le, hct.le.trans hp.2.2.le⟩
  obtain ⟨F, heF, hF⟩ := d.correctedKernel_compact_family_smooth b q₀ g hJ₀ hJ hg
    Q hQ hN hKJ hJJ₀ hc hcl (hlt.trans hp.2.2)
  have hcR : -c ∈ Icc (-z) (-a) := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  obtain ⟨G, heG, hG⟩ := dR.correctedKernel_compact_family_smooth b q₀ gR hJ₀R hJR hgR
    QR hQR hN hKR hJJR hcR (neg_lt_neg hkc) (neg_lt_neg (hp.1.trans hsk))
  let Ω : Set ((ℝ × M) × (ℝ × M)) :=
    (Ioo l z ×ˢ univ) ×ˢ (Ioo a k ×ˢ univ)
  have hΩ : IsOpen Ω := (isOpen_Ioo.prod isOpen_univ).prod (isOpen_Ioo.prod isOpen_univ)
  have hpΩ : p ∈ Ω := ⟨⟨⟨hlt, hp.2.2⟩, mem_univ _⟩, ⟨⟨hp.1, hsk⟩, mem_univ _⟩⟩
  have hF' : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, C(M, ℝ)) ∞ (fun q => F q.1.1 q.1.2) Ω :=
    hF.comp contMDiffOn_fst (fun q hq => ⟨Ioo_subset_Icc_self hq.1.1, mem_univ _⟩)
  have hmap : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (𝓘(ℝ, ℝ).prod I) ∞ (fun q : (ℝ × M) × (ℝ × M) => (-q.2.1, q.2.2)) :=
    contMDiff_snd.fst.neg.prodMk contMDiff_snd.snd
  have hG' : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, C(M, ℝ)) ∞ (fun q => G (-q.2.1) q.2.2) Ω :=
    hG.comp hmap.contMDiffOn (fun q hq =>
      ⟨⟨(neg_le_neg hq.2.1.2.le), (neg_le_neg hq.2.1.1.le)⟩, mem_univ _⟩)
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g c)
  have hpair := ContinuousMap.contMDiffOn_integral_pairing μ hF' hG'
  refine ⟨Ω, hΩ, hpΩ, (hpair.mono inter_subset_right).congr ?_⟩
  intro q hq
  have hs : q.2.1 ∈ Icc a z := ⟨hq.1.1.le, hq.1.2.1.le.trans hq.1.2.2.le⟩
  have ht : q.1.1 ∈ Icc a z := ⟨hs.1.trans hq.1.2.1.le, hq.1.2.2.le⟩
  have hsc' : q.2.1 < c := hq.2.2.1.2.trans hkc
  have hct' : c < q.1.1 := hcl.trans hq.2.1.1.1
  rw [(d.correctedKernel_composition b q₀ g hJ₀ hJ hg Q
    hQ hN hKJ hJJ₀ hs hc ht hsc' hct' q.2.2 q.1.2).2]
  apply integral_congr_ae
  filter_upwards with v
  rw [heF q.1.1 (Ioo_subset_Icc_self hq.2.1.1) q.1.2 v,
    heG (-q.2.1) ⟨neg_le_neg hq.2.2.1.2.le, neg_le_neg hq.2.2.1.1.le⟩ q.2.2 v]
  rw [d.correctedKernel_potential_adjoint_reciprocity b q₀ g hJ₀ hJ hg Q hQ dR hN hKJ hJJ₀
    hs hc hsc' q.2.2 v]

end HeatParametrix
