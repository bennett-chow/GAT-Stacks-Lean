/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPerelmanEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedHeat
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-!
# The actual adjoint equation of the same kernel's entropy density

The canonical potential and actual conjugate heat equation produce the local
entropy source. Pairing with the same forward heat evolution gives the signed
weighted entropy derivative on the original interval.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual entropy density has precisely the energy-curvature source,
including the canonical dimension term, in the true evolving-volume adjoint. -/
theorem terminalEntropy_heatAdjoint {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T t : ℝ} (hreg : Ioo a b ⊆ D.regular)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (ht : t ∈ Ioo a T) (p x : M) :
    let f := terminalPotential (Module.finrank ℝ E) K p T (T - t)
    heatAdjoint S.base.metric (fun r y =>
      terminalPotential (Module.finrank ℝ E) K p T (T - r) y *
        terminalDensity K p T (T - r) y) t x =
      (S.base.metric t).inner x (gradientFun (S.base.metric t) f x)
        (gradientFun (S.base.metric t) f x) * terminalDensity K p T (T - t) x +
      (S.scalar t x - (Module.finrank ℝ E : ℝ) / (2 * (T - t))) *
        terminalDensity K p T (T - t) x := by
  have hτ : T - t ∈ Ioo 0 (T - a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let u := terminalDensity K p T
  let f := terminalPotential (Module.finrank ℝ E) K p T
  have hu := terminalDensity_isHeatPotOn S hS hreg hK hT hτ p
  have hf := terminalPotential_hasDerivAt S hS hreg hK hT hτ p x
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f (T - t)) :=
    (terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨hτ.1, hτ.2.le⟩, mem_univ y⟩)
  have he := conjugate_heat_mul_eq_potential_drift
    (reverseFamily (flowG S) T) (fun r y => S.scalar (T - r) y) f u
    (Module.finrank ℝ E) hτ.1 x hf.differentiableAt
    (by simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_mul] using hu.equation _ hτ x)
    (hfs.contMDiffAt.of_le (by simp))
    ((hu.sliceSmooth _ ((RealTimeInterval.openInterval 0 (T - a) (T - t) hτ).regular_subset
      hτ)).contMDiffAt.of_le (by simp))
    (terminalDensity_pos hK hT ⟨hτ.1, hτ.2.le⟩ p x)
  rw [heatAdjoint_reverse_eq S hS T (fun r y => f r y * u r y)
    (hreg ⟨ht.1, ht.2.trans_le hT⟩) x]
  dsimp only [laplacianAt, gradientAt, reverseFamily, flowG, SolutionFamily.connection,
    SolutionFamily.metric, sub_sub_cancel] at he
  rw [hf.deriv] at he
  dsimp only [u, f, sliceLaplacian] at he
  simp only [sub_sub_cancel] at he
  dsimp only [u, f, terminalPotential, SolutionOn.scalar, SolutionFamily.scalar] at he ⊢
  simp only [LeviCivita_eq_leviCivitaConnectionOfMetric] at he ⊢
  convert he using 1
  ring

/-- The signed entropy pairing differentiates to the actual local entropy
source against the same forward heat weight. -/
theorem entropyPairing_hasDerivAt_integral {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T) (hτ : τ ∈ Ioo 0 (T - s₀))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    let g := S.base.metric (T - τ)
    HasDerivAt (entropyPairing S.base.metric K p T s₀ φ)
      (∫ x, ((g.inner x (gradientFun g f x) (gradientFun g f x) + S.scalar (T - τ) x) *
        terminalDensity K p T τ x - (Module.finrank ℝ E : ℝ) / (2 * τ) *
        terminalDensity K p T τ x) * kernelEvolution S.base.metric K s₀ φ (T - τ) x
        ∂sliceVolume S.base.metric (T - τ)) τ := by
  let v := fun r y => terminalPotential (Module.finrank ℝ E) K p T (T - r) y *
    terminalDensity K p T (T - r) y
  have hm : MapsTo (fun q : ℝ × M => (T - q.1, q.2))
      (Ioo s₀ T ×ˢ univ) (Ioc 0 (T - a) ×ˢ univ) := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1, hs.1]⟩, hq.2⟩
  have hrev : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (T - q.1, q.2)) (Ioo s₀ T ×ˢ univ) :=
    (contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo s₀ T ×ˢ univ) :=
    ((terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp hrev hm).mul
      ((terminalDensity_contMDiffOn hK.smooth hT p).comp hrev hm)
  have hd := heat_weight_pairing_hasDerivAt hg hK hs hT
    (t := T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ hφ hv
  have hd' := hd.comp_const_sub T τ
  simp only [v, sub_sub_cancel] at hd'
  change HasDerivAt (entropyPairing S.base.metric K p T s₀ φ) _ τ at hd'
  apply hd'.congr_deriv
  simp only [neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [terminalEntropy_heatAdjoint S hS hreg hK hT
    ⟨by linarith [hτ.2, hs.1], by linarith [hτ.1]⟩ p x]
  simp only [sub_sub_cancel]
  ring

/-- The exact original signed weighted entropy derivative. The conserved test
mass is the value of the same forward heat evolution at the terminal pole. -/
theorem entropyPairing_hasDerivAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T) (hτ : τ ∈ Ioo 0 (T - s₀))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    let f := terminalPotential (Module.finrank ℝ E) K p T τ
    let g := S.base.metric (T - τ)
    HasDerivAt (entropyPairing S.base.metric K p T s₀ φ)
      ((∫ x, (g.inner x (gradientFun g f x) (gradientFun g f x) + S.scalar (T - τ) x) *
        terminalDensity K p T τ x * kernelEvolution S.base.metric K s₀ φ (T - τ) x
        ∂sliceVolume S.base.metric (T - τ)) -
        (Module.finrank ℝ E : ℝ) * kernelEvolution S.base.metric K s₀ φ T p / (2 * τ)) τ := by
  have hτa : τ ∈ Ioc 0 (T - a) := ⟨hτ.1, by linarith [hτ.2, hs.1]⟩
  have hf := (terminalPotential_contMDiffOn hK hT p (Module.finrank ℝ E)).comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hτa, mem_univ y⟩)
  have hu := (terminalDensity_contMDiffOn hK.smooth hT p).comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hτa, mem_univ y⟩)
  have hh := (hK.smoothInitial s₀ ⟨hs.1, hs.2.trans_le hT⟩ φ hφ).comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id)
    (fun y => ⟨⟨show s₀ ≤ T - τ by linarith [hτ.2], show T - τ ≤ b by linarith [hτ.1]⟩,
      mem_univ y⟩)
  let : IsFiniteMeasure (sliceVolume S.base.metric (T - τ)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric (T - τ))
  have hi {w : M → ℝ} (hw : Continuous w) : Integrable w (sliceVolume S.base.metric (T - τ)) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE := hi ((((normGradSqFun_continuous (S.base.metric (T - τ)) hf).add
    (metricScalar_smooth (S.base.metric (T - τ))).continuous).mul hu.continuous).mul hh.continuous)
  have hM := hi (hu.continuous.mul hh.continuous)
  apply (entropyPairing_hasDerivAt_integral S hS hreg hg hK hT hs hτ hφ p).congr_deriv
  calc
    _ = (∫ x, ((S.base.metric (T - τ)).inner x
        (gradientFun (S.base.metric (T - τ)) (terminalPotential (Module.finrank ℝ E) K p T τ) x)
        (gradientFun (S.base.metric (T - τ)) (terminalPotential (Module.finrank ℝ E) K p T τ) x) +
          S.scalar (T - τ) x) * terminalDensity K p T τ x *
          kernelEvolution S.base.metric K s₀ φ (T - τ) x ∂sliceVolume S.base.metric (T - τ)) -
        (Module.finrank ℝ E : ℝ) / (2 * τ) *
          (∫ x, terminalDensity K p T τ x * kernelEvolution S.base.metric K s₀ φ (T - τ) x
            ∂sliceVolume S.base.metric (T - τ)) := by
      rw [← integral_const_mul]
      erw [← integral_sub hE (hM.const_mul _)]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_def, Function.uncurry, id_eq,
        normGradSqFun, SolutionOn.scalar, SolutionFamily.scalar]
      have hgrad (w : M → ℝ) : gradientFun (S.base.metric (T - τ)) w x =
          gradFun (S.base.metric (T - τ)) w x := by rfl
      rw [hgrad]
      ring
    _ = _ := by
      rw [terminalDensity_heat_mass hK hT hs ⟨hτ.1, hτ.2.le⟩ hφ.continuous p]
      ring

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
