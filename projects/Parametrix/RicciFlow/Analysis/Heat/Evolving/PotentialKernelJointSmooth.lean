/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreExistence
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialKernelAdjoint
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinCongr

import RicciFlow.Analysis.Heat.Evolving.NormalPotentialKernelJointSmooth
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCollar

/-!
# Exact original joint kernel smoothness with endpoint extensions

Forward and reverse compact families give actual joint interior smoothness.
A genuine larger-slab kernel and uniqueness provide smooth local extensions
at both original outer endpoints, proving the exact original density field.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix DifferentialGeometry.Geometry.Riemannian RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
variable [NeZero (Module.finrank ℝ E)]

/-- The original local metric and potential hypothesis produces a classical core with
simultaneous interior smoothness of both times and both spatial poles. -/
theorem exists_classicalPotentialKernelCore_with_joint_interior_smoothness
    (g : ℝ → SmoothRiemannianMetric I M) {a z : ℝ} (haz : a ≤ z)
    (hg : MetricFamilyLocallySmoothOn g a z) (Q : ℝ → M → ℝ)
    (hQ : PotentialLocallySmoothOn (I := I) Q a z) :
    ∃ K : KernelFunction M, IsClassicalPotentialKernelCore g Q a z K ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
        (kernelUncurry K) {p | a < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 < z} := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨Qext, hQext, heQ⟩ := exists_contMDiff_potential_extension hQ
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a z haz g hg
  let basis := stdOrthonormalBasis ℝ E
  have hcollar : Icc (a - ε / 2) (z + ε / 2) ⊆ Ioo (a - ε) (z + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas basis G isOpen_Ioo hG Qext
    hQext.contMDiffOn hcollar
  have hKJ : Icc a z ⊆ Ioo (a - ε / 2) (z + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let N := Module.finrank ℝ E + 4
  have hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hn := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  let K := d.kernelFunction basis (g a) G Qext N a z
  have hc : IsClassicalPotentialKernelCore g Q a z K :=
    (d.kernelFunction_potential_core basis (g a) G isOpen_Ioo isOpen_Ioo hG
      Qext hQext.contMDiffOn hN hKJ
      (Ioo_subset_Icc_self.trans hcollar)).congr_coefficients
        (fun t ht => (he t ht).symm) (fun t ht => (heQ ht).symm)
  let GR := fun r => G (-r)
  let QR := fun r x => Qext (-r) x - (1 / 2) * traceTimeDerivMetric I G (-r) x
  have hGR := contMDiffOn_reverse_metric G hG
  have hQR := contMDiffOn_reverse_potential_adjoint (g a) G isOpen_Ioo hG Qext hQext.contMDiffOn
  have hcollarR : Icc (-(z + ε / 2)) (-(a - ε / 2)) ⊆
      Neg.neg ⁻¹' Ioo (a - ε) (z + ε) := by
    intro r hr
    exact hcollar ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨dR⟩ := exists_normalParametrixAtlas basis GR
    (isOpen_Ioo.preimage continuous_neg) hGR QR hQR hcollarR
  have hflip : Neg.neg ⁻¹' Ioo (a - ε / 2) (z + ε / 2) =
      Ioo (-(z + ε / 2)) (-(a - ε / 2)) := by
    ext r
    change (a - ε / 2 < -r ∧ -r < z + ε / 2) ↔ (-(z + ε / 2) < r ∧ r < -(a - ε / 2))
    constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
  have dR' : NormalParametrixAtlas basis GR QR
      (Neg.neg ⁻¹' Ioo (a - ε) (z + ε)) (Neg.neg ⁻¹' Ioo (a - ε / 2) (z + ε / 2)) := by
    rw [hflip]
    exact dR
  exact ⟨K, hc, d.correctedKernel_potential_contMDiffOn_joint_interior basis (g a) G
    isOpen_Ioo isOpen_Ioo hG Qext hQext.contMDiffOn dR' hN hKJ (Ioo_subset_Icc_self.trans hcollar)⟩

/-- Every original classical core has genuine joint interior smoothness in
both times and both poles, by equality of the actual densities. -/
theorem IsClassicalPotentialKernelCore.contMDiffOn_joint_interior_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) {p | a < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.1.1 < b} := by
  by_cases hab : a ≤ b
  · obtain ⟨L, hL, hs⟩ := exists_classicalPotentialKernelCore_with_joint_interior_smoothness
      g hab hg Q hQ
    apply hs.congr
    intro p hp
    exact (hL.unique hK) ⟨hp.1.le, hp.2.1, hp.2.2.le⟩
  · intro p hp
    exact (hab (hp.1.le.trans (hp.2.1.le.trans hp.2.2.le))).elim

/-- The exact original KernelSmoothOn field, including genuine local
smooth extensions at both outer endpoints, follows for every original core.
The construction still explicitly uses an inner-product model. -/
theorem IsClassicalPotentialKernelCore.kernelSmoothOn_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) :
    KernelSmoothOn (I := I) K a b := by
  intro p hp
  obtain ⟨ε, hε, G, Qext, L, _, _, hQext, hG, hL, he⟩ :=
    hK.exists_collar (hp.1.trans (hp.2.1.le.trans hp.2.2)) hg hQ
  let U : Set ((ℝ × M) × (ℝ × M)) :=
    {q | a - ε < q.2.1 ∧ q.2.1 < q.1.1 ∧ q.1.1 < b + ε}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_snd.fst continuous_fst.fst).inter
      (isOpen_lt continuous_fst.fst continuous_const))
  have hpU : p ∈ U := ⟨by linarith [hp.1], hp.2.1, by linarith [hp.2.2]⟩
  exact ⟨U, hU.mem_nhds hpU, kernelUncurry L, hL.contMDiffOn_joint_interior_innerProduct hG hQext,
    fun _ hq => he hq.2⟩

end RicciFlow.Analysis.Heat.Evolving
