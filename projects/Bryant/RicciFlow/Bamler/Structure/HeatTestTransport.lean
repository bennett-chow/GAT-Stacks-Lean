/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarEntropy
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Analysis.Heat.Evolving.KernelHarnackMonotonicity

/-! # Transporting smooth heat tests of the scalar soliton identity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem kernelEvolution_add_one
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (x : M) :
    kernelEvolution g K s (fun y => φ y + 1) t x = kernelEvolution g K s φ t x + 1 := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate has hst htb x
  rw [hK.kernelEvolution_eq_integral has hst htb x,
    hK.kernelEvolution_eq_integral has hst htb x,
    integral_add (hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const 1), integral_const]
  simp

/-- The heat-test transport inequality in Bamler III `eq_hW_hW`, including
the initial kernel face. Only the lower test bound `φ≥-1` is needed;
no entropy, connectedness, or positive-dimension hypothesis is imposed. -/
theorem heat_test_scalar_defect_le_later_add_W_increment
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hTb : T ≤ b) (hs : s ∈ Ico a T) (ht : t ∈ Ico s T) (p : M)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφlower : ∀ x, -1 ≤ φ x) (W : ℝ) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
    let ν := fun r => conjugateKernelMeasure S.base.metric K T p r
    (∫ x, φ x * (w s x - W) ∂ν s) ≤
      (∫ x, kernelEvolution S.base.metric K s φ t x * (w t x - W) ∂ν t) +
        densityWEntropy (S.base.metric t) (T - t) (fun x => K p T x t) -
        densityWEntropy (S.base.metric s) (T - s) (fun x => K p T x s) := by
  let f := fun r => kernelPotential S.base.metric K r T p
  let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
  let ν := fun r => conjugateKernelMeasure S.base.metric K T p r
  let h := kernelEvolution S.base.metric K s φ
  let F := fun r => ∫ x, h r x * (w r x - W) ∂ν r
  let E := fun r => densityWEntropy (S.base.metric r) (T - r) (fun x => K p T x r)
  let m := kernelEvolution S.base.metric K s φ T p
  let ψ := fun x => φ x + 1
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := hφ.add contMDiff_const
  have hψpos (x : M) : 0 ≤ ψ x := by dsimp only [ψ]; linarith only [hφlower x]
  have hK' := hK.restrict hg le_rfl (hs.1.trans_lt hs.2) hTb
  have hg' := hg.mono le_rfl hTb
  have hmono := harnackPairing_antitoneOn S hS hflow hg' hK' le_rfl hs hψ hψpos p
  have hpair (r : ℝ) (hr : r ∈ Ico s T) :
      harnackPairing S K p T s ψ (T - r) = F r + W * m + E r := by
    have har : a ≤ r := hs.1.trans hr.1
    let : IsProbabilityMeasure (ν r) := hK.isProbabilityMeasure_conjugate har hr.2.le hTb p
    have hf := kernelPotential_contMDiff hK har hr.2 hTb p
    have hw : Continuous (w r) :=
      (perelmanDifferentialBracket_contMDiff (S.base.metric r) (T - r) hf).continuous
    have hh : Continuous (h r) :=
      (hK.solvesContinuousData s ⟨hs.1, hs.2.trans_le hTb⟩ φ
        hφ.continuous).continuous.comp_continuous
        (continuous_const.prodMk continuous_id)
        (fun x => ⟨⟨hr.1, hr.2.le.trans hTb⟩, mem_univ x⟩)
    have hi {v : M → ℝ} (hc : Continuous v) : Integrable v (ν r) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmass : (∫ x, h r x ∂ν r) = m := by
      rw [← hK.kernelEvolution_eq_integral har hr.2.le hTb p]
      exact kernelEvolution_evolution hK ⟨hs.1, hs.2.trans_le hTb⟩
        ⟨hr.1, hr.2.trans_le hTb⟩ ⟨hr.2.le, hTb⟩ hφ.continuous p
    have hconvert : harnackPairing S K p T s ψ (T - r) =
        ∫ x, (h r x + 1) * w r x ∂ν r := by
      have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x r) :=
        (hK.smooth.contMDiff_spatial har hr.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
      dsimp only [harnackPairing]
      simp only [sub_sub_cancel]
      dsimp only [ν]
      rw [conjugateKernelMeasure_of_lt S.base.metric K hr.2,
        integral_withDensity_eq_integral_toReal_smul
          hu.continuous.measurable.ennreal_ofReal (by simp)]
      apply integral_congr_ae
      filter_upwards with x
      rw [terminalV_eq_kernel_bracket_mul_density S hK har hr.2 hTb p x]
      rw [kernelEvolution_add_one hK hs.1 hr.1 (hr.2.le.trans hTb) hφ.continuous x]
      simp only [ENNReal.toReal_ofReal (hK.positive r T har hr.2 hTb p x).le, smul_eq_mul]
      change w r x * K p T x r * (h r x + 1) = K p T x r * ((h r x + 1) * w r x)
      ring
    rw [hconvert]
    have heq (x : M) :
        (h r x + 1) * w r x = h r x * (w r x - W) + W * h r x + w r x := by
      ring
    simp_rw [heq]
    erw [integral_add ((hi (hh.mul (hw.sub continuous_const))).add ((hi hh).const_mul W)) (hi hw),
      integral_add (hi (hh.mul (hw.sub continuous_const))) ((hi hh).const_mul W),
      integral_const_mul]
    rw [hmass, integral_kernel_perelmanDifferentialBracket hK har hr.2 hTb p]
    rfl
  have hcomp := hmono
    (show T - t ∈ Ioc 0 (T - s) from ⟨sub_pos.mpr ht.2, sub_le_sub_left ht.1 T⟩)
    (show T - s ∈ Ioc 0 (T - s) from ⟨sub_pos.mpr hs.2, le_rfl⟩)
    (sub_le_sub_left ht.1 T)
  rw [hpair s ⟨le_rfl, hs.2⟩, hpair t ht] at hcomp
  have hb : F s ≤ F t + E t - E s := by linarith only [hcomp]
  simpa only [F, h, kernelEvolution_self] using hb

/-- Entropy values within `δ` of a common anchor give the `2δ` error
in Bamler III `eq_hW_hW`. -/
theorem heat_test_scalar_defect_le_later_add_entropy_error
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hTb : T ≤ b) (hs : s ∈ Ico a T) (ht : t ∈ Ico s T) (p : M)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφlower : ∀ x, -1 ≤ φ x)
    {W δ : ℝ}
    (hEs : |densityWEntropy (S.base.metric s) (T - s) (fun x => K p T x s) - W| ≤ δ)
    (hEt : |densityWEntropy (S.base.metric t) (T - t) (fun x => K p T x t) - W| ≤ δ) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
    let ν := fun r => conjugateKernelMeasure S.base.metric K T p r
    (∫ x, φ x * (w s x - W) ∂ν s) ≤
      (∫ x, kernelEvolution S.base.metric K s φ t x * (w t x - W) ∂ν t) + 2 * δ := by
  have hb := heat_test_scalar_defect_le_later_add_W_increment
    S hS hflow hg hK hTb hs ht p hφ hφlower W
  dsimp only at hb ⊢
  linarith only [hb, (abs_le.mp hEs).1, (abs_le.mp hEt).2]

end RicciFlow.Bamler.Structure
