/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMassChildren
import RicciFlow.Bamler.Structure.IntermediateTransportSliceMass
import RicciFlow.Bamler.Volume.OriginalNoncollapseInterval
import RicciFlow.Bamler.Entropy.ParabolicBallLower
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Analysis.Parabolic.BoundRadiusSpatial

/-! # Entropy noncollapsing at the pole time

Proof of `SliceChartGramPointNoncollapseStatement`. For `x ∈ B_t(q, s/5)` and
`r = ρ s`: the curvature radius at `(x, t)` exceeds `4 r` (triangle inequality for
the radius); `(x, t)` lies in the P-star ball `P*(q, t; s)` (transport contraction),
so the central entropy bound at `(q, t)` controls `N_{x,t}(r²)`
(`pointedNashEntropy_ge_of_mem_kernelParabolicBall`); Bamler's scalar-controlled
noncollapsing then gives `vol_t B_t(x, r) ≥ c e^{-B} r⁴`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Transport RicciFlow.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The noncollapsing coefficient `c(A, ρ)`. -/
def sliceChartGramPointNoncollapseConstant (A ρ : ℝ) : ℝ :=
  noncollapseVolumeConstant 4 * Real.exp (-parabolicBallNashLowerBudget 4 A) * ρ ^ 4

/-- Entropy noncollapsing of the balls `B_t(x, ρ s)`, `x ∈ B_t(q, s/5)`. -/
theorem sliceChartGramPointNoncollapse :
    SliceChartGramPointNoncollapseStatement.{u, uE} := by
  intro A ρ hρ
  refine ⟨sliceChartGramPointNoncollapseConstant A ρ, 1 / 2, ?_, by norm_num, ?_⟩
  · unfold sliceChartGramPointNoncollapseConstant
    have := noncollapseVolumeConstant_pos 4
    have := hρ.1
    positivity
  intro E _ _ _ hE X hX hreg q t η s ht hη hs hks hcurv hent x hx
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  have hs0 : 0 < s := hs.1
  have hηpos : 0 < η := hη.1
  have hdimpos : 0 < Module.finrank ℝ E := by omega
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hdimpos⟩
  have hS : IsSolutionOn S := X.data.isSolution
  have hJ : Icc a X.time ⊆ X.domain.regular := by rw [hX]; exact hreg
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a X.time ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have htb : t ≤ X.time := by rw [hX]; linarith only [ht.2]
  have hinv : 2 ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hηpos]
    linarith only [hη.2]
  have hks' : a ≤ t - η⁻¹ * s ^ 2 := hks
  have hmul : 2 * s ^ 2 ≤ η⁻¹ * s ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg s)
  have hs2 : 0 < s ^ 2 := by positivity
  have hks2 : a ≤ t - 2 * s ^ 2 := by linarith only [hks', hmul]
  have hat : a ≤ t := by linarith only [hks2, hs2]
  -- The central entropy bound at scale `s²`.
  have hm := pointedNashEntropy_antitoneOn_scale S hS X.isKernel hg htb
    (fun r hr => hflow ⟨hr.1, hr.2.trans_le htb⟩)
    (fun r hr => hcarrier ⟨hr.1, hr.2.trans htb⟩) hdimpos q
  have hNq : -A ≤ pointedNashEntropy g K (t - s ^ 2) t q := by
    have h1 : s ^ 2 ∈ Ioc (0 : ℝ) (t - a) := ⟨hs2, by linarith only [hks2, hs2]⟩
    have h2 : η⁻¹ * s ^ 2 ∈ Ioc (0 : ℝ) (t - a) :=
      ⟨by linarith only [hmul, hs2], by linarith only [hks']⟩
    have hh : pointedNashEntropy g K (t - η⁻¹ * s ^ 2) t q ≤
        pointedNashEntropy g K (t - s ^ 2) t q :=
      hm h1 h2 (by linarith only [hmul, hs2])
    have hent' : -A ≤ pointedNashEntropy g K (t - η⁻¹ * s ^ 2) t q := hent
    exact hent'.trans hh
  -- `(x, t)` lies in the P-star ball `P*(q, t; s)`.
  have hSR : ∀ r ∈ Ioo a X.time, ∀ (y : X.data.M) (w : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (S.base.metric r) y w w ≤
        deriv (fun s => (S.base.metric s).inner y w w) r := by
    intro r hr y w
    have hh := (metricDerivAt S X.data.isSolution ⟨r, hflow hr⟩ y w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  let p : SlabPoint X.data.M a X.time := (q, ⟨t, hat, htb⟩)
  let p' : SlabPoint X.data.M a X.time := (x, ⟨t, hat, htb⟩)
  have hbase : a ≤ t - s ^ 2 := by linarith only [hks2, hs2]
  have hcontract := distanceAt_mono g K X.isKernel hg hSR p p' hbase
    (sub_le_self t hs2.le) le_rfl le_rfl
  have hsame := distanceAt_same_time g K X.isKernel p p' rfl
  have hdx : (riemannianEDistOf (g t) q x).toReal < s / 5 :=
    ENNReal.toReal_lt_of_lt_ofReal hx
  let R : ℝ≥0 := ⟨s, hs0.le⟩
  have hR2 : R ^ 2 = ⟨s ^ 2, sq_nonneg s⟩ := NNReal.eq (by simp only [NNReal.coe_pow]; rfl)
  have hz : (x, t) ∈ kernelParabolicBall X.isKernel (q, t) R := by
    unfold kernelParabolicBall
    rw [hR2]
    refine ⟨hbase, htb, sub_le_self t hs2.le, htb, le_add_of_nonneg_right hs2.le, ?_⟩
    exact (hcontract.trans_eq hsame).trans_lt (hdx.trans (by change s / 5 < s; linarith only [hs0]))
  have hrρ : ρ * s ∈ Ioc (0 : ℝ) ((R : ℝ) / 2) := by
    refine ⟨mul_pos hρ.1 hs0, ?_⟩
    change ρ * s ≤ s / 2
    nlinarith only [hρ.2, hs0]
  have hNx := pointedNashEntropy_ge_of_mem_kernelParabolicBall S hS X.isKernel hg hflow
    hcarrier (q, t) (x, t) R hs0 hks2 hz hrρ hNq
  -- The curvature radius at `(x, t)` exceeds `4 ρ s`.
  have htri : ∀ (u : ℝ) (y₁ y₂ y₃ : X.data.M),
      riemannianEDistOf (g u) y₁ y₃ ≤
        riemannianEDistOf (g u) y₁ y₂ + riemannianEDistOf (g u) y₂ y₃ :=
    fun u => riemannianEDistOf_triangle (g u)
  have hrad : curvatureRadius S q t ≤ curvatureRadius S x t + riemannianEDistOf (g t) q x :=
    parabolicBoundRadius_le_add_dist htri q x t
  have hρs0 : 0 < ρ * s := mul_pos hρ.1 hs0
  have hradius : ENNReal.ofReal (4 * (ρ * s)) < curvatureRadius S x t := by
    by_contra hle'
    have hle := not_lt.mp hle'
    have hlt : ENNReal.ofReal s < ENNReal.ofReal (4 * (ρ * s) + s / 5) := by
      calc ENNReal.ofReal s ≤ curvatureRadius S x t + riemannianEDistOf (g t) q x :=
            hcurv.trans hrad
        _ < ENNReal.ofReal (4 * (ρ * s)) + ENNReal.ofReal (s / 5) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) hle hx
        _ = ENNReal.ofReal (4 * (ρ * s) + s / 5) :=
            (ENNReal.ofReal_add (by linarith only [hρs0]) (by linarith only [hs0])).symm
    have hh := (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρs0, hs0])).mp hlt
    nlinarith only [hh, hρ.2, hs0]
  have hb := isCurvatureRadius_of_lt S (by linarith only [hρs0] : 0 < 4 * (ρ * s)) hradius
  have hn4 : ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 = 16 := by rw [hE]; norm_num
  have hscalar (y : X.data.M) (hy : y ∈ riemannianBallOf (g t) x (ρ * s)) :
      metricScalarAt (g t) y ≤ (ρ * s)⁻¹ ^ 2 := by
    have hyR : y ∈ riemannianBallOf (g t) x (4 * (ρ * s)) :=
      lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (by linarith only [hρs0]))
    have hc : curvDerivNorm 0 (g t) y ≤ (4 * (ρ * s))⁻¹ ^ 2 := by
      change Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) y 4 (S.base.rm04 t y)) ≤ _
      have htime : |t - t| ≤ (4 * (ρ * s)) ^ 2 := by
        simpa only [sub_self, abs_zero] using sq_nonneg (4 * (ρ * s))
      exact hb.2 t (hcarrier ⟨hat, htb⟩) htime y hyR
    have hρs : 0 < ρ * s := mul_pos hρ.1 hs0
    calc metricScalarAt (g t) y ≤ |metricScalarAt (g t) y| := le_abs_self _
      _ ≤ ((Module.finrank ℝ E : ℕ) : ℝ) ^ 2 * curvDerivNorm 0 (g t) y :=
        abs_scalar_le_curvDerivNorm _ _
      _ ≤ 16 * (4 * (ρ * s))⁻¹ ^ 2 := by rw [hn4]; gcongr
      _ = (ρ * s)⁻¹ ^ 2 := by field_simp; norm_num
  have hρsq : (ρ * s) ^ 2 ≤ s ^ 2 := by
    have hle : ρ * s ≤ s := by nlinarith only [hρ.2, hs0]
    exact pow_le_pow_left₀ hρs0.le hle 2
  have hv := volume_ball_ge_entropy_of_scalar_le S hS X.isKernel hg hflow hcarrier
    (mul_pos hρ.1 hs0) (le_trans hbase (by linarith only [hρsq]))
    htb hdimpos x hscalar
  rw [hE] at hv
  apply ENNReal.ofReal_le_of_le_toReal
  refine le_trans ?_ hv
  unfold sliceChartGramPointNoncollapseConstant
  have hexp : Real.exp (-parabolicBallNashLowerBudget 4 A) ≤
      Real.exp (pointedNashEntropy S.family.metric X.kernel (t - (ρ * s) ^ 2) t x) := by
    have hNx' : -parabolicBallNashLowerBudget 4 A ≤
        pointedNashEntropy S.family.metric X.kernel (t - (ρ * s) ^ 2) t x := by
      rw [← hE]; exact hNx
    exact Real.exp_le_exp.mpr hNx'
  have hnc := noncollapseVolumeConstant_pos 4
  calc noncollapseVolumeConstant 4 * Real.exp (-parabolicBallNashLowerBudget 4 A) * ρ ^ 4 *
        s ^ 4
      = noncollapseVolumeConstant 4 * Real.exp (-parabolicBallNashLowerBudget 4 A) *
          (ρ * s) ^ 4 := by ring
    _ ≤ _ := by gcongr

end RicciFlow.Bamler.Structure
