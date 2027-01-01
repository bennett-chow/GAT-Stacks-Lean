/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPseudolocality
import RicciFlow.Analysis.Heat.Evolving.KernelRicciEquation
import RicciFlow.Analysis.Parabolic.PotentialEvolution
import RicciFlow.Geometry.Flow.RicciFlow.ScalarPreservation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp Riccati control of the later-volume kernel mass

Bamler I arXiv:2008.07093v3, first claim in the proof of
`Thm_HK_Linfty_bound`: the scalar Riccati comparison yields the exact power
factor for adjoint evolution from the midpoint back to the original time.
The positive denominator is produced by the actual flow, and the comparison
uses the same actual kernel and its terminal-one evolution.

The scalar lower bound may have either sign. Both outer slab endpoints are
included; the density integral requires a positive gap, as the total kernel
function has no specified diagonal values. No connectedness is needed.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped ContDiff Manifold Topology

namespace RicciFlow.Bamler

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The sharp scalar comparison bounds the later-volume mass of the same
actual kernel by its exact Riccati power factor. Denominator positivity,
scalar preservation and adjoint terminal data are derived from the geometry. -/
theorem kernel_later_mass_le_rpow_of_initial_scalar_lower
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t Rmin : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.family.metric s) x) (y : M) :
    (∫ x, K x t y s ∂sliceVolume S.family.metric t) ≤
      (1 - (2 / (Module.finrank ℝ E : ℝ)) * Rmin * (t - s)) ^
        ((Module.finrank ℝ E : ℝ) / 2) := by
  let : Nonempty M := ⟨y⟩
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hcar : Icc s t ⊆ D.carrier :=
    fun q hq => hcarrier ⟨has.trans hq.1, hq.2.trans htb⟩
  have hreg : Ioo s t ⊆ D.regular :=
    fun q hq => hflow ⟨has.trans_lt hq.1, hq.2.trans_le htb⟩
  let d : ℝ → ℝ := fun q => 1 - (2 / n) * Rmin * (q - s)
  have hsc (q : ℝ) (hq : q ∈ Icc s t) :
      0 < d q ∧ ∀ z, Rmin / d q ≤ S.scalar q z :=
    scalar_lower_bound_slab S hS hcar hreg hR q hq
  have hpres := scalar_lower_bound_preserved S hS hcar hreg hR
  let β : ℝ → ℝ := fun q => d t ^ (n / 2) * d q ^ (-(n / 2))
  have hβpos (q : ℝ) (hq : q ∈ Icc s t) : 0 < β q :=
    mul_pos (Real.rpow_pos_of_pos (hsc t ⟨hst.le, le_rfl⟩).1 _)
      (Real.rpow_pos_of_pos (hsc q hq).1 _)
  have hdc : Continuous d := by dsimp only [d]; fun_prop
  have hβc : ContinuousOn β (Icc s t) :=
    continuousOn_const.mul
      (hdc.continuousOn.rpow_const (fun q hq => Or.inl (hsc q hq).1.ne'))
  have hβd (q : ℝ) (hq : q ∈ Icc s t) :
      HasDerivAt β ((Rmin / d q) * β q) q := by
    have hd : HasDerivAt d (-((2 / n) * Rmin)) q := by
      simpa only [d, Pi.sub_apply, id_eq, mul_one, zero_sub] using!
        (hasDerivAt_const q (1 : ℝ)).sub
          (((hasDerivAt_id q).sub_const s).const_mul ((2 / n) * Rmin))
    have hp := (hd.rpow_const (p := -(n / 2)) (Or.inl (hsc q hq).1.ne')).const_mul
      (d t ^ (n / 2))
    have he :
        d t ^ (n / 2) *
          (-((2 / n) * Rmin) * (-(n / 2)) * d q ^ (-(n / 2) - 1)) =
        (Rmin / d q) * β q := by
      rw [Real.rpow_sub (hsc q hq).1, Real.rpow_one]
      dsimp only [β]
      field_simp [hn.ne', (hsc q hq).1.ne']
    rw [he] at hp
    exact hp
  have hβt : β t = 1 := by
    dsimp only [β]
    rw [Real.rpow_neg (hsc t ⟨hst.le, le_rfl⟩).1.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos (hsc t ⟨hst.le, le_rfl⟩).1 _).ne'
  have hβs : β s = d t ^ (n / 2) := by
    have hds : d s = 1 := by simp only [d, sub_self, mul_zero, sub_zero]
    simp only [β, hds, Real.one_rpow, mul_one]
  have hKst := hK.restrict hg has hst htb
  have hgst := hg.mono has htb
  have hA := (Pseudolocality.analyticOutputs_of_full_kernel hKst hst hgst).adjointData
  have hvol (q : ℝ) (hq : q ∈ Icc s t) (z : M) :
      volumeRateWithin S.family.metric s t q z = -S.scalar q z :=
    Pseudolocality.ricci_volumeRateWithin_eq_neg_scalar S hS hst hcar hreg hgst hq z
  let u : ℝ → M → ℝ := fun q z =>
    Pseudolocality.adjointEvolution S.family.metric K t (fun _ => 1) (-q) z
  let v : ℝ → M → ℝ := fun q _ => β (-q)
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨fun q => S.family.metric (-q), fun q => LeviCivita (S.family.metric (-q)),
      fun q => LeviCivita_isMetricCompatible (S.family.metric (-q))⟩
  have hd := hA t ⟨hst, le_rfl⟩ (fun _ => 1) continuous_const
  have hrev (q : ℝ) (hq : q ∈ Ioo (-t) (-s)) : -q ∈ Ioo s t :=
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have htime (q : ℝ) (hq : q ∈ Ioo (-t) (-s)) (z : M) :
      HasDerivAt (fun r => u r z)
        (laplacianAt G q (u q) z + volumeRateWithin S.family.metric s t (-q) z * u q z) q := by
    have hq' := hrev q hq
    have hh := (hd.2.2.1 (-q) ⟨hq'.1.le, hq'.2⟩ z).hasDerivAt
      (Icc_mem_nhds hq'.1 hq'.2)
    convert hh.comp q (hasDerivAt_neg q) using 1
    · rfl
    · dsimp only [u, G, laplacianAt, sliceLaplacian]
      ring
  have huc : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Icc (-t) (-s) ×ˢ univ) := by
    apply hd.1.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    intro p hp
    change (-p.1, p.2) ∈ Icc s t ×ˢ univ
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  have hus (q : ℝ) (hq : q ∈ Ioo (-t) (-s)) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (u q) := by
    exact (hd.2.2.2.2 contMDiff_const).of_le (by decide) |>.comp_contMDiff
      ((contMDiff_const (c := -q)).prodMk contMDiff_id)
      (fun _ => ⟨⟨(hrev q hq).1.le, (hrev q hq).2.le⟩, mem_univ _⟩)
  have hvc : ContinuousOn (fun p : ℝ × M => v p.1 p.2)
      (Icc (-t) (-s) ×ˢ univ) := by
    apply hβc.comp continuous_fst.neg.continuousOn
    intro p hp
    change -p.1 ∈ Icc s t
    exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
  have hvd (q : ℝ) (hq : q ∈ Ioo (-t) (-s)) (z : M) :
      HasDerivAt (fun r => v r z) (-(Rmin / d (-q)) * v q z) q := by
    convert (hβd (-q) ⟨(hrev q hq).1.le, (hrev q hq).2.le⟩).comp q
      (hasDerivAt_neg q) using 1
    · rfl
    · dsimp only [v]
      ring
  have hvl (q : ℝ) (z : M) : laplacianAt G q (v q) z = 0 := by
    simp only [v, laplacianAt, laplacian_const]
  have hbound := DifferentialGeometry.Analysis.Parabolic.compact_potential_le
    G (-t) (-s) (-Rmin) (fun q z => -volumeRateWithin S.family.metric s t (-q) z)
    u v huc hvc hus (fun _ _ => contMDiff_const)
    (fun q hq z => (htime q hq z).differentiableAt)
    (fun q hq z => (hvd q hq z).differentiableAt)
    (fun q hq z => by
      rw [hvol (-q) ⟨(hrev q hq).1.le, (hrev q hq).2.le⟩ z, neg_neg, neg_neg]
      exact hpres (-q) ⟨(hrev q hq).1.le, (hrev q hq).2.le⟩ z)
    (fun q hq z => by
      rw [(htime q hq z).deriv, (hvd q hq z).deriv, hvl q z,
        hvol (-q) ⟨(hrev q hq).1.le, (hrev q hq).2.le⟩ z]
      have hp := mul_nonneg
        (sub_nonneg.mpr ((hsc (-q) ⟨(hrev q hq).1.le, (hrev q hq).2.le⟩).2 z))
        (hβpos (-q) ⟨(hrev q hq).1.le, (hrev q hq).2.le⟩).le
      change 0 ≤ (S.scalar (-q) z - Rmin / d (-q)) * β (-q) at hp
      dsimp only [v]
      nlinarith only [hp])
    (fun z => by simp [u, v, Pseudolocality.adjointEvolution, hβt])
  have h := hbound (-s) ⟨neg_le_neg hst.le, le_rfl⟩ y
  simpa only [u, v, neg_neg, Pseudolocality.adjointEvolution, ite_eq_right hst.ne,
    mul_one, hβs, n, d] using h

end RicciFlow.Bamler
