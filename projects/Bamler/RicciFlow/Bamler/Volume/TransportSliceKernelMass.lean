/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.TransportSliceVolume
import RicciFlow.Bamler.Entropy.KernelUpperFromLowerData
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # A common later-pole measure bound for actual transport slices

A positive waiting buffer supplies scalar control; one Nash lower bound and a
positive terminal gap supply a uniform bound for the SAME original kernel.
The transport volume estimate and nonpositivity of the covering center's Nash
entropy then give Cr^n, uniformly in the centers. This is the smooth-source step
for the corrected common-measure route in III, arXiv:2009.03243v2,
`Lem_nu_Pstar_bound`. It deliberately retains the gap absent in the printed claim.
No regular-part density, singular-set nullity or supplied mass bound is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Volume

/-- One coefficient chosen before every flow, pole, covering center and radius.
L bounds the total backward span, δ the waiting time, and m the terminal gap. -/
def transportSliceKernelMassConstant (n : ℕ) (Y L δ m A Tminus Tplus α : ℝ) : ℝ :=
  (kernelBound n ((n : ℝ) * L / (2 * δ)) / m ^ ((n : ℝ) / 2) * Real.exp Y) *
    transportSliceVolumeConstant n A Tminus Tplus α

/-- The common coefficient is positive on its geometric parameter domain. -/
theorem transportSliceKernelMassConstant_pos {n : ℕ} (hn : 0 < n)
    (Y A Tminus Tplus : ℝ) {L δ m α : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (hm : 0 < m) (hα : 0 < α) :
    0 < transportSliceKernelMassConstant n Y L δ m A Tminus Tplus α := by
  have hk := kernelBound_pos hn (by positivity : 0 ≤ (n : ℝ) * L / (2 * δ))
  have hv := one_lt_transportSliceVolumeConstant n A Tminus Tplus hα
  unfold transportSliceKernelMassConstant
  exact mul_pos (mul_pos (div_pos hk (Real.rpow_pos_of_pos hm _)) (Real.exp_pos _))
    (zero_lt_one.trans hv)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    IsFiniteMeasure (sliceVolume g t) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)

private theorem common_kernel_transport_slice_bound [PreconnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) (p : M) (t : Icc a T) (htT : t.1 < T)
    {B : ℝ} (hB : 0 ≤ B) (hcap : ∀ x, K p T x t.1 ≤ B)
    (q : SlabPoint M a T) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hα : 0 < α)
    (hpast : a ≤ q.2.1 - (Tminus + α) * r ^ 2) :
    conjugateKernelMeasure S.base.metric K T p t.1
        {y : M | (y, t) ∈ transportNeighborhood S.base.metric K hK q
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} ≤
      ENNReal.ofReal (B * transportSliceVolumeConstant (Module.finrank ℝ E)
        A Tminus Tplus α * r ^ Module.finrank ℝ E) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let Ω := {y : M | (y, t) ∈ transportNeighborhood S.base.metric K hK q
    (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)}
  let N := (Function.update
    (fun τ => pointedNashEntropy S.base.metric K (q.2.1 - τ) q.2.1 q.1) 0 0)
      (Tminus * r ^ 2)
  have hN : N ≤ 0 := by
    by_cases hz : Tminus * r ^ 2 = 0
    · simp only [N, hz, Function.update_self, le_refl]
    · have hτ : 0 < Tminus * r ^ 2 :=
        lt_of_le_of_ne (mul_nonneg hTm (sq_nonneg r)) (Ne.symm hz)
      have hbound : Tminus * r ^ 2 ≤ q.2.1 - a := by
        nlinarith only [hpast, mul_pos hα (sq_pos_of_pos hr)]
      dsimp only [N]
      rw [Function.update_of_ne hz]
      exact pointedNashEntropy_nonpos S hS hK hg q.2.2.2
        (fun s hs => hflow ⟨hs.1, hs.2.trans_le q.2.2.2⟩)
        (fun s hs => hcarrier ⟨hs.1, hs.2.trans q.2.2.2⟩) ⟨hτ, hbound⟩ q.1
  have hvol := volume_transportNeighborhood_slice_le_entropy S hS hK hg hflow hcarrier
    q (Tplus := Tplus) hr hA hTm hα hpast hn t
  have hvpos := one_lt_transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus hα
  have he : Real.exp N ≤ 1 := Real.exp_le_one_iff.mpr hN
  have hvol' : (sliceVolume S.base.metric t.1).real Ω ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        r ^ Module.finrank ℝ E := by
    refine hvol.trans ?_
    change _ * Real.exp N * _ ≤ _
    calc
      _ ≤ transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α * 1 *
          r ^ Module.finrank ℝ E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
          (zero_lt_one.trans hvpos).le) (pow_nonneg hr.le _)
      _ = _ := by rw [mul_one]
  have hdom : conjugateKernelMeasure S.base.metric K T p t.1 ≤
      ENNReal.ofReal B • sliceVolume S.base.metric t.1 := by
    rw [conjugateKernelMeasure_of_lt _ _ htT, ← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hcap x))
  calc
    _ ≤ (ENNReal.ofReal B • sliceVolume S.base.metric t.1) Ω := hdom Ω
    _ = ENNReal.ofReal B * ENNReal.ofReal ((sliceVolume S.base.metric t.1).real Ω) := by
      rw [Measure.smul_apply, smul_eq_mul, ofReal_measureReal]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal
        (transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
          r ^ Module.finrank ℝ E) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hvol') _
    _ = _ := by rw [← ENNReal.ofReal_mul hB, mul_assoc]

/-- On the original interval, one later-pole measure assigns at most Cr^n to
EVERY actual transport slice in a time band separated from that pole. Waiting
and gap budgets, one initial Nash lower bound and the actual Ricci law supply
all density/volume estimates. The same constant works for all covering centers
and radii with the displayed past buffer, including zero past duration.
No caller connectedness, scalar estimate or analytic slab contract is required. -/
theorem conjugateKernelMeasure_transportNeighborhood_slice_le_on_interval
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {a u v T Y L δ m A Tminus Tplus α : ℝ}
    (hslab : Icc a T ⊆ D.carrier) (huv : u ≤ v)
    (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : T - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ T - v)
    (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hα : 0 < α)
    (hn : 0 < Module.finrank ℝ E) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K u T p) :
    let hKslab := hK a T (by linarith only [huv, hδ, hbuffer, hm, hgap]) hslab
    letI : PreconnectedSpace M :=
      hKslab.preconnectedSpace (by linarith only [huv, hδ, hbuffer, hm, hgap])
    ∀ (q : SlabPoint M a T) (r : ℝ), 0 < r →
      a ≤ q.2.1 - (Tminus + α) * r ^ 2 →
      ∀ (t : Icc a T), t.1 ∈ Icc u v →
        conjugateKernelMeasure S.base.metric K T p t.1
          {y : M | (y, t) ∈ transportNeighborhood S.base.metric K hKslab q
            (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} ≤
          ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
            Y L δ m A Tminus Tplus α * r ^ Module.finrank ℝ E) := by
  have haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
  let hKs := hK a T haT hslab
  let : PreconnectedSpace M := hKs.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨p⟩⟩
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hS := hflow.isSolutionOn_of_ordConnected hinterval haT hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab
  have hreg : Ioo a T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hregular
  have hau : a ≤ u := by linarith only [hδ, hbuffer]
  have hvT : v < T := by linarith only [hm, hgap]
  have hL : 0 ≤ L := (sub_pos.mpr (huv.trans_lt hvT)).le.trans hspan
  let n := Module.finrank ℝ E
  let R := -(n : ℝ) / (2 * δ)
  let κ := (n : ℝ) * L / (2 * δ)
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hR (t : ℝ) (ht : t ∈ Icc u v) (x : M) :
      R ≤ metricScalarAt (S.base.metric t) x := by
    have hat : a < t := by linarith only [hδ, hbuffer, ht.1]
    have hb := scalar_lower_bound_from_earlier_slice S hS hat
      (Icc_subset_Icc le_rfl (ht.2.trans hvT.le) |>.trans hslab)
      (Ioo_subset_Ioo le_rfl (ht.2.trans hvT.le) |>.trans hreg) x
    have hdt : δ ≤ t - a := by linarith only [hbuffer, ht.1]
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg n)
      (mul_pos (by norm_num : (0 : ℝ) < 2) hδ) (mul_le_mul_of_nonneg_left hdt (by norm_num))
    have hneg := neg_le_neg hdiv
    have hneg' : R ≤ -(n : ℝ) / (2 * (t - a)) := by
      simpa only [R, neg_div] using hneg
    exact hneg'.trans hb.le
  have hdef (t : ℝ) (ht : t ∈ Icc u v) : -R * (T - t) ≤ κ := by
    have htime : T - t ≤ L := (sub_le_sub_left ht.1 T).trans hspan
    have hh := mul_le_mul_of_nonneg_left htime
      (div_nonneg (Nat.cast_nonneg n) (mul_pos (by norm_num : (0 : ℝ) < 2) hδ).le)
    dsimp only [R, κ]
    convert hh using 1 <;> ring
  have hcap := kernel_le_on_interval_of_entropy_lower S hS hKs hg hreg hslab
    hau hvT le_rfl hn hR hκ hdef hm hgap p hN
  dsimp only
  intro q r hr hpast t ht
  have hB : 0 ≤ kernelBound n κ / m ^ ((n : ℝ) / 2) * Real.exp Y :=
    (mul_pos (div_pos (kernelBound_pos hn hκ) (Real.rpow_pos_of_pos hm _))
      (Real.exp_pos Y)).le
  exact common_kernel_transport_slice_bound S hS hKs hg hreg hslab hn p t
    (ht.2.trans_lt hvT) hB (hcap t.1 ht) q hr hA hTm hα hpast

end RicciFlow.Bamler.Volume
