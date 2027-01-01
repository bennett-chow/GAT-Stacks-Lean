/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSliceMass

/-! # Almost-every-time full kernel measure of the first-limit smooth convergence charts -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t p l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
local notation "Q" => ofConjugateHeatFlowSupport ν

/-- In a compact interior band, the same null set of times works simultaneously
for every later pole. Spatial neighborhoods exhaust each slice at a fixed earlier time. -/
theorem RadiusAtlas.ae_full_kernel_on_band
    {q : (MetricFlowPair.ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩}
    (D : B.RadiusAtlas ν q) (hc : (Q).flow.IsHConcentrated (bamlerHn 4))
    {u v : ℝ} (hu : a + 1 < u) (huv : u ≤ v) (hv : v < b) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ Ioc a b, s ∈ Icc u v →
      ∀ (w : Ioc a b) (x : (Q).flow.Slice w) (hw : (⟨s,hs⟩ : Ioc a b) < w),
        ((Q).flow.kernelProbability ⟨s,hs⟩ w hw.le x).toMeasure
          {y | (⟨⟨s,hs⟩,y⟩ : (Q).flow.SpaceTime) ∉
              ⋃ i, range (D.2.2.chart i).lim.toSpaceTime} = 0 := by
  let T : Ioc a b := ⟨b,B.greatest.1⟩
  let m : ℝ≥0 := ⟨b-(u-1/4),by linarith⟩
  have hm : b - (m : ℝ) = u-1/4 := by change b-(b-(u-1/4)) = _; ring
  have hbase : b-(m : ℝ) ∈ Ioc a b := by rw [hm]; exact ⟨by linarith,by linarith⟩
  let c : Ioc a b := ⟨b-m,hbase⟩
  let N (n : ℕ) := (Q).flow.parabolicNeighborhood ⟨T,q⟩ n m 0 hbase
  let E : Set (Q).flow.SpaceTime := {z | D.2.2.radius z = 0}
  obtain ⟨A,hA,hmass⟩ := D.exists_limit_slice_mass_bound hc hu huv hv
  have hloc (n : ℕ) : ∀ᵐ s : ℝ, ∀ hs : s ∈ Ioc a b, s ∈ Icc u v →
      ∀ (w : Ioc a b) (x : (Q).flow.Slice w) (hw : (⟨s,hs⟩ : Ioc a b) < w),
        ((Q).flow.kernelProbability ⟨s,hs⟩ w hw.le x).toMeasure
          {y | (⟨⟨s,hs⟩,y⟩ : (Q).flow.SpaceTime) ∈ E ∩ N n} = 0 := by
    let η : Ioi (0 : ℝ) := ⟨1/2, by norm_num⟩
    have hmargin : b-(m : ℝ)-(η : ℝ)^2 ∈ Ioc a b := by rw [hm]; dsimp [η]; constructor <;> linarith
    obtain ⟨ε,hε,C,hcover⟩ := D.2.2.covers n m η hmargin
    obtain ⟨r,_,hr,hr0⟩ := exists_seq_strictAnti_tendsto' (lt_min hε (by norm_num : 0 < (1/4 : ℝ)))
    let R (i : ℕ) : ℝ≥0 := ⟨r i,(hr i).1.le⟩
    have hcap i : (R i : ℝ)^2 ≤ 1/8 := by
      have hh := (lt_min_iff.mp (hr i).2).2
      change (r i)^2 ≤ _
      nlinarith [mul_self_le_mul_self (hr i).1.le hh.le]
    apply (ae_time_all_later_kernel_null_of_conjugate_parabolic_covers (Q).flow (Q).conjugate
      T (E ∩ N n) (Icc u v) η C A (by norm_num [η]) hA R (fun i => (hr i).1) hr0 ?_).mono
    · intro s h hs hband w x hw
      exact h hs hband (hband.2.trans_lt hv) w x hw
    · intro i
      obtain ⟨L,hL,hnum,hcov⟩ := hcover (R i) ⟨(hr i).1,(lt_min_iff.mp (hr i).2).1.le⟩ hbase
      have hfloor (z : L) : u-1/4 ≤ (z.val.time : ℝ) := by
        rw [← hm]
        exact (hL z.property).2.choose
      have ht (z : L) : (z.val.time : ℝ) - (R i ^ 2 : ℝ≥0) ∈ Ioc a b := by
        have hlow := hfloor z
        have high := z.val.time.property.2
        have hb := hcap i
        simp only [NNReal.coe_pow]
        constructor <;> linarith [sq_nonneg (R i : ℝ)]
      refine ⟨L,ht,hnum,?_,?_⟩
      · intro z hz _ hzT
        have hz0 : D.2.2.radius z = 0 := hz.1
        have hsmall : D.2.2.radius z ≤ (R i : ℝ≥0∞) := hz0 ▸ bot_le
        obtain ⟨y,hy,_,hzy⟩ := hcov z ⟨⟨hzT,hsmall⟩,hz.2⟩
        exact ⟨⟨y,hy⟩,hzy⟩
      · intro s hs _ z
        exact hmass z.val (hfloor z) s hs (R i) (hcap i) (ht z)
  filter_upwards [ae_all_iff.mpr hloc] with s hall
  intro hs hband w x hw
  apply measure_mono_null (t := ⋃ n : ℕ,
    {y | (⟨⟨s,hs⟩,y⟩ : (Q).flow.SpaceTime) ∈ E ∩ N n}) _
    (measure_iUnion_null (fun n => hall n hs hband w x hw))
  intro y hy
  let z : (Q).flow.SpaceTime := ⟨⟨s,hs⟩,y⟩
  have hz : D.2.2.radius z = 0 := by
    apply le_antisymm _ bot_le
    apply not_lt.mp
    intro h
    apply hy
    exact D.2.2.image.symm.subset ⟨hband.2.trans_lt hv,h⟩
  have hcT : c ≤ T := hbase.2
  have hcz : c ≤ z.time := by change b-(m : ℝ) ≤ s; rw [hm]; linarith [hband.1]
  have hfin := (Q).flow.kernelProbability_wassersteinOnePrimal_ne_top hc c T z.time
    hcT hcz q z.point
  obtain ⟨A,hA,_⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hfin)
  obtain ⟨n,hn⟩ := exists_nat_gt A
  refine mem_iUnion.mpr ⟨n,hz,hcz,?_,hA.trans ?_⟩
  · change s ≤ b + (0 : ℝ≥0)
    simpa only [NNReal.coe_zero,add_zero] using hs.2
  · exact_mod_cast hn

end BryantBlueprint.FirstBlowupSlab
