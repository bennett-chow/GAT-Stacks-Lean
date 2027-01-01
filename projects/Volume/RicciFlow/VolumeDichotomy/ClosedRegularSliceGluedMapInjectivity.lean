/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Injectivity of a glued inverse on a finite union of physical chart images

This is the collision argument in Bamler II, arXiv:2008.09298v2, proof of
`Cl_sequenc_i_star_a` in `Thm_smooth_convergence`. The source sets vary with
the row. Only chartwise local injectivity and convergence to the prescribed
limit slices enter the argument.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- A single tail is injective on the union of all physical images of finitely
many compact pieces, including pieces with overlapping limit images. -/
theorem closedRegularSlice_eventually_injOn_union_of_chartwise_inverses
    {ι : Type*} [Finite ι] (K : ι → ConvergenceChart P C J) (t : (P none).times)
    (ht : ∀ i, (t : ℝ) ∈ (K i).lim.times) (S : (i : ι) → Set (K i).lim.Carrier)
    (hS : ∀ i, IsCompact (S i))
    (e : (n : ℕ) → (i : ι) → (K i).lim.Carrier → (P (some n)).flow.SpaceTime)
    (he : ∀ i, ∀ᶠ n in atTop, ∃ h : (t : ℝ) ∈ ((K i).chart n).times, ∀ p,
      e n i p = ((K i).chart n).toSpaceTime ((K i).toCarrier n p, ⟨t, h⟩))
    (F : (n : ℕ) → (P (some n)).flow.SpaceTime → (P none).flow.Slice t)
    (conv : ∀ i, TendstoUniformlyOn (fun n => F n ∘ e n i)
      ((K i).lim.slice ⟨t, ht i⟩) atTop (S i))
    (localInj : ∀ i p, p ∈ S i → ∃ U ∈ 𝓝 p, ∀ᶠ n in atTop, InjOn (F n ∘ e n i) U) :
    ∀ᶠ n in atTop, InjOn (F n) (⋃ i, e n i '' S i) := by
  classical
  have pair (i j : ι) : ∀ᶠ n in atTop, ∀ p ∈ S i, ∀ q ∈ S j,
      F n (e n i p) = F n (e n j q) → e n i p = e n j q := by
    by_contra hn
    obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    simp only [not_forall] at hbad
    choose p hp q hq eqF ne using hbad
    let : SecondCountableTopology (K i).lim.Carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (K i).lim.dim)) _
    let : SecondCountableTopology (K j).lim.Carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (K j).lim.dim)) _
    obtain ⟨z,hz,l,hl,hzlim⟩ := ((hS i).prod (hS j)).tendsto_subseq
      (fun n => show (p n,q n) ∈ S i ×ˢ S j from ⟨hp n,hq n⟩)
    let ν := k ∘ l
    have hν : StrictMono ν := hk.comp hl
    have hp' : Tendsto (fun n => p (l n)) atTop (𝓝 z.1) := hzlim.fst_nhds
    have hq' : Tendsto (fun n => q (l n)) atTop (𝓝 z.2) := hzlim.snd_nhds
    have lim (j : ι) (x : ℕ → (K j).lim.Carrier) (b : (K j).lim.Carrier)
        (hx : ∀ n, x n ∈ S j) (hb : Tendsto x atTop (𝓝 b)) :
        Tendsto (fun n => F (ν n) (e (ν n) j (x n))) atTop
          (𝓝 ((K j).lim.slice ⟨t,ht j⟩ b)) := by
      have h : TendstoUniformlyOn (fun n => F (ν n) ∘ e (ν n) j) ((K j).lim.slice ⟨t,ht j⟩)
          atTop (S j) := fun V hV => hν.tendsto_atTop.eventually (conv j V hV)
      exact h.tendsto_comp (((K j).lim.continuous_slice _).continuousAt.continuousWithinAt)
        (tendsto_nhdsWithin_iff.mpr ⟨hb, .of_forall hx⟩)
    have h₁ := lim i (fun n => p (l n)) z.1 (fun n => hp (l n)) hp'
    have h₂ := lim j (fun n => q (l n)) z.2 (fun n => hq (l n)) hq'
    have same := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n => eqF (l n))) h₂
    have heq : (K i).lim.toSpaceTime (z.1,⟨t, ht i⟩) = (K j).lim.toSpaceTime (z.2,⟨t,ht j⟩) :=
      congrArg (fun y : (P none).flow.Slice t => (⟨t,y⟩ : (P none).flow.SpaceTime)) same
    let xs (n : ℕ) := e (ν n) j (q (l n))
    have cv := ((K j).converges_iff ν hν z.2 ⟨t,ht j⟩ xs).mpr
      ⟨fun n => (q (l n), t), (hν.tendsto_atTop.eventually (he j)).mono (fun n h =>
        ⟨h.choose, ht j, (h.choose_spec _).symm⟩), hq'.prodMk_nhds tendsto_const_nhds⟩
    rw [← heq] at cv
    obtain ⟨v,rep,hv⟩ := ((K i).converges_iff ν hν z.1 ⟨t, ht i⟩ xs).mp cv
    obtain ⟨U,hU,hinj⟩ := localInj i z.1 hz.1
    have good := (hν.tendsto_atTop.eventually (he i)).and
      ((hν.tendsto_atTop.eventually (he j)).and (rep.and (hν.tendsto_atTop.eventually hinj)))
    obtain ⟨n,hx,hy,hstage,hstagej,hrep,hlocal⟩ :=
      ((hp'.eventually hU).and ((hv.fst_nhds.eventually hU).and good)).exists
    obtain ⟨hsource,phys⟩ := hstage
    obtain ⟨hvtime,_,atRow⟩ := hrep
    have tm : (v n).2 = t := by
      have e' := atRow.trans (hstagej.choose_spec (q (l n)))
      exact congrArg (fun w : (P (some (ν n))).flow.SpaceTime => (w.time : ℝ)) e'
    have eqTime : (⟨(v n).2,hvtime⟩ : ((K i).chart (ν n)).times) = ⟨t,hsource⟩ :=
      Subtype.ext tm
    have represent : e (ν n) i (v n).1 = xs n :=
      (phys _).trans ((congrArg (fun time => ((K i).chart (ν n)).toSpaceTime
        ((K i).toCarrier (ν n) (v n).1,time)) eqTime.symm).trans atRow)
    have hit : p (l n) = (v n).1 :=
      hlocal hx hy ((eqF (l n)).trans (congrArg (F (ν n)) represent).symm)
    exact ne (l n) ((congrArg (e (ν n) i) hit).trans represent)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (pair i))] with n hn
  rintro x hx y hy heq
  obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp hy
  exact hn i j p hp q hq heq

end RicciFlow.VolumeDichotomy
