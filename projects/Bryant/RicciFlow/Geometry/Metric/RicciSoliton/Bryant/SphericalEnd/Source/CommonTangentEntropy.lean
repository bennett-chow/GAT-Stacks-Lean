/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EntropyFlatTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CommonEntropyWindows

/-! # A common physical entropy across all measured blowdowns based at one pole -/
noncomputable section
open Set Filter MeasureTheory Bamler Function TopologicalSpace Manifold
open scoped Topology NNReal ENNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving
namespace BryantBlueprint
universe u
open MetricFlow MetricFlowPair
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact

/-- The original marked closed flows approaching one prescribed pole of the first
blowup, before the tangent-at-infinity sequence is chosen. The physical Nash floor
is retained at every fixed positive first-scale waiting time. -/
structure FirstScaleNashProfile (S : ClosedFlowSource.{u})
    (P : MetricFlowPair.{u} (Iio (0 : ℝ))) (s : P.times) (q : P.flow.Slice s)
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (W : ℝ) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  actual : ∀ n, (s : ℝ) ∈ (S.flow.rescaledPointedPair
    (t (index n)) (p (index n)) (l (index n))).times
  center : ∀ n, (S.flow.rescaledPointedPair (t (index n)) (p (index n)) (l (index n))).flow.Slice
    ⟨s,actual n⟩
  pointedPast : ∀ a < (s : ℝ), ∀ ha : Icc a (s : ℝ) ⊆ Iio (0 : ℝ), ∀ ε : ℝ≥0∞, 0 < ε →
    ∀ᶠ n in atTop, ∃ hn : Icc a (s : ℝ) ⊆ parabolicTimes (Ico 0 S.endTime ∩ Iic (t (index n) : ℝ))
        (l (index n)) (-((l (index n) : ℝ)^2*(t (index n) : ℝ))) ∩ Iic (s : ℝ),
      fDistance (((S.flow.rescaledPointedPair (t (index n)) (p (index n)) (l (index n))).pointedPast
        ⟨s,actual n⟩ (center n)).restrict hn)
        ((P.pointedPast s q).restrict (fun _ hv => ⟨ha hv,hv.2⟩)) ∅ < ε
  depth : Tendsto (fun n => (l (index n) : ℝ)^2 *
    ((S.flow.pointedPhysicalTime (t (index n)) (p (index n)) (l (index n))
      ⟨s,actual n⟩ : ℝ) / 2)) atTop atTop
  kernel : ℕ → KernelFunction S.Space
  original : ∀ n,
    let b := S.flow.pointedPhysicalTime (t (index n)) (p (index n)) (l (index n)) ⟨s,actual n⟩
    IsEvolvingHeatKernel S.solution.family.metric (S.halfTime b) b (kernel n)
  lower : ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    let b := S.flow.pointedPhysicalTime (t (index n)) (p (index n)) (l (index n)) ⟨s,actual n⟩
    let y := S.flow.pointedPhysicalPoint (t (index n)) (p (index n)) (l (index n))
      ⟨s,actual n⟩ (center n)
    W - ε < S.scaleEntropy b y (kernel n) (l (index n)) r

/-- Fix the original closed Ricci approximation and the stationary pole before selecting a
tangent at infinity. Every such tangent admits physical original flows with its Nash entropy
converging to the same number on every finite positive scale band. -/
theorem exists_firstScaleNashProfile_and_common_tangents (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} {t : ℕ → Ico 0 S.endTime}
    {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0} [hl : ∀ n, NeZero (l n)]
    (hc : FConvergesOnCompactIntervals (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (hP : P.flow.IsHConcentrated (SmoothFlow.bamlerHn 4)) (s : P.times) (q : P.flow.Slice s) :
    ∃ W : ℝ, Nonempty (FirstScaleNashProfile S P s q t p l W) ∧
      ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity s q Q →
        ∃ E : EntropyFlatTangent S Q, E.entropy = W := by
  let R := fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)
  have hs := P.subset s.2
  have hw := (eventually_mem_rescaledPointedPair_times hc ⟨s, hs⟩).and
    (eventually_preTime_mem_regular_of_FConverges hc (-(s : ℝ)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  let k : ℕ → ℕ := fun n => n + N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right h N
  let B := fun (o : Option ℕ) => limitFamily R P (o.map k)
  have hsB (o : Option ℕ) : (s : ℝ) ∈ (B o).times := by
    cases o with
    | none => exact s.2
    | some n => exact (hN (k n) (Nat.le_add_left N n)).1
  have hHB (o : Option ℕ) : (B o).flow.IsHConcentrated (SmoothFlow.bamlerHn 4) := by
    cases o with
    | none => exact hP
    | some n => exact S.isHConcentrated.rescaledPointedPair _ _ _
  have hdepth₀ := (tendsto_rescaledPastDepth_of_FConverges hc).comp hk.tendsto_atTop
  obtain ⟨A,C,hc⟩ := hc
  obtain ⟨xs,hxs,_,hpast⟩ := ConvergesWithinOnCompacts.exists_tendsto_fDistance_pointedPast
    (P := B) (C := C.reindex (Option.map k)) (hc.comp_strictMono hk) ordConnected_Iio hHB hsB q
  subst q
  let b n := S.flow.pointedPhysicalTime (t (k n)) (p (k n)) (l (k n)) ⟨s,hsB (some n)⟩
  let y n := S.flow.pointedPhysicalPoint (t (k n)) (p (k n)) (l (k n))
    ⟨s,hsB (some n)⟩ (xs (some n))
  have hbval n : (b n : ℝ) = (t (k n) : ℝ) + (s : ℝ) / (l (k n) : ℝ)^2 := by
    change ((s : ℝ) - -((l (k n) : ℝ)^2 * (t (k n) : ℝ))) / (l (k n) : ℝ)^2 = _
    have hlne : (l (k n) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
    field_simp
    ring
  have hb n : 0 < (b n : ℝ) := by
    rw [hbval]
    exact ((hN (k n) (Nat.le_add_left N n)).2 s
      ⟨by simp, le_of_lt hs⟩).1
  have hdepth : Tendsto (fun n => (l (k n) : ℝ)^2 * ((b n : ℝ)/2)) atTop atTop := by
    rw [tendsto_atTop]
    intro D
    filter_upwards [hdepth₀.eventually_ge_atTop (2*D-s)] with n hn
    change 2*D-(s : ℝ) ≤ (l (k n) : ℝ)^2 * (t (k n) : ℝ) at hn
    rw [hbval]
    have hpos := MetricFlow.sq_scale_pos (c := l (k n))
    have he : (l (k n) : ℝ)^2 * ((s : ℝ)/(l (k n) : ℝ)^2) = s :=
      by rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
    linarith only [hn,he]
  obtain ⟨K,σ,L,hσ,hK,hlower,hflat⟩ := S.exists_common_flat_entropy_windows_and_floor b y
    (fun n => l (k n)) hb hdepth
  refine ⟨L, ⟨{ index := k ∘ σ, strictMono := hk.comp hσ, actual := fun n => hsB (some (σ n))
                center := fun n => xs (some (σ n))
                pointedPast := fun a ha hwin ε hε => hσ.tendsto_atTop.eventually
                  (hpast a ha hwin ε hε)
                depth := hdepth.comp hσ.tendsto_atTop
                kernel := K ∘ σ, original := fun n => hK (σ n), lower := hlower }⟩, ?_⟩
  intro Q htan
  obtain ⟨δ,hδne,hδ,hQ⟩ := htan
  let B' := fun o : Option ℕ => B (o.map σ)
  let x' := fun o : Option ℕ => xs (o.map σ)
  let obs := fun m j i => S.HasFlatNashWindow (b (σ i)) (y (σ i)) (K (σ i))
    (((δ j : ℝ) * (l (k (σ i)) : ℝ))^2) (sq_pos_of_pos (mul_pos
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _)))
      (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _))))) m L
  have hQ' : (B' none).IsTangentFlowAlong ⟨s, hsB none⟩ (x' none) Q δ := by
    exact hQ
  obtain ⟨ρ,κ,_,hκ,hf,D,hDc,hDs,hDt,hD⟩ := exists_pointed_tangent_with_observations
    (P := B') ordConnected_Iio (fun o => hsB (o.map σ)) x' hQ' (fun a hat _ ha ε hε => by
      have hh := hσ.tendsto_atTop.eventually (hpast a hat ha ε hε)
      exact hh) obs (hflat δ hδ)
  let u := fun n => k (σ (ρ n))
  let d := fun n => δ (κ n)
  have hx (A : ℝ) (hA : 0 < A) :
      ∀ᶠ n in atTop, -A ∈ nestedTimeDomain S.endTime (t (u n)) s (l (u n)) (d n) := by
    have hwin : Icc (-A) (-A) ⊆ Iic (0 : ℝ) := fun _ hv => hv.2.trans (neg_nonpos.mpr hA.le)
    filter_upwards [(hD (-A) (-A) hwin).2.1] with n h
    exact h.1 (left_mem_Icc.mpr le_rfl)
  obtain ⟨hdil,hreg⟩ := regular_windows_of_nested_time_domains (le_of_lt hs)
    (fun n => t (u n)) (fun n => l (u n)) d hx
  let seq : PhysicalTangentSequence S Q := {
    terminal := hQ.1, time := fun n => t (u n), pole := fun n => p (u n)
    scale := fun n => l (u n), scale_ne := fun n => hl (u n)
    secondTime := s, actual := fun n => hsB (some (σ (ρ n)))
    secondPole := fun n => xs (some (σ (ρ n))), secondScale := d
    secondScale_ne := fun n => hδne (κ n), secondScale_zero := hδ.comp hκ
    product_diverges := hdil, regular := hreg, correspondence := D, complete := hDc
    separable := hDs, times_eq := hDt, converges := hD }
  exact ⟨⟨seq,L,(fun n => K (σ (ρ n))),fun n => hK _,hf⟩,rfl⟩

/-- Every blowdown based at the chosen pole realizes one common physical entropy. -/
theorem exists_common_entropyFlatTangents (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hP : P.flow.IsHConcentrated (SmoothFlow.bamlerHn 4))
    (s : P.times) (q : P.flow.Slice s) :
    ∃ W : ℝ, ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity s q Q →
      ∃ E : EntropyFlatTangent S Q, E.entropy = W := by
  obtain ⟨_,t,p,l,hl,_,hc⟩ := hB
  obtain ⟨W,_,hW⟩ := exists_firstScaleNashProfile_and_common_tangents S hc hP s q
  exact ⟨W,hW⟩

end BryantBlueprint
