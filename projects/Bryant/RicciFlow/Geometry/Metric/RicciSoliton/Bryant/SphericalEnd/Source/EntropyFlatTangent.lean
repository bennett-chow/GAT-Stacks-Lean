/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalTangentSequence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ObservedTangentDiagonal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FlatEntropyObservation

/-! # The prescribed measured tangent with shrinking pointed entropy drop

A first diagonal in the original finite-time blowup selects the limits of all
integer-scale entropies at the approximating second poles. A second diagonal,
in both scales and source indices, retains this information on growing windows
of the prescribed tangent at infinity, with one common correspondence.
-/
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

/-- The geometric approximants and their fixed-pole entropy windows use
the same physical scales, times, and poles at every index. -/
structure EntropyFlatTangent (S : ClosedFlowSource.{u})
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) extends PhysicalTangentSequence S Q where
  entropy : ℝ
  kernel : ℕ → KernelFunction S.Space
  original : ∀ n, IsEvolvingHeatKernel S.solution.family.metric
    (S.halfTime (toPhysicalTangentSequence.physicalPoleTime n))
    (toPhysicalTangentSequence.physicalPoleTime n) (kernel n)
  flat : ∀ n, S.HasFlatNashWindow (toPhysicalTangentSequence.physicalPoleTime n)
    (toPhysicalTangentSequence.physicalPole n) (kernel n)
    (toPhysicalTangentSequence.metricDilation n) (toPhysicalTangentSequence.metricDilation_pos n)
    n entropy

/-- A fixed tangent of the finite-time limit can be reached with uniformly
vanishing entropy oscillation on each fixed positive interval of scales. -/
theorem exists_entropyFlatTangent (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hP : P.flow.IsHConcentrated (SmoothFlow.bamlerHn 4))
    (s : P.times) (q : P.flow.Slice s) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (htan : P.IsTangentFlowAtInfinity s q Q) : Nonempty (EntropyFlatTangent S Q) := by
  obtain ⟨_,t,p,l,hl,_,hc⟩ := hB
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
  obtain ⟨δ,hδne,hδ,hQ⟩ := htan
  obtain ⟨K,σ,L,hσ,hK,hflat⟩ := S.exists_eventually_flat_entropy_windows b y
    (fun n => l (k n)) δ hb hdepth hδ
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
      exact hh) obs hflat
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
  exact ⟨⟨seq,L,(fun n => K (σ (ρ n))),fun n => hK _,hf⟩⟩

end BryantBlueprint
