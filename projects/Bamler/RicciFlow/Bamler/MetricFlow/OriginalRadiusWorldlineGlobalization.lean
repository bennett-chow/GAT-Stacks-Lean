/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartSquaredTime
import RicciFlow.Topology.MetricSpace.ENNRealSquaredTimePatching
import RicciFlow.Bamler.Spacetime.FlowBoxBasic
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime

/-!
# Squared-time control along genuine regular-spacetime worldlines

The selected original-radius limit is evaluated on an actual worldline of the regular
spacetime. Survival uniqueness supplies its local fixed-carrier chart identities, while
worldline continuity pulls back the strict-past continuous radius and open selected locus.
The extended chart estimate and interval patching then give the original dimensional
constant across zero regions, with infinity handled before conversion to real squares.
The supports are oriented temporal affine functions; no radius derivative is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v w

namespace Bamler.MetricFlow

private theorem worldline_eq_chart_on_interior
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {W : Set ℝ} (hW : W.OrdConnected) {γ : ℝ → F.regularPart}
    (hγ : (F.regularPartSpacetime hI hIn hcompat).IsWorldlineOn γ W)
    (φ : F.RegularChart) (p : φ.Carrier) {t : ℝ} (htW : t ∈ W)
    (ht : t ∈ interior φ.times)
    (hpoint : φ.toSpaceTime (p, ⟨t, interior_subset ht⟩) = (γ t).val)
    {s : ℝ} (hsW : s ∈ W) (hs : s ∈ interior φ.times) :
    (γ s).val = φ.toSpaceTime (p, ⟨s, interior_subset hs⟩) := by
  let S := F.regularPartSpacetime hI hIn hcompat
  have hOT : ∀ {r : ℝ}, r ∈ interior φ.times → r ∈ φ.openTimes :=
    fun hr => ⟨interior_subset hr,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)⟩
  have hbase : γ t = φ.toRegularPartChart (p, ⟨t, hOT ht⟩) :=
    Subtype.ext hpoint.symm
  have hchart := RicciFlowSpacetime.survivesTo_chart_of_mem_times
    (𝓢 := S) ⟨φ, rfl⟩ p (hOT ht) (hOT hs)
  have hcurve : S.SurvivesTo (γ t) s (γ s) := by
    refine ⟨γ, ?_, ?_, rfl⟩
    · rw [hγ.time_eq htW]
      exact hγ.mono (hW.uIcc_subset htW hsW)
    · rw [hγ.time_eq htW]
  rw [hbase] at hcurve
  exact congrArg Subtype.val (hcurve.unique hchart)

end Bamler.MetricFlow

namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence

/-- The same original-radius limit satisfies uniform squared-time control along every
actual strict-past regular-spacetime worldline. Local chart identities, continuity and
open-locus pullback are derived from the geometric worldline and interior chart coverage. -/
theorem original_radius_worldline_sq_time_of_chart_limits
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      {ι : Type w} (Q : ι → ConvergenceChart P C J) (N : ι → ℕ)
      (hadm : ∀ a k, N a ≤ k → interior (Q a).lim.times ⊆ ((Q a).chart k).openTimes),
        let F : ∀ a, ℕ → (↥(interior (Q a).lim.times ∩ Iio T) ×
            (Q a).lim.Carrier) → ℝ≥0∞ :=
          fun a k z => if hk : N a ≤ k then
            curvatureRadius (S k)
              (((Q a).chart k).slice ⟨z.1, (hadm a k hk z.1.2.1).1⟩
                ((Q a).toCarrier k z.2)).val z.1
            else 0
        ∀ R : Pinf.flow.SpaceTime → ℝ≥0∞,
          (∀ a z, Tendsto (fun k => F a k z) atTop
            (𝓝 (R ((Q a).lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩))))) →
          ∀ (hI : Pinf.times.OrdConnected) (hIn : Pinf.times.Nontrivial)
            (hcompat : ∀ φ ψ : Pinf.flow.RegularChart,
              φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
            (U : Set Pinf.flow.SpaceTime),
            IsOpen (U ∩ {z | (z.time : ℝ) < T}) →
            ContinuousOn R {z | (z.time : ℝ) < T} →
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T → z ∉ U → R z = 0) →
            (∀ z ∈ U, (z.time : ℝ) < T →
              ∃ a : ι, ∃ p : (Q a).lim.Carrier, ∃ t : (Q a).lim.times,
                (t : ℝ) ∈ interior (Q a).lim.times ∧
                  (Q a).lim.toSpaceTime (p, t) = z) →
            ∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio T →
              ∀ γ : ℝ → Pinf.flow.regularPart,
                (Pinf.flow.regularPartSpacetime hI hIn hcompat).IsWorldlineOn γ W →
              let r : W → ℝ≥0∞ := fun s => R (γ s).val
              let Cn : ℝ≥0 := ⟨2 * ((n : ℝ) ^ 2 + 1), by positivity⟩
              (∀ s t : W, r s ^ (2 : ℕ) ≤ r t ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t) ∧
              (∀ s t : W, r s = ⊤ ↔ r t = ⊤) ∧
              ∀ s : W, r s ≠ ⊤ →
                (∀ t : W, r t ≠ ⊤) ∧
                LipschitzWith Cn (fun t : W => (r t).toReal ^ (2 : ℕ)) ∧
                (∀ a b : W,
                  |(r b).toReal ^ (2 : ℕ) - (r a).toReal ^ (2 : ℕ)| ≤
                    (Cn : ℝ) * |(b : ℝ) - (a : ℝ)|) ∧
                ∀ a : W,
                  let minus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) - (Cn : ℝ) * (t - a)
                  let plus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) + (Cn : ℝ) * (t - a)
                  ContDiff ℝ ∞ minus ∧ ContDiff ℝ ∞ plus ∧
                  minus a = (r a).toReal ^ (2 : ℕ) ∧ plus a = (r a).toReal ^ (2 : ℕ) ∧
                  HasDerivAt minus (-(Cn : ℝ)) a ∧ HasDerivAt plus (Cn : ℝ) a ∧
                  (∀ t : W, t ≤ a → plus t ≤ (r t).toReal ^ (2 : ℕ) ∧
                    (r t).toReal ^ (2 : ℕ) ≤ minus t) ∧
                  (∀ t : W, a ≤ t → minus t ≤ (r t).toReal ^ (2 : ℕ) ∧
                    (r t).toReal ^ (2 : ℕ) ≤ plus t) := by
  intro sources domains P A J C ι Q N hadm F R hlim hI hIn hcompat U hU hR hzero
    hcover W hW hWpast γ hγ r Cn
  have htime (t : W) : ((γ t).val.time : ℝ) = (t : ℝ) := hγ.time_eq t.2
  have hγc : Continuous (fun t : W => γ t) :=
    continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
  have hval : Continuous (fun t : W => (γ t).val) :=
    continuous_subtype_val.comp hγc
  have hpast (t : W) : ((γ t).val.time : ℝ) < T := by
    rw [htime t]
    exact hWpast t.2
  have hr : Continuous r := hR.comp_continuous hval hpast
  let O : Set W := {t | (γ t).val ∈ U}
  have hO : IsOpen O := by
    have heq : O = (fun t : W => (γ t).val) ⁻¹' (U ∩ {z | (z.time : ℝ) < T}) := by
      ext t
      exact ⟨fun h => ⟨h, hpast t⟩, fun h => h.1⟩
    rw [heq]
    exact hU.preimage hval
  have hzeroO : ∀ t : W, t ∉ O → r t = 0 := fun t ht => hzero _ (hpast t) ht
  have hlocal : ∀ t ∈ O, ∀ᶠ s in 𝓝[O] t,
      r t ^ (2 : ℕ) ≤ r s ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist t s := by
    intro t ht
    obtain ⟨a, p, z, hz, hpt⟩ := hcover (γ t).val ht (hpast t)
    have hzt : (z : ℝ) = (t : ℝ) :=
      (congrArg (fun q : Pinf.flow.SpaceTime => (q.time : ℝ)) hpt).trans (htime t)
    have htt : (t : ℝ) ∈ interior (Q a).lim.times := hzt ▸ hz
    have het : (Q a).lim.toSpaceTime (p, ⟨t, interior_subset htt⟩) = (γ t).val := by
      calc
        _ = (Q a).lim.toSpaceTime (p, z) :=
          congrArg (fun q => (Q a).lim.toSpaceTime (p, q)) (Subtype.ext hzt.symm)
        _ = _ := hpt
    have heq (s : W) (hs : (s : ℝ) ∈ interior (Q a).lim.times) :
        (γ s).val = (Q a).lim.toSpaceTime (p, ⟨s, interior_subset hs⟩) :=
      MetricFlow.worldline_eq_chart_on_interior hI hIn hcompat hW hγ
        (Q a).lim p t.2 htt het s.2 hs
    have hV : ∀ᶠ s : W in 𝓝[O] t, (s : ℝ) ∈ interior (Q a).lim.times :=
      nhdsWithin_le_nhds ((isOpen_interior.preimage continuous_subtype_val).mem_nhds htt)
    let tt : ↥(interior (Q a).lim.times ∩ Iio T) := ⟨t, htt, hWpast t.2⟩
    let g : (↥(interior (Q a).lim.times ∩ Iio T) × (Q a).lim.Carrier) → ℝ≥0∞ :=
      fun q => R ((Q a).lim.toSpaceTime (q.2, ⟨q.1, interior_subset q.1.2.1⟩))
    have hcomp := original_convergence_chart_radius_limit_sq_time S hi hleft hreg hf hK
      hT pole Pinf C (Q a) (N a) (hadm a) g (hlim a)
    filter_upwards [hV] with s hs
    let ss : ↥(interior (Q a).lim.times ∩ Iio T) := ⟨s, hs, hWpast s.2⟩
    have hh := (hcomp p ss tt).1
    have hcost : ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(ss : ℝ) - tt|) =
        (Cn : ℝ≥0∞) * edist t s := by
      rw [ENNReal.ofReal_mul (by positivity), edist_dist, Subtype.dist_eq, Real.dist_eq]
      change ENNReal.ofReal (Cn : ℝ) * ENNReal.ofReal |(s : ℝ) - t| =
        (Cn : ℝ≥0∞) * ENNReal.ofReal |(t : ℝ) - s|
      rw [ENNReal.ofReal_coe_nnreal, abs_sub_comm (s : ℝ) t]
    rw [hcost] at hh
    change R ((Q a).lim.toSpaceTime (p, ⟨t, interior_subset htt⟩)) ^ 2 ≤
      R ((Q a).lim.toSpaceTime (p, ⟨s, interior_subset hs⟩)) ^ 2 +
        (Cn : ℝ≥0∞) * edist t s at hh
    rw [het, ← heq s hs] at hh
    exact hh
  exact ⟨hW.ennreal_sq_le_add_of_locally_le hr hO hzeroO hlocal,
    hW.ennreal_sq_time_control_of_locally_le hr hO hzeroO hlocal⟩

end Bamler.SmoothFlow
