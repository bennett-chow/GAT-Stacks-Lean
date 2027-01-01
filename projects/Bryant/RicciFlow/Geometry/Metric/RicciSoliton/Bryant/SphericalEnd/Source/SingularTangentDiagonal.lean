/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SingularEntropyGap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ObservedTangentDiagonal
import RicciFlow.Bamler.MetricFlow.PointedPastConvergenceLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorNashProfiles

/-! # Physical compact flows at an infinitesimal tangent of a singular slice point

The original poles used for the entropy loss and the rescaled metric-flow convergence
are identical. In units of the innermost zoom the marked curvature radii tend to zero.
This construction applies to any prescribed infinitesimal tangent.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- The original physical supported past based at a marked pole at a fixed time. -/
abbrev originalPolePast (B : PhysicalSourceSlabs R) (n : ℕ) {t : ℝ}
    (ht : t ∈ physicalWindow n) (x : (ofConjugateHeatFlowSupport (B.measures n)).flow.Slice
      ⟨t, ht⟩) := (ofConjugateHeatFlowSupport (B.measures n)).pointedPast ⟨t, ht⟩ x

/-- At a zero-radius point every measured tangent is obtained from a subsequence of the
original closed flows whose entropy stays below one negative threshold even at a scale
shrinking to zero in the units of that tangent. All compact intervals of positive rescaled
waiting times share a single strictly negative limiting entropy. -/
theorem RadiusAtlas.exists_singular_tangent_diagonal (D : B.RadiusAtlas p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : (ofConjugateHeatFlowSupport μ).times)
      (x : (ofConjugateHeatFlowSupport μ).flow.Slice t), (t : ℝ) < 0 →
      D.radius ⟨t,x⟩ = 0 → ∀ (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (a : ℕ → ℝ≥0)
      [∀ k, NeZero (a k)], Tendsto (fun j => (a j : ℝ)) atTop atTop →
      (ofConjugateHeatFlowSupport μ).IsTangentFlowAlong t x Q a →
      ∃ (L : ℝ) (σ κ : ℕ → ℕ) (ht : ∀ n, (t : ℝ) ∈ physicalWindow (σ n))
        (y : ∀ n, (ofConjugateHeatFlowSupport (B.measures (σ n))).flow.Slice ⟨t, ht n⟩),
        L ≤ -ε ∧ StrictMono σ ∧ Tendsto κ atTop atTop ∧
        (∀ n : ℕ, let r := (((n : ℝ) + 1) * (a (κ n) : ℝ))⁻¹
              curvatureRadius (B.originalSolution (σ n)) (y n).val t < ENNReal.ofReal r ∧
              pointedNashEntropy (B.originalSolution (σ n)).base.metric (B.normalizedKernel (σ n))
                ((t : ℝ) - r ^ 2) t (y n).val < -ε ∧
              ∀ τ ∈ Icc ((n : ℝ)+1)⁻¹ ((n : ℝ)+1),
                |B.interiorNash (σ n) t (y n).val (τ/(a (κ n) : ℝ)^2) - L| < ((n : ℝ)+1)⁻¹) ∧
        ∃ C : Correspondence.{u,u} (fun o => (rescaledPairFamily
              (fun n => B.originalPolePast (σ n) (ht n) (y n)) t Q (fun n => a (κ n)) o).flow)
              (Iic 0), (∀ s, CompleteSpace (C.Space s)) ∧
            (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) ∧ C.times none = Q.times ∧
            ConvergesWithinOnCompacts (rescaledPairFamily
              (fun n => B.originalPolePast (σ n) (ht n) (y n)) t Q (fun n => a (κ n))) C ∅ := by
  obtain ⟨ε,hε,_,hgap⟩ := exists_original_zero_radius_entropy_gap B
  refine ⟨ε,hε,?_⟩
  intro t x ht hz Q a inst ha hQ
  have hwin := D.strictMono.tendsto_atTop.eventually
    (eventually_subset_physicalWindow ((t : ℝ)-1) 0 (fun _ h => h.2))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hwin
  let k : ℕ → ℕ := fun i => i+N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right h N
  let P := fun o : Option ℕ => B.subsequencePairs D.index (o.map k)
  let C := D.correspondence.reindex (Option.map k)
  have htime (o : Option ℕ) : (t : ℝ) ∈ (P o).times := by
    cases o with
    | none => exact t.2
    | some i => exact hN (k i) (Nat.le_add_left N i) ⟨sub_le_self _ zero_le_one,ht.le⟩
  obtain ⟨xs,hxs,hpt,hpast⟩ := ConvergesWithinOnCompacts.exists_tendsto_fDistance_pointedPast
    (P := P) (C := C) (D.converges.comp_strictMono hk) ordConnected_Iic
    (fun o => D.setting.hConcentrated (o.map k)) htime x
  subst x
  let ys : ∀ i, (P (some i)).flow.SpaceTime := fun i => ⟨⟨t, htime (some i)⟩,xs (some i)⟩
  have he : extend (P := P) ⟨t, xs none⟩ ys =
      fun o => (⟨⟨t, htime o⟩, xs o⟩ : (P o).flow.SpaceTime) := by
    funext o
    cases o <;> rfl
  have hconv : C.PointConvergesWithin (fun o => (extend (P := P) ⟨t, xs none⟩ ys o).time)
      (fun o => (extend (P := P) ⟨t, xs none⟩ ys o).point) ∅ := by
    let Pts (w : ∀ o, (P o).flow.SpaceTime) :=
      C.PointConvergesWithin (fun o => (w o).time) (fun o => (w o).point) ∅
    exact (congrArg Pts he).mpr (hpt.pointConvergesWithin subset_rfl)
  have hrad : Tendsto (fun i => curvatureRadius (B.originalSolution (D.index (k i)))
      (xs (some i)).val t) atTop (𝓝 0) := calc
    map _ atTop ≤ 𝓝 (D.radius ⟨t, xs none⟩) :=
      D.tendsto_radius_subsequence hk ⟨t, xs none⟩ ht ys hconv
    _ = 𝓝 0 := congrArg nhds hz
  let u := D.index ∘ k
  let b (i : ℕ) : physicalWindow (u i) := ⟨t, htime (some i)⟩
  let xp (i : ℕ) : S.Space := (xs (some i)).val
  have hgap' (r : ℝ) (hr : 0 < r) :=
    hgap u (D.strictMono.comp hk) b xp t tendsto_const_nhds hrad r hr
  have hlag (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
      ∀ᶠ i in atTop, B.interiorNash (u i) t (xp i) τ < -ε := by
    have hg := hgap' (Real.sqrt τ) (Real.sqrt_pos.mpr hτ.1)
    rwa [Real.sq_sqrt hτ.1.le] at hg
  have hbefore (i : ℕ) : (t : ℝ)-1 ∈ physicalWindow (u i) :=
    hN (k i) (Nat.le_add_left N i) (left_mem_Icc.mpr ((sub_le_self _ zero_le_one).trans ht.le))
  obtain ⟨θ,L,hθ,hL,he⟩ := B.exists_inner_entropy_subsequence t u
    (fun i => htime (some i)) hbefore xp hlag a ha
  let P' := fun o : Option ℕ => P (o.map θ)
  let obs (m j i : ℕ) := let r := (((m : ℝ) + 1) * (a j : ℝ))⁻¹
    curvatureRadius (B.originalSolution (u (θ i))) (xp (θ i)) t < ENNReal.ofReal r ∧
    B.interiorNash (u (θ i)) t (xp (θ i)) (r ^ 2) < -ε ∧
    ∀ τ ∈ Icc ((m : ℝ)+1)⁻¹ ((m : ℝ)+1),
      |B.interiorNash (u (θ i)) t (xp (θ i)) (τ/(a j : ℝ)^2) - L| < ((m : ℝ)+1)⁻¹
  have ho (m : ℕ) : ∀ᶠ j in atTop, ∀ᶠ i in atTop, obs m j i := by
    filter_upwards [he m] with j hj
    let r := (((m : ℝ) + 1) * (a j : ℝ))⁻¹
    have ha : (0 : ℝ) < a j := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _))
    have hr : 0 < r := inv_pos.mpr (mul_pos (by positivity) ha)
    exact (hθ.tendsto_atTop.eventually (hrad.eventually (gt_mem_nhds
      (ENNReal.ofReal_pos.mpr hr)))).and ((hθ.tendsto_atTop.eventually (hgap' r hr)).and hj)
  obtain ⟨ρ,κ,hρ,hκ,hobs,C',hCc,hCs,hCt,hC⟩ := exists_pointed_tangent_with_observations
    (P := P') ordConnected_Iic (fun o => htime (o.map θ)) (fun o => xs (o.map θ)) hQ
    (fun b hbt _ hb ε hε => hθ.tendsto_atTop.eventually (hpast b hbt hb ε hε)) obs ho
  exact ⟨L, u ∘ θ ∘ ρ, κ, fun n => htime (some (θ (ρ n))), fun n => xs (some (θ (ρ n))),
    hL, (D.strictMono.comp hk).comp (hθ.comp hρ), hκ, hobs, C', hCc, hCs, hCt, hC⟩

end BryantBlueprint.PhysicalSourceSlabs
