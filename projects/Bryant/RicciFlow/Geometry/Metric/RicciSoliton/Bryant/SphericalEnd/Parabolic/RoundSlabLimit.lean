/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundCylinderContinuation
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.OpenExhaustion
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # A cylindrical initial metric determines the entire smooth slab limit

We apply Qin's compactness on a countable spatial exhaustion, followed by
bounded-curvature forward uniqueness in the fixed spatial marking. The uniform
curvature bound on the global limit is obtained pointwise from the same
radius-independent bound on the original moving flows.
-/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ (Euc 3 × ℝ)) := ⟨by simp [Euc]⟩
private local instance : ConnectedSpace RoundLink := Subtype.connectedSpace
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)
private abbrev V := Euc 3 × ℝ
variable {a b : ℝ} (hab : a < b) (hb : b < 0)

variable (U : ℕ → TopologicalSpace.Opens RoundCylinder)
    (hcover : ∀ x, ∃ n, x ∈ U n)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := J) (M := U n) (.closed a b hab.le))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hgram : ∀ n k (x : U n) (i j : Fin (Module.finrank ℝ V)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × U n => chartGramMatrix ((S n k).base.metric p.1) x p.2 i j)
        (Icc a b ×ˢ (trivializationAt V (TangentSpace J) x).baseSet))
    (hinit : ∀ n, MetricCInfConvergenceOnCompacts (fun i => (S n i).base.metric a)
      ((ancientCylinderMetric a).restrictOpen (U n)) ((ancientCylinderMetric a).restrictOpen (U n)))
    (hcurv : ∀ j, ∃ C ≥ (0 : ℝ), ∀ n (K : Set (U n)), IsCompact K →
      ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ y ∈ K, curvDerivNorm j ((S n i).base.metric t) y ≤ C)
    (N : ℕ → ℕ)
    (hcompat : ∀ n m t, t ∈ Icc a b →
      (fun i => ((S n (i - N n)).base.metric t).restrictOpenOfSubset
        (inf_le_left : U n ⊓ U m ≤ U n)) =ᶠ[atTop]
      (fun i => ((S m (i - N m)).base.metric t).restrictOpenOfSubset
        (inf_le_right : U n ⊓ U m ≤ U m)))

include hb hcover hS hgram hinit hcurv hcompat in
/-- The limit in the initial spatial charts is the shrinking round cylinder
on the entire slab, including both endpoints. All compact sets and derivative
orders use one subsequence. -/
theorem exists_round_slab_subsequence :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∀ n (K : Set (U n)), IsCompact K →
      ∀ k : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K k ((S n (ρ i - N n)).base.metric t)
          ((ancientCylinderMetric t).restrictOpen (U n))
          ((ancientCylinderMetric a).restrictOpen (U n)) < ε := by
  classical
  obtain ⟨ρ,hρ,G,hGa,hG,_,hconv⟩ :=
    exists_global_solution_subsequence_of_initial_convergence_on_open_cover U hcover S hS
      (ancientCylinderMetric a) hab Subset.rfl Subset.rfl hgram hinit
      (fun n K hK j => by obtain ⟨C,hC,h⟩ := hcurv j; exact ⟨C,hC,h n K hK⟩) N hcompat
  obtain ⟨C,hC,h₀⟩ := hcurv 0
  have hGcurv (t : ℝ) (ht : t ∈ Icc a b) (x : RoundCylinder) : curvDerivNorm 0 (G t) x ≤ C := by
    obtain ⟨n,hx⟩ := hcover x
    let y : U n := ⟨x,hx⟩
    have hp : MetricCPConvergenceOn {y} 2 (fun i => (S n (ρ i - N n)).base.metric t)
        ((G t).restrictOpen (U n)) ((ancientCylinderMetric a).restrictOpen (U n)) := by
      intro ε hε
      obtain ⟨j,hj⟩ := hconv n {y} isCompact_singleton 2 ε hε
      exact ⟨j,fun i hi => hj i hi t ht⟩
    have he := hp.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton y)
    have hf : Tendsto (fun i => ρ i - N n) atTop atTop :=
      (tendsto_atTop_mono (fun i => Nat.sub_le_sub_right (hρ.id_le i) _) (tendsto_sub_atTop_nat _))
    have hle := le_of_tendsto he ((hf.eventually (h₀ n {y} isCompact_singleton)).mono
      (fun i hi => hi _ ht _ (mem_singleton y)))
    simpa only [curvDerivNorm_restrictOpen] using hle
  let F : SolutionOn (I := J) (M := RoundCylinder) (.closed a b hab.le) := { base.metric := G }
  have heq := roundCylinder_forward_unique F hG hab hb Subset.rfl Subset.rfl (sq_nonneg C)
    (fun t ht x => (Real.sqrt_le_iff.mp (hGcurv t ht x)).2) (Diffeomorph.refl J RoundCylinder ∞)
    (by simpa only [F,Diffeomorph.pullbackMetricCross_refl,← ancientCylinderMetric_eq] using hGa)
  refine ⟨ρ,hρ,fun n K hK k ε hε => ?_⟩
  obtain ⟨j,hj⟩ := hconv n K hK k ε hε
  filter_upwards [eventually_ge_atTop j] with i hi t ht
  have hv : G t = ancientCylinderMetric t := by
    simpa only [F,Diffeomorph.pullbackMetricCross_refl,← ancientCylinderMetric_eq]
      using heq t ht (ht.2.trans_lt hb)
  simpa only [hv] using hj i hi t ht


include hb hcover hS hgram hinit hcurv hcompat in
/-- With compatible initial markings the entire sequence has the smooth
cylindrical limit on the chosen slab. The chart on each member of the exhaustion
uses its own finite initial cutoff. -/
theorem round_slab_convergence : ∀ n (K : Set (U n)), IsCompact K →
    ∀ k : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      metricDerivNormSupOn K k ((S n (i - N n)).base.metric t)
        ((ancientCylinderMetric t).restrictOpen (U n))
        ((ancientCylinderMetric a).restrictOpen (U n)) < ε := by
  classical
  intro n K hK j ε hε
  by_contra hbad
  obtain ⟨σ,hσ,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  let idx n i := σ (i + N n) - N n
  have hmono (n : ℕ) : StrictMono (idx n) := by
    intro i k hik
    have hle : N n ≤ σ (i + N n) := (Nat.le_add_left _ _).trans (hσ.id_le _)
    have hlt := hσ (Nat.add_lt_add_right hik (N n))
    dsimp [idx]
    omega
  let F n i := S n (idx n i)
  have hcmp (n m : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      (fun i => ((F n (i - N n)).base.metric t).restrictOpenOfSubset
        (inf_le_left : U n ⊓ U m ≤ U n)) =ᶠ[atTop]
      (fun i => ((F m (i - N m)).base.metric t).restrictOpenOfSubset
        (inf_le_right : U n ⊓ U m ≤ U m)) := by
    filter_upwards [hσ.tendsto_atTop.eventually (hcompat n m t ht), eventually_ge_atTop (N n),
      eventually_ge_atTop (N m)] with i h hi hj
    simpa only [F,idx,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using h
  obtain ⟨ρ,hρ,h⟩ := exists_round_slab_subsequence hab hb U hcover F
    (fun n i => hS n _) (fun n i => hgram n _) (fun n => (hinit n).comp_subseq (hmono n))
    (fun j => by obtain ⟨C,hC,h⟩ := hcurv j
                 exact ⟨C,hC,fun n K hK => (hmono n).tendsto_atTop.eventually (h n K hK)⟩)
    N hcmp
  obtain ⟨i,hi,hge⟩ := ((h n K hK j ε hε).and (hρ.tendsto_atTop.eventually_ge_atTop (N n))).exists
  apply hfail (ρ i)
  simpa only [F,idx,Nat.sub_add_cancel hge] using hi

end BryantBlueprint.SphericalEnd
