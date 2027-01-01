/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTransition
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness
import DifferentialGeometry.Topology.MetricSpace.LipschitzCompactness
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Geometry.Metric.Family.LocalEquivalence
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.BilinearPerturbation
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import DifferentialGeometry.Geometry.Metric.Comparison.InverseHGI
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
/-! # Generic lemmas for Claim 9.24.1 (lane B3)

Generic inputs of `ConvergenceChart.local_identification` (Bamler, *Compactness theory of the
space of super Ricci flows*, Theorem 9.24, proof of Claim 9.24.1, TeX l.6232–6275), on the
route of scout S-924B §2 "B3":

- `Correspondence.PointConvergesWithin.of_tendsto_edist`: convergence of points within a
  correspondence (journal Definition 6.10) is stable under same-time perturbations whose slice
  distance tends to zero (S-924B step 1, the uniform domain of the stage transitions).
- `RegularChart.transition_isometry`: a map between manifolds that intertwines two regular charts
  (through local diffeomorphisms) at one time is a local diffeomorphism and an isometry of the
  pulled-back metrics (S-924B step 2).
- Riemannian-distance tools (S-924B step 3): `RicciFlow.Geometry.tendsto_riemannianEDistOf`,
  `eq_of_riemannianEDistOf_eq_zero'`, the Arzelà–Ascoli extraction
  `exists_subseq_tendsto_of_riemannianEDistOf_le`, the passage of distance bounds to pointwise
  limits (`riemannianEDistOf_bounds_of_tendsto`, `riemannianEDistOf_eq_of_tendsto`), the time
  continuity of a Ricci flow (`IsRicciFlowOn.eventually_inner_comparison`), quadratic bounds
  from `C⁰` metric closeness (`inner_comparison_of_metricDerivNormSupOn_lt`) and the
  two-universe distance distortion `riemannianEDistOf_bounds_of_inner_bounds`, with the partial
  diffeomorphism `partialDiffeomorphOfInjOnOpen` of an injective local diffeomorphism.
- `RegularChart.continuousAt_pullFun_nonterminalDensity`: the supplier density read through a
  regular chart is jointly continuous at interior chart times (S-924B step 5).

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `partialDiffeomorphOfInjOnOpen` from
`partialDiffeomorphOfInjOn` in `Geometry/Collapse/CutPieceBalls.lean`;
`riemannianEDistOf_bounds_of_inner_bounds` from `edist_bounds_of_metric_bounds_on_buffered_ball` in
`Geometry/Metric/Comparison/PartialDiffeomorphDistortion.lean`. Changes: a map that is a local
diffeomorphism and injective on an open set `U` (models `𝓡 n`) in place of a partial diffeomorphism,
or of a local diffeomorphism of the subtype of an `Opens` set.
-/
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal NNReal Topology
noncomputable section
universe u v w w'

namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Convergence within a correspondence is stable under small same-time perturbations**
(journal Definition 6.10; an input of Theorem 9.24, Claim 9.24.1, TeX l.6232–6275, on the route
of scout S-924B §2 "B3", step 1). If `x_n → x_∞` within `C`, uniformly over `J₀`, and `x'_n` lie
in the same time-slices with `d_{T_n}(x'_n, x_n) → 0` and `x'_∞ = x_∞`, then `x'_n → x_∞` within
`C`, uniformly over `J₀`: the conjugate heat kernels based at `x'_n` and `x_n` are `W₁`-close by
the kernel contraction (`wassersteinOnePrimal_kernel_le_edist`), the embeddings are isometric,
and the exceptional sets of `x` serve for `x'`. Label **P** (a general fact, hypotheses given). -/
theorem PointConvergesWithin.of_tendsto_edist {C : Correspondence.{u, v} F A} {T : ∀ o, I o}
    {x x' : ∀ o, (F o).Slice (T o)} {J₀ : Set ℝ} (hx : C.PointConvergesWithin T x J₀)
    (h0 : x' none = x none)
    (hd : Tendsto (fun n => edist (x' (some n)) (x (some n))) atTop (𝓝 0)) :
    C.PointConvergesWithin T x' J₀ := by
  obtain ⟨hT, hμ⟩ := (pointConvergesWithin_iff C T x J₀).mp hx
  refine (pointConvergesWithin_iff C T x' J₀).mpr ⟨hT, fun a b hab => ?_⟩
  obtain ⟨hJ, hJev, E, hE, hEev, hvol, hW⟩ := hμ a b hab
  refine ⟨hJ, hJev, E, hE, hEev, hvol, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  filter_upwards [hW (ε / 2) hε2, hd.eventually (gt_mem_nhds hε2)] with n hn hdn
  intro t htn ht0 hc htE
  rw [h0]
  refine (wassersteinOnePrimal_map_triangle _
    (((F (some n)).kernelProbability ⟨t, _⟩ (T (some n)) htn.2.le (x (some n)))) _
    ((C.restrictTime _).isometry_embedding _ ⟨t, hc.1⟩)
    ((C.restrictTime _).isometry_embedding _ ⟨t, hc.1⟩)
    ((C.restrictTime _).isometry_embedding _ ⟨t, hc.2⟩)).trans ?_
  rw [← ENNReal.add_halves ε]
  refine add_le_add ?_ (hn t htn ht0 hc htE)
  refine (wassersteinOnePrimal_map_eq_of_complete_source _ _
    ((C.restrictTime _).isometry_embedding _ ⟨t, hc.1⟩)).le.trans ?_
  exact ((F (some n)).wassersteinOnePrimal_kernel_le_edist _ _ _ _ _).trans hdn.le

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow
open SmoothConvergence

/-- **A chart transition through local diffeomorphisms is a local isometry** (Theorem 9.24,
Claim 9.24.1, TeX l.6232–6275, S-924B §2 "B3" step 2: the stage transitions
`h_k = ψ_k⁻¹ ∘ ψ'_k`). If `h : Q → M` satisfies `φ(ι y, s) = ψ(j (h y), s)` on an open `U`, for
local diffeomorphisms `ι`, `j` into the chart manifolds with `j` injective, then `h` is a local
diffeomorphism on `U` and `h^* j^* g'_{ψ,s} = ι^* g'_{φ,s}` there: near each point `h` is
`j⁻¹ ∘ χ_s ∘ ι` for the slice transition `χ_s` (`exists_sliceTransition_isometry`) and a local
inverse of `j`; the inverse function theorem gives the local diffeomorphism. Label **P**. -/
theorem RegularChart.transition_isometry {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (φ ψ : F.RegularChart) {n n' : ℕ} {Q : Type w} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q] [IsManifold (𝓡 n) ∞ Q] {M : Type w'}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n')) M] [IsManifold (𝓡 n') ∞ M]
    {ι : Q → φ.Carrier} {j : M → ψ.Carrier} (hι : IsLocalDiffeomorph (𝓡 n) (𝓡 φ.dim) ∞ ι)
    (hj : IsLocalDiffeomorph (𝓡 n') (𝓡 ψ.dim) ∞ j) (hjinj : Function.Injective j) {s : ℝ}
    (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times) {h : Q → M} {U : Set Q} (hU : IsOpen U)
    (hh : ∀ y ∈ U, φ.toSpaceTime (ι y, ⟨s, hsφ⟩) = ψ.toSpaceTime (j (h y), ⟨s, hsψ⟩)) :
    IsLocalDiffeomorphOn (𝓡 n) (𝓡 n') ∞ h U ∧ ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 n) y,
      (ψ.metric s).inner (j (h y))
          (mfderiv (𝓡 n') (𝓡 ψ.dim) j (h y) (mfderiv (𝓡 n) (𝓡 n') h y v))
          (mfderiv (𝓡 n') (𝓡 ψ.dim) j (h y) (mfderiv (𝓡 n) (𝓡 n') h y w)) =
        (φ.metric s).inner (ι y) (mfderiv (𝓡 n) (𝓡 φ.dim) ι y v)
          (mfderiv (𝓡 n) (𝓡 φ.dim) ι y w) := by
  have key : ∀ y ∈ U, ∃ χ : φ.Carrier → ψ.Carrier, ∃ f : Q → M,
      IsLocalDiffeomorphAt (𝓡 n) (𝓡 n') ∞ f y ∧ h =ᶠ[𝓝 y] f ∧ j ∘ h =ᶠ[𝓝 y] χ ∘ ι ∧
      IsLocalDiffeomorphAt (𝓡 φ.dim) (𝓡 ψ.dim) ∞ χ (ι y) ∧ χ (ι y) = j (h y) ∧
      ∀ v w : TangentSpace (𝓡 φ.dim) (ι y),
        (ψ.metric s).inner (χ (ι y)) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ (ι y) v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ (ι y) w) = (φ.metric s).inner (ι y) v w := by
    intro y hy
    obtain ⟨-, χ, V, hV, hyV, hχy, hχeq, hχld, hχiso⟩ :=
      exists_sliceTransition_isometry φ ψ hsφ hsψ (hh y hy)
    obtain ⟨e, hye, hje⟩ := hj (h y)
    have hmem : χ (ι y) ∈ e.target := by rw [hχy, hje hye]; exact e.map_source hye
    have hG : U ∩ ι ⁻¹' (V ∩ χ ⁻¹' e.target) ∈ 𝓝 y :=
      inter_mem (hU.mem_nhds hy) (hι.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((hχld.contMDiffOn.continuousOn.isOpen_inter_preimage hV e.open_target).mem_nhds
          ⟨hyV, hmem⟩))
    have hj' : ∀ z ∈ e.target, j (e.symm z) = z := fun z hz =>
      (hje (e.map_target hz)).trans (e.right_inv hz)
    have hrep : ∀ y' ∈ U ∩ ι ⁻¹' (V ∩ χ ⁻¹' e.target), h y' = e.symm (χ (ι y')) := by
      rintro y' ⟨hy'U, hy'V, hy't⟩
      have hpair : ψ.toSpaceTime (j (h y'), ⟨s, hsψ⟩) =
          ψ.toSpaceTime (j (e.symm (χ (ι y'))), ⟨s, hsψ⟩) :=
        (hh y' hy'U).symm.trans ((hχeq _ hy'V).trans (by rw [hj' _ hy't]))
      exact hjinj (congrArg Prod.fst (ψ.injective_toSpaceTime hpair))
    refine ⟨χ, fun y' => e.symm (χ (ι y')), ((hι y).comp (hg := hχld ⟨ι y, hyV⟩)).comp
      (hg := e.symm.isLocalDiffeomorphAt _ _ _ hmem), eventually_of_mem hG hrep,
      eventually_of_mem hG fun y' hy' => ?_, hχld ⟨ι y, hyV⟩, hχy, hχiso (ι y) hyV⟩
    change j (h y') = χ (ι y')
    rw [hrep y' hy', hj' _ hy'.2.2]
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n') ∞ h U := fun y hy => by
    obtain ⟨χ, f, hf, hhf, -⟩ := key y hy
    exact (hf.contMDiffAt.congr_of_eventuallyEq hhf).contMDiffWithinAt
  refine ⟨fun y => ?_, fun y hy v w => ?_⟩
  · obtain ⟨χ, f, hf, hhf, -⟩ := key y y.2
    refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hU y.2 hsm ?_
    rw [hhf.mfderiv_eq]
    exact hf.isInvertible_mfderiv (by simp)
  · obtain ⟨χ, f, hf, hhf, hjh, hχ, hχy, hχiso⟩ := key y hy
    have hhd : MDifferentiableAt (𝓡 n) (𝓡 n') h y :=
      (hf.contMDiffAt.congr_of_eventuallyEq hhf).mdifferentiableAt (by simp)
    have hd := hjh.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 ψ.dim)
    rw [mfderiv_comp y ((hj (h y)).contMDiffAt.mdifferentiableAt (by simp)) hhd,
      mfderiv_comp y (hχ.contMDiffAt.mdifferentiableAt (by simp))
        ((hι y).contMDiffAt.mdifferentiableAt (by simp))] at hd
    have hv := congrArg (fun L => L v) hd
    have hw := congrArg (fun L => L w) hd
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw]
    have hbase : ∀ p : ψ.Carrier, p = χ (ι y) → ∀ a b : EuclideanSpace ℝ (Fin ψ.dim),
        (ψ.metric s).inner p a b = (ψ.metric s).inner (χ (ι y)) a b := by
      rintro p rfl a b; rfl
    exact (hbase _ hχy.symm _ _).trans (hχiso _ _)

/-- **The supplier density is jointly continuous in a regular chart at interior chart times**
(Theorem 9.24, Claim 9.24.1, TeX l.6232–6275, S-924B §2 "B3" step 5: the limit side of
`v'(σ, y) = v^∞(χ(y), τ_∞ + σ)`). Near an interior chart time the chart density of condition (5)
(`RegularChart.conjugate`) is a classical solution, hence jointly continuous
(`IsConjugateHeatOn.jointCont`), and it equals the supplier `nonterminalDensity` on each slice
(`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`). V-9 (Claim 2): only interior times
are used, as `v^i ∘ ψ'_i → v'` fails at `t_max`. Label **P**. -/
theorem RegularChart.continuousAt_pullFun_nonterminalDensity {I' : Set ℝ} {F : MetricFlow.{u} I'}
    (hI : I'.OrdConnected) (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) {z : ℝ × φ.Carrier}
    (hz : z.1 ∈ interior φ.times) :
    ContinuousAt (SmoothConvergence.pullFun φ id (nonterminalDensity hI μ)) z := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior z.1 hz
  have hJ : Ioo (z.1 - ε) (z.1 + ε) ⊆ φ.times := fun t ht => interior_subset (hsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))
  obtain ⟨v, hv0, hvμ, hvc⟩ := φ.conjugate _ hJ ordConnected_Ioo
    (fun s hs => ⟨(s + (z.1 + ε)) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      by linarith [hs.2]⟩) (μ.restrict F (hJ.trans φ.times_subset))
  have hcd := hvc (z.1 - ε / 2) ⟨by linarith, by linarith⟩ (z.1 + ε / 2) ⟨by linarith, by linarith⟩
    (by linarith)
  have hagree : ∀ q : ℝ × φ.Carrier, q.1 ∈ Ioo (z.1 - ε / 2) (z.1 + ε / 2) →
      SmoothConvergence.pullFun φ id (nonterminalDensity hI μ) q = v q.1 q.2 := by
    rintro ⟨t, y⟩ ht
    have htJ : t ∈ Ioo (z.1 - ε) (z.1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hto : t ∈ φ.openTimes :=
      ⟨hJ htJ, mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds htJ.1 htJ.2) hJ)⟩
    have hm : ¬ IsGreatest I' t := fun hg => by
      have := hg.2 (φ.times_subset (hJ ⟨by linarith [htJ.1, htJ.2], by linarith [htJ.2]⟩ :
        (t + (z.1 + ε)) / 2 ∈ φ.times))
      linarith [htJ.2]
    simp only [SmoothConvergence.pullFun, dite_eq_left (hJ htJ), id]
    exact RegularChart.density_eq_of_slice_eq_of_sigmaCompact φ φ (hJ htJ) (hJ htJ) _
      (continuous_nonterminalDensity hI μ φ hto hm)
      (hcd.sliceSmooth t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuous
      (fun _ => nonterminalDensity_nonneg hI μ _) (fun y => hv0 t htJ y)
      (comap_eq_withDensity_nonterminalDensity hI μ φ hto hm) (hvμ t htJ) rfl
  have hnhds : Ioo (z.1 - ε / 2) (z.1 + ε / 2) ×ˢ (univ : Set φ.Carrier) ∈ 𝓝 z :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem
  exact ((hcd.jointCont.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).continuousAt
    hnhds).congr (eventually_of_mem hnhds fun q hq => (hagree q hq.1).symm)

end Bamler.MetricFlow

namespace RicciFlow.Geometry
open Bundle

variable {n n' : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n')) N] [IsManifold (𝓡 n') ∞ N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **The Riemannian distance is jointly continuous** in the manifold topology (an input of
Theorem 9.24, Claim 9.24.1, TeX l.6232–6275, S-924B §2 "B3" step 3): it is the distance of
Mathlib's extended metric space `PseudoEMetricSpace.ofRiemannianMetric`, whose topology is the
manifold topology. Label **P**. -/
theorem tendsto_riemannianEDistOf [T2Space N] (G : SmoothRiemannianMetric (𝓡 n') N)
    {x y : ℕ → N} {a b : N}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => riemannianEDistOf (I := 𝓡 n') G (x k) (y k)) atTop
      (𝓝 (riemannianEDistOf (I := 𝓡 n') G a b)) := by
  let : RiemannianBundle (TangentSpace (𝓡 n') : N → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n'))
      (TangentSpace (𝓡 n') : N → Type _) := ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 n')
  let : PseudoEMetricSpace N := PseudoEMetricSpace.ofRiemannianMetric (𝓡 n') N
  exact hx.edist hy

/-- **Distinct points have positive Riemannian distance** (Theorem 9.24, Claim 9.24.1, TeX
l.6232–6275, S-924B §2 "B3" step 3: injectivity of the limit map), from Mathlib's
`EMetricSpace.ofRiemannianMetric`. Label **P**. -/
theorem eq_of_riemannianEDistOf_eq_zero' [T2Space M] (g : SmoothRiemannianMetric (𝓡 n) M) {a b : M}
    (h : riemannianEDistOf (I := 𝓡 n) g a b = 0) : a = b := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact edist_eq_zero.mp h

/-- **Arzelà–Ascoli for maps between Riemannian closed balls** (Theorem 9.24, Claim 9.24.1, TeX
l.6232–6275, S-924B §2 "B3" step 3, the extraction of κ): maps of a compact Riemannian closed
ball into a compact Riemannian closed ball that are uniformly Lipschitz for the Riemannian
distances have a subsequence converging pointwise on the ball
(`Metric.exists_subsequence_tendstoUniformly_of_lipschitz` on the balls with the restricted
Riemannian distances). Label **P**. -/
theorem exists_subseq_tendsto_of_riemannianEDistOf_le [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric (𝓡 n) M)
    (G : SmoothRiemannianMetric (𝓡 n') N) {p : M} {q : N} {r ρ : ℝ}
    (hK : IsCompact (riemannianClosedBallOf (I := 𝓡 n) g p r))
    (hL : IsCompact (riemannianClosedBallOf (I := 𝓡 n') G q ρ)) (f : ℕ → M → N)
    (hmem : ∀ k, ∀ a ∈ riemannianClosedBallOf (I := 𝓡 n) g p r,
      f k a ∈ riemannianClosedBallOf (I := 𝓡 n') G q ρ) {c : ℝ≥0}
    (hlip : ∀ k, ∀ a ∈ riemannianClosedBallOf (I := 𝓡 n) g p r,
      ∀ b ∈ riemannianClosedBallOf (I := 𝓡 n) g p r,
        riemannianEDistOf (I := 𝓡 n') G (f k a) (f k b) ≤ c * riemannianEDistOf (I := 𝓡 n) g a b) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ χ : M → N, ∀ a ∈ riemannianClosedBallOf (I := 𝓡 n) g p r,
      Tendsto (fun k => f (κ k) a) atTop (𝓝 (χ a)) := by
  classical
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : RiemannianBundle (TangentSpace (𝓡 n') : N → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n'))
      (TangentSpace (𝓡 n') : N → Type _) := ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  let : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 n')
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 n') N
  let K := riemannianClosedBallOf (I := 𝓡 n) g p r
  let L := riemannianClosedBallOf (I := 𝓡 n') G q ρ
  have hfinK : ∀ a b : K, edist a b ≠ ⊤ := fun a b => ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    ((edist_triangle_left (a : M) b p).trans (add_le_add a.2 b.2))
  have hfinL : ∀ a b : L, edist a b ≠ ⊤ := fun a b => ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    ((edist_triangle_left (a : N) b q).trans (add_le_add a.2 b.2))
  let : MetricSpace K := EMetricSpace.toMetricSpace hfinK
  let : MetricSpace L := EMetricSpace.toMetricSpace hfinL
  let f' : ℕ → K → L := fun k a => ⟨f k a, hmem k a a.2⟩
  obtain ⟨κ, χ', hκ, -, -, hu⟩ := @Metric.exists_subsequence_tendstoUniformly_of_lipschitz K L _
    ⟨isCompact_iff_isCompact_univ.mp hK⟩ _ univ (isCompact_iff_isCompact_univ.mp hL) c f'
    (fun k a b => hlip k a a.2 b b.2) (fun _ _ => mem_univ _)
  refine ⟨κ, hκ, fun a => if ha : a ∈ K then (χ' ⟨a, ha⟩ : N) else q, fun a ha => ?_⟩
  have haK : a ∈ K := ha
  simp only [haK, dite_true]
  exact (continuous_subtype_val.tendsto _).comp (hu.tendsto_at ⟨a, ha⟩)

/-- **Two-sided distance bounds pass to pointwise limits** (Theorem 9.24, Claim 9.24.1, TeX
l.6232–6275, S-924B §2 "B3" step 3), by `tendsto_riemannianEDistOf`. Label **P**. -/
theorem riemannianEDistOf_bounds_of_tendsto [T2Space N] (g : SmoothRiemannianMetric (𝓡 n) M)
    (G : SmoothRiemannianMetric (𝓡 n') N) {f : ℕ → M → N} {χ : M → N} {a b : M}
    (ha : Tendsto (fun k => f k a) atTop (𝓝 (χ a)))
    (hb : Tendsto (fun k => f k b) atTop (𝓝 (χ b))) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hbd : ∀ᶠ k in atTop,
      riemannianEDistOf (I := 𝓡 n') G (f k a) (f k b) ≤ c * riemannianEDistOf (I := 𝓡 n) g a b ∧
        riemannianEDistOf (I := 𝓡 n) g a b ≤ c * riemannianEDistOf (I := 𝓡 n') G (f k a) (f k b)) :
    riemannianEDistOf (I := 𝓡 n') G (χ a) (χ b) ≤ c * riemannianEDistOf (I := 𝓡 n) g a b ∧
      riemannianEDistOf (I := 𝓡 n) g a b ≤ c * riemannianEDistOf (I := 𝓡 n') G (χ a) (χ b) :=
  ⟨le_of_tendsto (tendsto_riemannianEDistOf G ha hb) (hbd.mono fun _ h => h.1),
    ge_of_tendsto (ENNReal.Tendsto.const_mul (tendsto_riemannianEDistOf G ha hb) (Or.inr hc))
      (hbd.mono fun _ h => h.2)⟩

/-- **Distance bounds of factor `→ 1` give distance preservation in the limit** (Theorem 9.24,
Claim 9.24.1, TeX l.6232–6275, S-924B §2 "B3" step 3: the limit map is a local isometry before
Myers–Steenrod). Label **P**. -/
theorem riemannianEDistOf_eq_of_tendsto [T2Space N] (g : SmoothRiemannianMetric (𝓡 n) M)
    (G : SmoothRiemannianMetric (𝓡 n') N) {f : ℕ → M → N} {χ : M → N} {a b : M}
    (ha : Tendsto (fun k => f k a) atTop (𝓝 (χ a)))
    (hb : Tendsto (fun k => f k b) atTop (𝓝 (χ b)))
    (hbd : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      riemannianEDistOf (I := 𝓡 n') G (f k a) (f k b) ≤
          ENNReal.ofReal (1 + ε) * riemannianEDistOf (I := 𝓡 n) g a b ∧
        riemannianEDistOf (I := 𝓡 n) g a b ≤
          ENNReal.ofReal (1 + ε) * riemannianEDistOf (I := 𝓡 n') G (f k a) (f k b)) :
    riemannianEDistOf (I := 𝓡 n') G (χ a) (χ b) = riemannianEDistOf (I := 𝓡 n) g a b := by
  have key : ∀ X Y : ℝ≥0∞, (∀ ε : ℝ, 0 < ε → X ≤ ENNReal.ofReal (1 + ε) * Y) → X ≤ Y := by
    intro X Y h
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
      have := ENNReal.tendsto_ofReal h0
      simp only [add_zero, ENNReal.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 + ε) * Y) (𝓝[>] 0) (𝓝 (1 * Y)) :=
      ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
    rw [one_mul] at h2
    exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)
  have hb' := fun ε hε => riemannianEDistOf_bounds_of_tendsto g G ha hb ENNReal.ofReal_ne_top
    (hbd ε hε)
  exact le_antisymm (key _ _ fun ε hε => (hb' ε hε).1) (key _ _ fun ε hε => (hb' ε hε).2)

/-- **Time continuity of a Ricci flow on compact sets** (Theorem 9.24, Claim 9.24.1, TeX
l.6232–6275, S-924B §2 "B3" step 3: comparing `g^∞_{τ_k + σ}` with `g^∞_{τ_∞ + σ}`): at an
interior time `t₀`, the metrics `g_t` are `L`-close to `g_{t₀}` on a compact set for `t` near
`t₀` (`IsRicciFlowOn.contMDiffOn_of_isOpen`, `metricFamilySmoothOn_of_contMDiffOn`,
`eventually_metric_comparison_on_compact`). Label **P**. -/
theorem IsRicciFlowOn.eventually_inner_comparison [T2Space M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    {J : Set ℝ} (hg : IsRicciFlowOn g J) {t₀ : ℝ} (ht₀ : t₀ ∈ interior J) {K : Set M}
    (hK : IsCompact K) {L : ℝ} (hL : 1 < L) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ v : TangentSpace (𝓡 n) x,
      (g t₀).inner x v v ≤ L * (g t).inner x v v ∧ (g t).inner x v v ≤ L * (g t₀).inner x v v := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
  have hJ : Ioo (t₀ - ε) (t₀ + ε) ⊆ J := fun t ht => interior_subset (hsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))
  let D := Geometry.Curvature.RealTimeInterval.openInterval (t₀ - ε) (t₀ + ε) t₀
    ⟨by linarith, by linarith⟩
  have hsm := DifferentialGeometry.Geometry.Curvature.metricFamilySmoothOn_of_contMDiffOn D g
    ((hg.mono hJ).contMDiffOn_of_isOpen isOpen_Ioo)
  have hcmp := DifferentialGeometry.Geometry.Curvature.eventually_metric_comparison_on_compact g
    hsm.metricTensor_cont D.initial_mem hK (inv_lt_one_of_one_lt₀ hL) hL
  have hcmp' : ∀ᶠ t in 𝓝[Ioo (t₀ - ε) (t₀ + ε)] t₀, ∀ x ∈ K, ∀ v : TangentSpace (𝓡 n) x,
      L⁻¹ * (g t₀).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ L * (g t₀).inner x v v :=
    hcmp
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds (by linarith) (by linarith))] at hcmp'
  filter_upwards [hcmp'] with t ht x hx v
  obtain ⟨h1, h2⟩ := ht x hx v
  refine ⟨?_, h2⟩
  have hL0 : 0 < L := by linarith
  calc (g t₀).inner x v v = L * (L⁻¹ * (g t₀).inner x v v) := by field_simp
    _ ≤ L * (g t).inner x v v := by gcongr

/-- **Quadratic bounds from `C⁰` closeness of metrics** (Theorem 9.24, Claim 9.24.1, TeX
l.6232–6275, S-924B §2 "B3" step 3, reading `hmetric` and `ConvergenceChart.metric_tendsto` at
order `0`): if `‖G - g‖_g < 1 - L⁻¹` on a compact `K`, then `g ≤ L G` and `G ≤ L g` on `K`
(`derivNorm_le_sup`, `inner_bounds_of_metricDerivNorm_le`). Label **P**. -/
theorem inner_comparison_of_metricDerivNormSupOn_lt [T2Space M]
    {g G : SmoothRiemannianMetric (𝓡 n) M}
    {K : Set M} (hK : IsCompact K) {L : ℝ} (hL : 1 < L)
    (h : metricDerivNormSupOn (I := 𝓡 n) K 0 G g g < 1 - L⁻¹) {x : M} (hx : x ∈ K)
    (v : TangentSpace (𝓡 n) x) :
    g.inner x v v ≤ L * G.inner x v v ∧ G.inner x v v ≤ L * g.inner x v v := by
  have hd := (derivNorm_le_sup hK le_rfl G g g hx).trans h.le
  obtain ⟨h1, h2⟩ := DifferentialGeometry.Geometry.Metric.inner_bounds_of_metricDerivNorm_le g G x
    hd v
  have hg := metric_inner_self_nonneg g x v
  have hL0 : 0 < L := by linarith
  have hLi : L⁻¹ * L = 1 := inv_mul_cancel₀ hL0.ne'
  have h3 : 1 + (1 - L⁻¹) ≤ L := by
    have : 0 ≤ (L - 1) ^ 2 * L⁻¹ := by positivity
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **An injective local diffeomorphism on an open set is a partial diffeomorphism** (an input of
Theorem 9.24, Claim 9.24.1, TeX l.6232–6275, S-924B §2 "B3" steps 1 and 3): underlying function
`f`, source `U`, target `f '' U`, inverse `Function.invFunOn f U`, smooth near each `f x₀` as it
agrees there with Mathlib's `IsLocalDiffeomorphAt.localInverse`. This is the construction of DG's
`Geometry.Collapse.partialDiffeomorphOfInjOn`, restated here to avoid that module's
collapse-theory imports. Label **D**. -/
def partialDiffeomorphOfInjOnOpen [Nonempty M] (f : M → N) {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n') ∞ f U) (hinj : InjOn f U) :
    PartialDiffeomorph (𝓡 n) (𝓡 n') M N ∞ where
  toFun := f
  invFun := Function.invFunOn f U
  source := U
  target := f '' U
  map_source' x hx := ⟨x, hx, rfl⟩
  map_target' _ hy := Function.invFunOn_mem hy
  left_inv' _ hx := hinj.leftInvOn_invFunOn hx
  right_inv' _ hy := Function.invFunOn_eq hy
  open_source := hU
  open_target := by
    rw [Set.image_eq_range]
    exact (isLocalDiffeomorph_restrict_open ⟨U, hU⟩ hf).isOpen_range
  contMDiffOn_toFun := hf.contMDiffOn
  contMDiffOn_invFun := by
    rintro _ ⟨x₀, hx₀, rfl⟩
    have hz := hf ⟨x₀, hx₀⟩
    have hx : hz.localInverse (f x₀) = x₀ := hz.localInverse_left_inv hz.localInverse_mem_target
    refine (hz.contMDiffAt_localInverse.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hz.localInverse_open_source.mem_nhds hz.localInverse_mem_source,
      hz.continuousAt_localInverse.preimage_mem_nhds (hU.mem_nhds (hx.symm ▸ hx₀))]
      with y hy hyU
    have hright : f (hz.localInverse y) = y := hz.localInverse_right_inv hy
    have hmem : ∃ x ∈ U, f x = y := ⟨_, hyU, hright⟩
    exact hinj (Function.invFunOn_mem hmem) hyU ((Function.invFunOn_eq hmem).trans hright.symm)

open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions in
/-- **Distance distortion of a quadratically bounded injective local diffeomorphism**, between
manifolds in two universes (Theorem 9.24, Claim 9.24.1, TeX l.6232–6275, S-924B §2 "B3" step 3,
the uniform bi-Lipschitz bounds of the stage transitions): if `f` is an injective local
diffeomorphism on an open `U ⊇ B̄_g(o, R)`, the ball is compact, `g ≤ L² f^*h ≤ L⁴ g` on it and
`3 L² r < R`, then `f` is `L`-bi-Lipschitz on `B̄_g(o, r)` for the Riemannian distances. This is
the proof of DG's one-universe `PartialDiffeomorph.edist_bounds_of_metric_bounds_on_buffered_ball`
with the two-universe inverse comparison `edistOf_symm_pair_le_of_metric_lower_on_compact_ball_HGI`.
Label **P**. -/
theorem riemannianEDistOf_bounds_of_inner_bounds [T2Space M] [Nonempty M] {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [T2Space X] (g : SmoothRiemannianMetric (𝓡 n) M) (h : SmoothRiemannianMetric (𝓡 n) X)
    {f : M → X} {U : Set M} (hU : IsOpen U) (hf : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ f U)
    (hinj : InjOn f U) (o : M) {r R L : ℝ} (hr : 0 ≤ r) (hL : 1 ≤ L)
    (hbuffer : 3 * L ^ 2 * r < R) (hcompact : IsCompact (riemannianClosedBallOf g o R))
    (hsource : riemannianClosedBallOf g o R ⊆ U)
    (hquad : ∀ x ∈ riemannianClosedBallOf g o R, ∀ v : TangentSpace (𝓡 n) x,
      g.inner x v v ≤ L ^ 2 * h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
          (mfderiv (𝓡 n) (𝓡 n) f x v) ∧
        h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤
          L ^ 2 * g.inner x v v)
    {x y : M} (hx : x ∈ riemannianClosedBallOf g o r) (hy : y ∈ riemannianClosedBallOf g o r) :
    riemannianEDistOf h (f x) (f y) ≤ ENNReal.ofReal L * riemannianEDistOf g x y ∧
      riemannianEDistOf g x y ≤ ENNReal.ofReal L * riemannianEDistOf h (f x) (f y) := by
  let Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M X ∞ := partialDiffeomorphOfInjOnOpen f hU hf hinj
  have hsrc : riemannianClosedBallOf g o R ⊆ Φ.source := hsource
  have hupper : ∀ z ∈ riemannianClosedBallOf g o R, ∀ v : TangentSpace (𝓡 n) z,
      h.inner (Φ z) (mfderiv (𝓡 n) (𝓡 n) (Φ : M → X) z v)
        (mfderiv (𝓡 n) (𝓡 n) (Φ : M → X) z v) ≤ L ^ 2 * g.inner z v v :=
    fun z hz v => (hquad z hz v).2
  have hlower : ∀ z ∈ riemannianClosedBallOf g o R, ∀ v : TangentSpace (𝓡 n) z,
      g.inner z v v ≤ L ^ 2 * h.inner (Φ z) (mfderiv (𝓡 n) (𝓡 n) (Φ : M → X) z v)
        (mfderiv (𝓡 n) (𝓡 n) (Φ : M → X) z v) := fun z hz v => (hquad z hz v).1
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hLsq : 1 ≤ L ^ 2 := by nlinarith
  have hrR : r < R := by nlinarith [mul_nonneg (sub_nonneg.mpr hLsq) hr]
  have hRpos : 0 < R := hr.trans_lt hrR
  have hbase (z : M) (hz : z ∈ riemannianClosedBallOf g o r) :
      Φ z ∈ riemannianClosedBallOf h (Φ o) (L * r) := by
    have hd := edistOf_map_le_of_metric_upper_on_ball g h Φ o z hRpos hLpos hsrc hupper
        (hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hRpos).mpr hrR))
    change riemannianEDistOf h (Φ o) (Φ z) ≤ ENNReal.ofReal (L * r)
    rw [ENNReal.ofReal_mul hLpos.le]
    exact hd.trans (mul_le_mul' le_rfl hz)
  obtain ⟨s, hslo, hshi⟩ :=
    exists_between ((lt_div_iff₀ hLpos).mpr (by nlinarith) : 3 * (L * r) < R / L)
  refine ⟨edistOf_map_le_of_metric_upper_on_buffered_ball g h Φ o x y hr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hLsq) hr]) hLpos hsrc hupper hx hy, ?_⟩
  have hd := edistOf_symm_pair_le_of_metric_lower_on_compact_ball_HGI g h Φ o hRpos hLpos
      (mul_nonneg hLpos.le hr) hslo hshi hcompact hsrc hlower (Φ x) (Φ y) (hbase x hx) (hbase y hy)
  have hl : ∀ z ∈ riemannianClosedBallOf g o r, Φ.symm (Φ z) = z := fun z hz =>
    Φ.left_inv' (hsrc (riemannianClosedBallOf_mono g o hrR.le hz))
  rwa [hl x hx, hl y hy] at hd

end RicciFlow.Geometry
