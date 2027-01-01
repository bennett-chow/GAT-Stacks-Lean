/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSubconvergeVarying
import RicciFlow.Bamler.Structure.RowSlicePointKernelConvergenceProof

/-! # The kernel limit of regular-scale row points is a point kernel, over one child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_compactness_sequence_pts` (l.4050) and the
remark after it (journal Remark 6.21), Definition 6.10 (kernel form), `Thm_conv_parab_nbhd`
(l.6202); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (l.4768–4850)
and the point capture at l.7248–7285.

`limitRowRegularScalePointKernel'_of_pointLimit` proves the frozen
`LimitRowRegularScalePointKernelStatement' E` (`LimitRowRegularScaleSubconvergeVarying.lean`)
from one child:

* `LimitRowRegularScalePointLimitStatement' E` (**a point limit at `-a`**): in the setting of
  the frozen statement, a further subsequence of the row points converges within `C` to a point
  of the limit.

The rest is the uniqueness of within-`C` limits of conjugate heat flows
(`ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some`, Lane A): the kernels of the row
points converge both to `μ` and to the kernel of the limit point, whose time is `-a`.

`limitRowRegularScalePointLimit'_of_subconverge` shows that the child follows from
`LimitRowRegularScaleSubconvergeStatement' E` (it ignores `μ`). Since that statement is in turn
proved from the frozen statement and the transport bound
(`limitRowRegularScaleSubconverge'_of_children`), the frozen statement is, modulo the transport
bound, equivalent to varying-age subconvergence: the split into the two children of
`limitRowRegularScaleSubconverge'_of_children` does not make the existence of the limit point
easier. **Do not use both directions in one proof tree.**
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (a point limit at `-a`).** In the setting of
`LimitRowRegularScalePointKernelStatement' E`, a further subsequence `σ'` of the row points
converges within `C` (along `σ ∘ σ'`, at the relative times `-s (σ' n)`) to a point `p` of the
limit.

Why true. Bamler II, `Thm_conv_parab_nbhd`, with the row floors: pick a time `t₀ < -a` close to
`-a` and a point `z` of `R_{t₀}` in the support of `μ_{t₀}` near which `μ_{t₀}` has mass; points
`z_i → z` within `C` lie in `P(xs i; ρ)` (the kernels of `xs i` concentrate in `B(xs i, C√(-a -
t₀))` and converge to `μ`), so `r_Rm(z_i) ≥ ρ/2` and `z ∈ ℛ*`. The lower bound `f ≤ ρ⁻¹` and the
curvature bound on `P(xs i; ρ)` give a lower bound for the density of `μ` near the worldline of
`z` up to `-a`, so by `Thm_conv_parab_nbhd`(b) the unscathed neighbourhood of `z` survives past
`-a`; its time `-a` point under the smooth convergence is the limit of the `xs i`. Without the
floors this fails (journal Remark 6.21: the limit can be a kernel based in a part of the flow
discarded at `-a`; the floor `f ≤ ρ⁻¹` excludes this, the pole density there tends to zero). -/
def LimitRowRegularScalePointLimitStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, (Z (φ (σ n))).RegularScaleFloor' (s n) ρ (show (Z (φ (σ n))).M from
          (xs n).point.val)) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
        ∃ σ' : ℕ → ℕ, StrictMono σ' ∧ ∃ p : R.flow.SpaceTime,
          LimitRowAlongPointsConverge C (fun n => σ (σ' n)) (fun n => -s (σ' n))
            (fun n => show (Z (φ (σ (σ' n)))).M from (xs (σ' n)).point.val) p

/-- Two space-time points of the slab pair of a limit row with the same time and the same
underlying point are equal. -/
theorem LimitRow.slabPair_spaceTime_ext [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) {y z : Z.slabPair.flow.SpaceTime} (ht : (y.time : ℝ) = z.time)
    (hp : y.point.val = z.point.val) : y = z := by
  obtain ⟨⟨ty, hty⟩, ⟨py, hpy⟩⟩ := y
  obtain ⟨⟨tz, htz⟩, ⟨pz, hpz⟩⟩ := z
  dsimp only at ht hp
  subst ht hp
  rfl

/-- **The frozen point-kernel statement over the point-limit child.** The child gives a further
subsequence `σ'` converging within `C` to a point `p`; the time of `p` is `-a`, and the kernel
convergence passes to `σ ∘ σ'`, so `μ` and the kernel of `p` are two within-`C` limits of the
same kernels and agree (`eq_none_of_eq_some`). -/
theorem limitRowRegularScalePointKernel'_of_pointLimit
    (hchild : LimitRowRegularScalePointLimitStatement'.{u} E) :
    LimitRowRegularScalePointKernelStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  obtain ⟨σ', hσ', p, xs', hxs', hpc⟩ :=
    hchild Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  have hxs : xs' = fun n => xs (σ' n) := funext fun n =>
    LimitRow.slabPair_spaceTime_ext _ (by rw [(hxs' n).1, hxt (σ' n)]) (hxs' n).2
  subst hxs
  obtain ⟨hT, hker⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpc
  have hT' : Tendsto (fun n => ((xs (σ' n)).time : ℝ)) atTop (𝓝 (-a)) := by
    simp only [hxt]
    exact (hs.comp hσ'.tendsto_atTop).neg
  have hpt : ((p.time : ℝ)) = -a := tendsto_nhds_unique hT hT'
  obtain ⟨⟨pt, hpt'⟩, pp⟩ := p
  dsimp only at hpt
  subst hpt
  refine ⟨pp, ?_⟩
  have hR : R.times = Iic 0 := hZ.2.1
  have hCs : ∀ t, TopologicalSpace.SeparableSpace (C.Space t) := hZ.2.2.2.2.2.2.1
  have hν := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := limitRowFamily Z φ R) (C := C)
    (f := Option.map fun n => σ (σ' n)) (g := Option.map fun n => σ (σ' n)) rfl
    (S' := fun o => (limitRowFamily Z φ R (o.map fun n => σ (σ' n))).times ∩
      Iio (o.elim (-a) fun n => ((xs (σ' n)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => MetricFlow.kernelFlowFrom R.flow ⟨-a, ha'⟩ pp inter_subset_left
          fun _ hs => hs.2.le
      | some n => MetricFlow.kernelFlowFrom _ (xs (σ' n)).time (xs (σ' n)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl) hker
  have hμ' := conjugateFlowConvergesWithinOnCompacts_reindex_congr
    (P := limitRowFamily Z φ R) (C := C)
    (f := fun o => (o.map σ').map σ) (g := Option.map fun n => σ (σ' n))
    (funext fun o => by cases o <;> rfl)
    (S' := fun o => (limitRowFamily Z φ R (o.map fun n => σ (σ' n))).times ∩
      Iio (o.elim (-a) fun n => ((xs (σ' n)).time : ℝ)))
    (hS' := fun _ => inter_subset_left) (funext fun o => by cases o <;> rfl)
    (μ' := fun o => match o with
      | none => μ
      | some n => MetricFlow.kernelFlowFrom _ (xs (σ' n)).time (xs (σ' n)).point
          inter_subset_left fun _ hs => hs.2.le)
    (fun o => by cases o <;> exact HEq.rfl)
    (fun a' b' hab => (hμ a' b' hab).comp_strictMono hσ')
  refine MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts.eq_none_of_eq_some
    (C := C.reindex (Option.map fun n => σ (σ' n))) (fun t => hCs t) hμ' hν (fun _ => rfl) ?_
  rintro t ⟨-, hta⟩
  have hta' : t < -a := hta
  refine ⟨t, (t + -a) / 2, le_rfl, by linarith, fun r hr => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change r ∈ R.times
    rw [hR]
    exact mem_Iic.2 (by linarith [hr.2, ha])
  · change r < -a
    linarith [hr.2]
  · exact mem_Iic.2 (by linarith [hr.2, ha])

/-- **The point-limit child from varying-age subconvergence** (which ignores `μ`).

OFF-ROUTE (coordinator ruling): in the main tree `Subconverge′` closes from `PointKernel′` and
`Transport′` (`limitRowRegularScaleSubconverge'_of_children`), so using this direction there
would be circular. It only records the equivalence. -/
theorem limitRowRegularScalePointLimit'_of_subconverge
    (hsub : LimitRowRegularScaleSubconvergeStatement'.{u} E) :
    LimitRowRegularScalePointLimitStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs _ hxf _ _ _ _
  obtain ⟨σ', hσ', p, hp⟩ := hsub Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs
    (fun n => (xs n).point.val) hxf
  exact ⟨σ', hσ', p, hp⟩

end RicciFlow.Bamler.Structure
