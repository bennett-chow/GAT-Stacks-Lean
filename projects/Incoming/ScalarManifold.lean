/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarGlue
import ScalarKahler
import RicciFlow.Analysis.Sobolev.WeakGradientLocality

/-! # The chart representatives on the isomorphism open of the resolution

Use the chart centered at each point to compute the two real derivatives.
A countable subcover is needed only for the global almost everywhere
identity. This avoids a change of coordinates for the second derivative.
-/

open Bundle Manifold Set MeasureTheory ComplexManifold Filter Metric
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

open private ae_chartLocalMeasure_of_ae from RicciFlow.Analysis.Sobolev.WeakGradientLocality in
theorem scalar_chart_ae (g : SmoothRiemannianMetric II M) (x : M)
    {K : Set E} (hK : IsCompact K) (ht : K ⊆ (extChartAt II x).target)
    {O : Set E} (ho : IsOpen O) (hs : O ⊆ K) {P : M → Prop}
    (he : ∀ᵐ z ∂(modelHaar (E := E)).restrict O, P ((extChartAt II x).symm z)) :
    let c := extChartAt II x
    ∀ᵐ y ∂(riemannianVolumeMeasure II M g).restrict (c.source ∩ c ⁻¹' O), P y := by
  intro c
  let W := c.source ∩ c ⁻¹' O
  have hw : IsOpen W := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) ho
  have hK' : IsCompact (c.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono ht)
  have hKs : c.symm '' K ⊆ (chartAt E x).source := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [extChartAt_source] using (extChartAt II x).map_target (ht hz)
  have hwK : W ⊆ c.symm '' K :=
    fun y hy => ⟨c y, hs hy.2, c.left_inv hy.1⟩
  have ha : ∀ᵐ y ∂chartLocalMeasure g x, y ∈ W → P y := by
    apply ae_chartLocalMeasure_of_ae g x
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' ho.measurableSet).mp he),
      ae_restrict_mem (measurableSet_extChartAt_target (I := II) x)] with z hz hzt hy
    have hmem : c (c.symm z) ∈ O := hy.2
    rw [c.right_inv hzt] at hmem
    exact hz hmem
  have hk : ∀ᵐ y ∂(riemannianVolumeMeasure II M g).restrict (c.symm '' K),
      y ∈ W → P y := by
    rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g x hK' hKs]
    exact ae_restrict_of_ae ha
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hwK hk, ae_restrict_mem hw.measurableSet]
    with y hy hy'
  exact hy hy'

variable [ConnectedSpace M]

/-- A representative in every preferred chart suffices. Only the Hessian
at the center of each chart is used, even though the local theorem
establishes the line identities throughout the smaller ball. -/
theorem scalar_global_representative (g : SmoothRiemannianMetric II M)
    {f : M → ℝ} {B : ℝ} (hB : ∀ᵐ x ∂riemannianVolumeMeasure II M g, f x ≤ B)
    (hloc : ∀ x : M, let c := extChartAt II x
      ∃ (K : Set E) (R : ℝ) (Q : E → ℝ), IsCompact K ∧ K ⊆ c.target ∧
        0 < R ∧ ball (c x) R ⊆ K ∧ ContDiff ℝ ∞ Q ∧
        Q =ᵐ[(modelHaar (E := E)).restrict (ball (c x) R)] (fun z => f (c.symm z)) ∧
        ∀ v : E, fderiv ℝ (fderiv ℝ Q) (c x) v v +
          fderiv ℝ (fderiv ℝ Q) (c x) (Complex.I • v) (Complex.I • v) = 0) :
    ∃ q : Sc, (q : M → ℝ) =ᵐ[riemannianVolumeMeasure II M g] f ∧
      (∀ x, q x ≤ B) ∧
      ∀ x, ∀ u : TangentSpace II x, manifoldDdc J q q.contMDiff x ![u, J x u] = 0 := by
  classical
  let μ := riemannianVolumeMeasure II M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  dsimp only at hloc
  choose K R Q hk ht hr hs hsm he hline using hloc
  let c := fun x : M => extChartAt II x
  let U := fun x => (c x).source ∩ (c x) ⁻¹' ball (c x x) (R x)
  let F := fun x y => Q x (c x y)
  have ho (x : M) : IsOpen (U x) := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) isOpen_ball
  have hx (x : M) : x ∈ U x := ⟨mem_extChartAt_source x, mem_ball_self (hr x)⟩
  have hc (x : M) : ContinuousOn (F x) (U x) :=
    (hsm x).continuous.comp_continuousOn ((continuousOn_extChartAt x).mono inter_subset_left)
  have ha (x : M) : F x =ᵐ[μ.restrict (U x)] f := by
    refine scalar_chart_ae g x (hk x) (ht x) isOpen_ball (hs x)
      (P := fun y => F x y = f y) ?_
    filter_upwards [he x, ae_restrict_mem isOpen_ball.measurableSet] with z hz hzt
    change Q x (c x ((c x).symm z)) = f ((c x).symm z)
    rw [(c x).right_inv (ht x (hs x hzt))]
    exact hz
  obtain ⟨j, hj⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  have hcov (x : M) : x ∈ ⋃ n, U (j n) := hj (mem_univ x)
  obtain ⟨q, hq, hcont, hb, _⟩ := scalar_glue (μ := μ) hB (fun n => U (j n))
    (fun n => ho (j n)) (Eventually.of_forall fun x => mem_iUnion.mp (hcov x))
    (fun n => F (j n)) (fun n => hc (j n)) (fun n => ha (j n))
  have hagree (x : M) : EqOn q (F x) (U x) := by
    have hqx : q =ᵐ[μ.restrict (U x)] f := ae_restrict_of_ae hq
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq
      (EventuallyEq.trans hqx (EventuallyEq.symm (ha x))) (ho x)
      (hcont.mono fun y _ => hcov y) (hc x)
  have hdiff : ContMDiff II 𝓘(ℝ) ∞ q := by
    intro x
    have h : ContMDiffAt II 𝓘(ℝ) ∞ (F x) x :=
      (hsm x).contMDiff.contMDiffAt.comp x contMDiffAt_extChartAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(ho x).mem_nhds (hx x)] with y hy
    exact hagree x hy
  let q' : Sc := ⟨q, hdiff⟩
  refine ⟨q', hq, fun x => hb x (hcov x), ?_⟩
  intro x
  apply scalar_ddc_of_plane q' x
  have heq : (fun z => q' ((c x).symm z)) =ᶠ[𝓝 (c x x)] Q x := by
    have hv : (c x).symm ⁻¹' U x ∈ 𝓝 (c x x) := by
      apply (continuousAt_extChartAt_symm (I := II) x).preimage_mem_nhds
      rw [(c x).left_inv (mem_extChartAt_source x)]
      exact (ho x).mem_nhds (hx x)
    filter_upwards [hv, extChartAt_target_mem_nhds (I := II) x] with z hz hzt
    change q ((c x).symm z) = Q x z
    rw [hagree x hz]
    change Q x (c x ((c x).symm z)) = Q x z
    rw [(c x).right_inv hzt]
  dsimp only
  rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact hline x

end MMPCheck
end
