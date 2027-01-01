/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartsControlledChartProof

/-! # hLim general-`n` port, row 18 part: controlled charts at the chart images

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (first half). Add-only
dimension-`n` sibling of the controlled-chart half of `ChartsControlledChartProof.lean` (that
file is unchanged). The only dimension dependence of the n=4 proof is the coefficient
tolerance `η / 4`, which becomes `η / n`, chosen from `η` and `n` before passing to large `i`.

* `exists_controlledChart_of_coeffGen`: one chart, in dimension `n`.
* `ChartsControlledChartStatementGen'` (child A, `η < 1`) and its proof
  `chartsControlledChartStatementGen'`.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A controlled chart from a near-isometric injective map, in dimension `n`.** Sibling of
`exists_controlledChart_of_coeff` (`ℝ⁴`, error `η / 4`). If `φ : ℝⁿ → M` is smooth and
injective on an open `V ⊇ B̄(x, R)` and its pulled-back coefficients are within `η / n` of
`δ_ab` on `B̄(x, R)`, with `0 < η < 1`, then `z ↦ φ (x + ι z)` is a partial diffeomorphism of
`B(0, R)` into `ModelChanged E M` with distortion `η`. -/
theorem exists_controlledChart_of_coeffGen {n : ℕ} (hn0 : 0 < n) {M : Type u}
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : EuclideanSpace ℝ (Fin n) → M) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    (hφ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ φ V) (hinj : InjOn φ V)
    (ιL : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hι : ∀ v, ‖ιL v‖ = ‖v‖) {η R : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (x : EuclideanSpace ℝ (Fin n)) (hxV : Metric.closedBall x R ⊆ V)
    (hcoef : ∀ w ∈ Metric.closedBall x R, ∀ a b : Fin n,
      |g.inner (φ w)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ w (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ w (EuclideanSpace.single b 1)) -
        (if a = b then 1 else 0)| ≤ η / n) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (ModelChanged E M) ∞,
      Φ.source = Metric.ball 0 R ∧ Φ 0 = (φ x : ModelChanged E M) ∧
      (∀ z ∈ Φ.source, ∃ w ∈ Metric.closedBall x R, Φ z = (φ w : ModelChanged E M)) ∧
      ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
          (modelChangedMetric g).inner (Φ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
        (modelChangedMetric g).inner (Φ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
  have hball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      x + ιL z ∈ Metric.closedBall x R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hι]
    exact (mem_ball_zero_iff.mp hz).le
  have hφc : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ φ (x + ιL z) :=
    fun z hz => hφ.contMDiffAt (hV.mem_nhds (hxV (hball z hz)))
  have haffc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun z => x + ιL z) :=
    (contDiff_const.add ιL.contDiff).contMDiff
  have haffd : ∀ z, HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun z => x + ιL z) z ιL :=
    fun z => (ιL.hasFDerivAt.const_add x).hasMFDerivAt
  have hχd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
        (φ ∘ fun z => x + ιL z) z
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ (x + ιL z)).comp ιL) :=
    fun z hz => ((hφc z hz).mdifferentiableAt (by simp)).hasMFDerivAt.comp z (haffd z)
  -- the metric along the chart
  have hbd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      |(modelChangedMetric g).inner
          (((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E))
            ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E))
            ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z v) -
        ‖v‖ ^ 2| ≤ η * ‖v‖ ^ 2 := by
    intro z hz v
    rw [modelChanged_inner_mfderiv g _ z (hχd z hz).mdifferentiableAt v, (hχd z hz).mfderiv]
    have h := abs_bilinear_sub_norm_sq_le
      ((g.inner (φ (x + ιL z))).bilinearComp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ (x + ιL z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ (x + ιL z)))
      (by positivity : (0 : ℝ) ≤ η / n) (fun a b => hcoef _ (hball z hz) a b) (ιL v)
    rw [hι] at h
    have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have e : (n : ℝ) * (η / n) * ‖v‖ ^ 2 = η * ‖v‖ ^ 2 := by field_simp
    exact h.trans_eq e
  have hlow : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (1 - η) ^ 2 * ‖v‖ ^ 2 ≤ (modelChangedMetric g).inner
          (((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E))
            ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E))
            ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z v) := by
    intro z hz v
    have h := (abs_le.mp (hbd z hz v)).1
    have hs : 0 ≤ ‖v‖ ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hη.le (sub_pos.2 hη1).le) hs]
  have hup : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (modelChangedMetric g).inner
          (((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E))
            ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E))
            ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z v) ≤
        (1 + η) ^ 2 * ‖v‖ ^ 2 := by
    intro z hz v
    have h := (abs_le.mp (hbd z hz v)).2
    have hs : 0 ≤ ‖v‖ ^ 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg hη.le (by linarith : (0 : ℝ) ≤ 1 + η)) hs]
  -- the inverse function theorem
  have hinjd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E))
        ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z) := by
    intro z hz
    refine (injective_iff_map_eq_zero _).mpr
      fun (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) hv => ?_
    have h := hlow z hz v
    rw [hv, map_zero] at h
    have hp : 0 < (1 - η) ^ 2 := by
      have : 0 < 1 - η := by linarith
      positivity
    have h2 : ‖v‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by rwa [mul_zero]) hp
    have h3 : ‖v‖ = 0 :=
      (pow_eq_zero_iff (n := 2) two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))
    exact norm_eq_zero.mp h3
  have hmd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E))
        ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)) z :=
    fun z hz => (((modelChangeDiffeomorph E M).symm.contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)).comp z (hχd z hz).mdifferentiableAt
  have hinv : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) y
        ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z)))
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) y y)).IsInvertible := by
    intro y hy
    rw [← fderivWithin_univ,
      ← ModelWithCorners.range_eq_univ 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ← (hmd y hy).mfderiv_abuse]
    exact isInvertible_of_injective_fin (hinjd y hy)
  have hcont : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) ∞
      ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z))
      (Metric.ball 0 R) := fun z hz =>
    (((modelChangeDiffeomorph E M).symm.contMDiff.contMDiffAt).comp z
      ((hφc z hz).comp z haffc.contMDiffAt)).contMDiffWithinAt
  have hinjf : InjOn ((modelChangeDiffeomorph E M).symm ∘ (φ ∘ fun z => x + ιL z))
      (Metric.ball 0 R) := by
    intro z hz z' hz' h
    have h1 : φ (x + ιL z) = φ (x + ιL z') := h
    have h3 : ιL z = ιL z' := add_left_cancel (hinj (hxV (hball z hz)) (hxV (hball z' hz')) h1)
    have h4 : ‖z - z'‖ = 0 := by rw [← hι, map_sub, h3, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp h4)
  obtain ⟨d, hds, -, hdc⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (J := 𝓡 (Module.finrank ℝ E))
    Metric.isOpen_ball
    (DifferentialGeometry.Coordinates.contMDiffOn_isLocalDiffeomorphOn_infty Metric.isOpen_ball
      hcont hinv) hinjf
  refine ⟨d, hds, ?_, ?_, ?_⟩
  · rw [hdc]
    change (φ (x + ιL 0) : ModelChanged E M) = (φ x : ModelChanged E M)
    rw [map_zero, add_zero]
  · intro z hz
    rw [hds] at hz
    refine ⟨x + ιL z, hball z hz, ?_⟩
    rw [hdc]
    rfl
  · intro z hz v
    rw [hds] at hz
    rw [hdc]
    exact ⟨hlow z hz v, hup z hz v⟩

/-- **Child A in dimension `n`** (sibling of `ChartsControlledChartStatement'`). Under chart
convergence to `ℝⁿ`, for every `0 < η < 1`, `R > 0` and compact `K`, eventually for every
`x ∈ K` there is a partial diffeomorphism `Φ` of `B(0, R) ⊆ ℝ^{dim E}` into the model-changed
time-`T i` slice with `Φ 0 = ψ i x`, image in `ψ i (B̄(x, R))` and distortion `η`.

*Why true (checked by hand, any `n ≥ 1`).* `Φ z = ψ i (x + ι z)`, `ι` the coordinate isometry
`ℝ^{dim E} ≃ ℝⁿ`; once the coefficients are within `η / n` of `δ_ab` on `B̄(K, R)`, the
bilinear estimate `|B u u - |u|²| ≤ n (η / n) |u|²` gives the distortion bounds and injective
differentials, and the inverse function theorem gives the partial diffeomorphism. -/
def ChartsControlledChartStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  EuclideanChartsConverge X n T p U ψ →
  ∀ η : ℝ, 0 < η → η < 1 → ∀ R : ℝ, 0 < R → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X i).data.M) ∞,
        Φ.source = Metric.ball 0 R ∧ Φ 0 = (ψ i x : ModelChanged E (X i).data.M) ∧
        (∀ z ∈ Φ.source, ∃ w ∈ Metric.closedBall x R,
          Φ z = (ψ i w : ModelChanged E (X i).data.M)) ∧
        ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
            (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
          (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2

/-- **Controlled charts at the chart images, in dimension `n`** (TeX line 7147, first half,
`η < 1`). The coefficient tolerance is `η / n`. -/
theorem chartsControlledChartStatementGen' (n : ℕ) :
    ChartsControlledChartStatementGen'.{u} E n := by
  intro hn h2n X T p U ψ hconv η hη hη1 R _ K hK
  have hn0 : 0 < n := by omega
  let ι := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hn)
  have hsub := hconv.2.1 _ (hK.cthickening (r := R))
  have hC0 := hconv.2.2.2 _ (hK.cthickening (r := R)) 0 (η / n) (div_pos hη (by exact_mod_cast hn0))
  filter_upwards [hsub, hC0] with i hsubi hC0i x hx
  have hxV : Metric.closedBall x R ⊆ U i := fun w hw =>
    hsubi (Metric.mem_cthickening_of_dist_le w x R K hx (Metric.mem_closedBall.mp hw))
  refine exists_controlledChart_of_coeffGen hn0 ((X i).data.S.base.metric (T i)) (ψ i)
    (hconv.1 i).1 (hconv.2.2.1 i).1 (hconv.2.2.1 i).2.1
    ι.toLinearIsometry.toContinuousLinearMap (fun v => ι.norm_map v) hη hη1 x hxV ?_
  intro w hw a b
  have h := hC0i w (Metric.mem_cthickening_of_dist_le w x R K hx (Metric.mem_closedBall.mp hw))
    a b
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h


end RicciFlow.Bamler.Structure
