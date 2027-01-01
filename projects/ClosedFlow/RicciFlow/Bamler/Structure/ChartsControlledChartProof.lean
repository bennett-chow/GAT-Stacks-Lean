/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreLeavesProof
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

/-! # Controlled charts at the chart images (child A of the flat core, corrected)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7147.

The frozen `ChartsControlledChartStatement` asks, for every `η > 0`, for a partial
diffeomorphism `Φ` of `B(0, R)` with image in `ψ i (B̄(x, R))` and
`(1 - η)² |v|² ≤ |dΦ v|² ≤ (1 + η)² |v|²`. For `η > 2` the lower bound forces
`|dΦ v| ≥ (η - 1) |v|` with `η - 1 > 1`, so the `g`-ball of radius `(η - 1) L` about
`ψ i x` (any `L < R`) lies in `Φ (B(0, L)) ⊆ ψ i (B̄(x, R))`; but it contains `ψ i w` for
some `w ∈ U i` with `R < |w - x|` (`C⁰` closeness of the coefficients), contradicting
injectivity of `ψ i` on `U i`. So the frozen statement fails for `η > 2` whenever
`EuclideanChartsConverge` has an instance.

`ChartsControlledChartStatement'` adds `η < 1`. It is proved here
(`chartsControlledChartStatement'`) with `Φ z = ψ i (x + ι z)`, and the consumer
assembly is re-run over it (`chartsInitialGeometry_of_children'`); the consumer only ever
uses `η ≤ 1 / 2`.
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

section ControlledChart

open RicciFlow.Geometry.Comparison.Isoperimetry

/-- A bilinear form on `ℝⁿ` whose coefficients are within `ε` of `δ_ab` is within
`n ε |u|²` of `|u|²` on the diagonal. -/
theorem abs_bilinear_sub_norm_sq_le {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hB : ∀ a b : Fin n, |B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
      (if a = b then 1 else 0)| ≤ ε) (u : EuclideanSpace ℝ (Fin n)) :
    |B u u - ‖u‖ ^ 2| ≤ n * ε * ‖u‖ ^ 2 := by
  have hu : u = ∑ a, u a • EuclideanSpace.single a (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    exact h.symm
  have hBu : B u u = ∑ a, ∑ b, u a * u b *
      B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hnorm : ‖u‖ ^ 2 = ∑ a, ∑ b, u a * u b * (if a = b then 1 else 0) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hdiff : B u u - ‖u‖ ^ 2 = ∑ a, ∑ b, u a * u b *
      (B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        (if a = b then 1 else 0)) := by
    rw [hBu, hnorm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hcs : (∑ a, |u a|) ^ 2 ≤ n * ∑ a, |u a| ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |u a|)
  rw [hdiff]
  calc |∑ a, ∑ b, u a * u b * (B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        (if a = b then 1 else 0))|
      ≤ ∑ a, ∑ b, |u a| * |u b| * ε := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hB a b) (by positivity)
    _ = ε * (∑ a, |u a|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ε * (n * ∑ a, |u a| ^ 2) := mul_le_mul_of_nonneg_left hcs hε
    _ = n * ε * ‖u‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [sq_abs]
        ring

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The model-changed metric along `modelChangeDiffeomorph.symm ∘ χ` is the original metric
along `χ`. -/
theorem modelChanged_inner_mfderiv {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {m : ℕ}
    (χ : EuclideanSpace ℝ (Fin m) → M) (z : EuclideanSpace ℝ (Fin m))
    (hχ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) χ z)
    (v : EuclideanSpace ℝ (Fin m)) :
    (modelChangedMetric g).inner (((modelChangeDiffeomorph E M).symm ∘ χ) z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 (Module.finrank ℝ E))
          ((modelChangeDiffeomorph E M).symm ∘ χ) z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 (Module.finrank ℝ E))
          ((modelChangeDiffeomorph E M).symm ∘ χ) z v) =
      g.inner (χ z) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) χ z v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) χ z v) := by
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 (Module.finrank ℝ E))
      ((modelChangeDiffeomorph E M).symm ∘ χ) z :=
    (((modelChangeDiffeomorph E M).symm.contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)).comp z hχ
  have hD : MDifferentiableAt (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) (modelChangeDiffeomorph E M)
      (((modelChangeDiffeomorph E M).symm ∘ χ) z) :=
    ((modelChangeDiffeomorph E M).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z hD hd
  have key : mfderiv (𝓡 (Module.finrank ℝ E)) 𝓘(ℝ, E) (modelChangeDiffeomorph E M)
      (((modelChangeDiffeomorph E M).symm ∘ χ) z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 (Module.finrank ℝ E))
        ((modelChangeDiffeomorph E M).symm ∘ χ) z v) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) χ z v :=
    (DFunLike.congr_fun hc v).symm
  rw [modelChangedMetric, DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner, key]
  rfl

/-- An injective endomorphism of a finite-dimensional space is invertible. -/
theorem isInvertible_of_injective_fin {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : Function.Injective L) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hL)), rfl⟩

/-- **A controlled chart from a near-isometric injective map.** If `φ : ℝ⁴ → M` is smooth and
injective on an open `V ⊇ B̄(x, R)` and its pulled-back coefficients are within `η / 4` of
`δ_ab` on `B̄(x, R)`, with `0 < η < 1`, then `z ↦ φ (x + ι z)` is a partial diffeomorphism of
`B(0, R)` into `ModelChanged E M` with distortion `η`. -/
theorem exists_controlledChart_of_coeff {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (φ : EuclideanSpace ℝ (Fin 4) → M) {V : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsOpen V)
    (hφ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ φ V) (hinj : InjOn φ V)
    (ιL : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hι : ∀ v, ‖ιL v‖ = ‖v‖) {η R : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (x : EuclideanSpace ℝ (Fin 4)) (hxV : Metric.closedBall x R ⊆ V)
    (hcoef : ∀ w ∈ Metric.closedBall x R, ∀ a b : Fin 4,
      |g.inner (φ w)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) φ w (EuclideanSpace.single a 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) φ w (EuclideanSpace.single b 1)) -
        (if a = b then 1 else 0)| ≤ η / 4) :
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
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ φ (x + ιL z) :=
    fun z hz => hφ.contMDiffAt (hV.mem_nhds (hxV (hball z hz)))
  have haffc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun z => x + ιL z) :=
    (contDiff_const.add ιL.contDiff).contMDiff
  have haffd : ∀ z, HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun z => x + ιL z) z ιL :=
    fun z => (ιL.hasFDerivAt.const_add x).hasMFDerivAt
  have hχd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, E)
        (φ ∘ fun z => x + ιL z) z
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) φ (x + ιL z)).comp ιL) :=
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
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) φ (x + ιL z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) φ (x + ιL z)))
      (by positivity : (0 : ℝ) ≤ η / 4) (fun a b => hcoef _ (hball z hz) a b) (ιL v)
    rw [hι] at h
    have e : ((4 : ℕ) : ℝ) * (η / 4) * ‖v‖ ^ 2 = η * ‖v‖ ^ 2 := by push_cast; ring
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

/-- **Child A, corrected** (`ChartsControlledChartStatement` with `η < 1`). -/
def ChartsControlledChartStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  EuclideanChartsConverge X 4 T p U ψ →
  ∀ η : ℝ, 0 < η → η < 1 → ∀ R : ℝ, 0 < R → ∀ K : Set (EuclideanSpace ℝ (Fin 4)),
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

/-- **Controlled charts at the chart images** (TeX line 7147, first half, `η < 1`). -/
theorem chartsControlledChartStatement' : ChartsControlledChartStatement'.{u} E := by
  intro hn X T p U ψ hconv η hη hη1 R _ K hK
  let ι := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hn)
  have hsub := hconv.2.1 _ (hK.cthickening (r := R))
  have hC0 := hconv.2.2.2 _ (hK.cthickening (r := R)) 0 (η / 4) (by positivity)
  filter_upwards [hsub, hC0] with i hsubi hC0i x hx
  have hxV : Metric.closedBall x R ⊆ U i := fun w hw =>
    hsubi (Metric.mem_cthickening_of_dist_le w x R K hx (Metric.mem_closedBall.mp hw))
  refine exists_controlledChart_of_coeff ((X i).data.S.base.metric (T i)) (ψ i)
    (hconv.1 i).1 (hconv.2.2.1 i).1 (hconv.2.2.1 i).2.1
    ι.toLinearIsometry.toContinuousLinearMap (fun v => ι.norm_map v) hη hη1 x hxV ?_
  intro w hw a b
  have h := hC0i w (Metric.mem_cthickening_of_dist_le w x R K hx (Metric.mem_closedBall.mp hw))
    a b
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h

/-- **Charts give almost-Euclidean balls** (TeX line 7147), over the corrected child A
(`ChartsControlledChartStatement'`) and child B. The proof of
`chartsInitialGeometry_of_children`, with `min η (1 / 2) < 1` supplied to child A. -/
theorem chartsInitialGeometry_of_children' (hA : ChartsControlledChartStatement'.{u} E)
    (hB : ChartsScalarVanishStatement.{u} E) : ChartsInitialGeometryStatement.{u} E := by
  intro hn X T p U ψ hconv δ hδ r hr K hK
  have hδ'0 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ'1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ'δ : min δ (1 / 2) ≤ δ := min_le_left _ _
  obtain ⟨η, hη, hη1, hloss⟩ := exists_isoperimetric_chart_error (Module.finrank ℝ E) hδ'0 hδ'1
  have hlam0 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  have hlamη : min η (1 / 2) ≤ η := min_le_left _ _
  have hlam2 : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hAev := hA hn X T p U ψ hconv (min η (1 / 2)) hlam0 (by linarith) (3 * r)
    (by positivity) K hK
  have hBev := hB hn X T p U ψ hconv (1 / r ^ 2) (by positivity)
    (Metric.cthickening (3 * r) K) hK.cthickening
  filter_upwards [hAev, hBev] with i hAi hBi x hx
  obtain ⟨Φ, hsrc, h0, himg, hmet⟩ := hAi x hx
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * r) ⊆
      Φ.source := by
    rw [hsrc]
    exact Metric.closedBall_subset_ball (by linarith)
  have h2r : (0 : ℝ) ≤ 2 * r := by positivity
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r)) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact isCompact_closedBall _ _
  have hsrc' : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r) ⊆ Φ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact hsub
  have hlower : ∀ z ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r),
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) z,
      (1 - min η (1 / 2)) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v ≤
        (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v) := by
    intro z hz v
    have h := (hmet z (hsrc' hz) v).1
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    exact h
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric ((X i).data.S.base.metric (T i))) Φ 0 (by linarith) hcpt hsrc' hlower
  have hball : riemannianBallOf (modelChangedMetric ((X i).data.S.base.metric (T i)))
      (ψ i x : ModelChanged E (X i).data.M) r ⊆ Φ '' Metric.closedBall 0 (2 * r) := by
    intro y hy
    have hy' : y ∈ riemannianBallOf (modelChangedMetric ((X i).data.S.base.metric (T i)))
        (Φ 0) ((1 - min η (1 / 2)) * (2 * r)) := by
      rw [h0]
      exact riemannianBallOf_mono _ _ (by nlinarith) hy
    obtain ⟨z, hz, rfl⟩ := hb hy'
    rw [riemannianBallOf_euclideanMetric] at hz
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hC : IsCompact (Φ '' Metric.closedBall 0 (2 * r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono hsub)
  have hCT : Φ '' Metric.closedBall 0 (2 * r) ⊆ Φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact Φ.map_source' (hsub hz)
  have hcl := closure_minimal hball hC.isClosed
  have hKc := hC.of_isClosed_subset isClosed_closure hcl
  have hmetη : ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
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
            (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
    intro z hz v
    obtain ⟨h1, h2⟩ := hmet z hz v
    have e1 : (1 - η) ^ 2 ≤ (1 - min η (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : (1 + min η (1 / 2)) ^ 2 ≤ (1 + η) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact ⟨le_trans (mul_le_mul_of_nonneg_right e1 (sq_nonneg _)) h1,
      le_trans h2 (mul_le_mul_of_nonneg_right e2 (sq_nonneg _))⟩
  have hAE := almostEuclideanOn_of_controlled_chart (euclideanC1Isoperimetric (by omega))
    (modelChangedMetric ((X i).data.S.base.metric (T i))) Φ hη hη1 hmetη hloss hKc
    (hcl.trans hCT)
  refine ⟨fun y hy => ?_, fun Ω h1 h2 h3 h4 => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hball hy
    obtain ⟨w, hw, hwz⟩ := himg z (hsub hz)
    have hwK : w ∈ Metric.cthickening (3 * r) K :=
      Metric.mem_cthickening_of_dist_le w x (3 * r) K hx (Metric.mem_closedBall.mp hw)
    have hs := hBi w hwK
    have he := metricScalarAt_modelChanged ((X i).data.S.base.metric (T i))
      (ψ i w : ModelChanged E (X i).data.M)
    rw [hwz, he]
    linarith [(abs_le.mp hs).1]
  · have hiso := hAE Ω h1 h2 h3 h4
    unfold IsoperimetricInequality at hiso ⊢
    exact le_trans (by gcongr) hiso

/-- **Charts give almost-Euclidean balls** (TeX line 7147), over child B only. -/
theorem chartsInitialGeometry_of_scalarVanish (hB : ChartsScalarVanishStatement.{u} E) :
    ChartsInitialGeometryStatement.{u} E :=
  chartsInitialGeometry_of_children' chartsControlledChartStatement' hB

end ControlledChart

end RicciFlow.Bamler.Structure
