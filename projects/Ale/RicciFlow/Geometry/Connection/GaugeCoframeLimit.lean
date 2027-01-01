/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeCoordinates
import RicciFlow.Analysis.NormedRing.ContinuousProductLimit

/-! # An actual invertible limit of geometric gauge coframes

All coefficient products and factors are constructed from the actual metrics,
frames and gauges. The current-metric bound is used without norm conversion.
The resulting unit in the continuous operator ring has a continuous inverse
and gives the original-metric lower bound needed for complete development.
No convergence or nondegeneracy of a limiting coframe is assumed.
-/

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Summably small actual geometric gauges yield uniform convergence of the
relative coframes and their inverses, and a quantitative lower bound for the
limiting coframe in the original metric. The limiting coefficient is an actual
unit of the continuous operator ring. -/
theorem exists_unit_limit_of_gauge_coframes
    (g : ℕ → SmoothRiemannianMetric I M)
    (X : ℕ → ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : ∀ n, IsLocalFrameOn I E ∞ (fun i x => X n i x) Set.univ)
    (horth : ∀ n x i j, (g n).inner x (X n i x) (X n j x) = if i = j then 1 else 0)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (hX : ∀ n i x, X (n + 1) i x = (φ n x).symm (X n i x))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v)) (hsum : Summable δ) :
    let q := fun n => metricFrameCoordinates (g n) (X n) (hframe n) (horth n)
    ∃ z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)ˣ,
      TendstoUniformly (fun n x =>
        (q n x).toContinuousLinearMap.comp (q 0 x).symm.toContinuousLinearMap)
        (z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) atTop ∧
      TendstoUniformly (fun n x => Ring.inverse
        ((q n x).toContinuousLinearMap.comp (q 0 x).symm.toContinuousLinearMap))
        (↑z⁻¹ : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) atTop ∧
      (∀ x v, Tendsto (fun n => q n x v) atTop
        (𝓝 ((z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x (q 0 x v)))) ∧
      ∀ x v, Real.sqrt ((g 0).inner x v v) ≤
        ‖(↑z⁻¹ : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))‖ *
          ‖(z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x (q 0 x v)‖ := by
  have : CompleteSpace (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    FiniteDimensional.complete ℝ _
  let q := fun n => metricFrameCoordinates (g n) (X n) (hframe n) (horth n)
  let A := fun n => metricFrameGauge (g n) (X n) (hframe n) (horth n) (φ n)
  have hAc (n) : Continuous (fun x => (A n x).toContinuousLinearMap) :=
    (contMDiff_metricFrameGauge (g n) (X n) (hframe n) (horth n) (φ n) (hφ n)).continuous
  have hFc (n) : Continuous (fun x =>
      (q n x).toContinuousLinearMap.comp (q 0 x).symm.toContinuousLinearMap) := by
    suffices ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ∞
        (fun x => (q n x).toContinuousLinearMap.comp (q 0 x).symm.toContinuousLinearMap) from
      this.continuous
    intro x
    apply contMDiffAt_clm_of_pointwise
    intro a
    let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨fun y => (q 0 y).symm a,
        contMDiff_metricFrameCoordinates_symm_apply (g 0) (X 0) (hframe 0) (horth 0)
          contMDiff_const⟩
    exact contMDiff_metricFrameCoordinates_apply (g n) (X n) (hframe n) (horth n) Y x
  let u : ℕ → C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun n => ⟨fun x => (A n x).toContinuousLinearMap, hAc n⟩
  let F : ℕ → C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun n => ⟨fun x => (q n x).toContinuousLinearMap.comp
      (q 0 x).symm.toContinuousLinearMap, hFc n⟩
  have hupdate (n) (x : M) (v : TangentSpace I x) : q (n + 1) x v = A n x (q n x v) := by
    have hYorth : ∀ x i j, ((g n).gaugeMetric (φ n) (hφ n)).inner x
        (X (n + 1) i x) (X (n + 1) j x) = if i = j then 1 else 0 := by
      rw [← hg n]
      exact horth (n + 1)
    have hh := metricFrameCoordinates_gauge (g n) (X n) (hframe n) (horth n)
      (φ n) (hφ n) (X (n + 1)) (hX n) (hframe (n + 1)) hYorth x v
    simpa only [← hg n] using hh
  have hprod (n) : F (n + 1) = u n * F n := by
    apply ContinuousMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro a
    exact hupdate n x ((q 0 x).symm a)
  have hzero (x : M) : IsUnit (F 0 x) := by
    have he : F 0 x = 1 := by
      apply ContinuousLinearMap.ext
      intro a
      exact (q 0 x).apply_symm_apply a
    rw [he]
    exact isUnit_one
  obtain ⟨z, hz, hzi, _⟩ := ContinuousMap.exists_unit_limit_of_summable_left_changes
    u F hprod hzero hδ0 hδ
    (fun n x => norm_metricFrameGauge_sub_id_le (g n) (X n) (hframe n) (horth n)
      (φ n) (hδ0 n) x (hsmall n x)) hsum
  refine ⟨z, hz, hzi, ?_, ?_⟩
  · intro x v
    have hc : Continuous (fun A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι =>
        A (q 0 x v)) := by fun_prop
    have hh := hc.continuousAt.tendsto.comp (hz.tendsto_at x)
    change Tendsto (fun n => q n x ((q 0 x).symm (q 0 x v))) atTop
      (𝓝 ((z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x (q 0 x v))) at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  · intro x v
    let B := (↑z⁻¹ : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    have he : B x ((z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x
        (q 0 x v)) = q 0 x v := by
      have h := congrArg (fun f : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =>
        f x (q 0 x v)) z.inv_mul
      exact h
    rw [← norm_metricFrameCoordinates (g 0) (X 0) (hframe 0) (horth 0)]
    change ‖q 0 x v‖ ≤ ‖B‖ * _
    calc
      _ = ‖B x ((z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x
          (q 0 x v))‖ := congrArg norm he.symm
      _ ≤ ‖B x‖ * ‖(z : C(M, EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) x
          (q 0 x v)‖ := (B x).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (B.norm_coe_le_norm x) (norm_nonneg _)

end DifferentialGeometry
